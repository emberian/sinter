/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.NatMethod
import Sinter.Frontend.TypedCore
import Sinter.Perceus.Anf
import Sinter.Perceus.ScalarIter

/-!
# Computational reduction of exported terms and simulation by pure ANF

This module uses the computational fragment of an already type-checked export.
It does not check typing derivations. The source uses de Bruijn substitutions,
including slots for proofs and types. The target passes only the live slots.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Frontend.CicErasureSim
open Sinter.Perceus

inductive EraseError where
  | choice
  | axiomDecl (name : KName)
  | opaqueDecl (name : KName)
  | unverifiedExtern (name : KName) (sym : String)
  | unverifiedCsimp
  | unknown (name : KName)
  | badLevels (name : KName)
  | badLayout (name : KName)
  | badMask
  | unsupported
  | deltaDepth
  deriving Repr, DecidableEq

/-- Word operations wrap. Natural arithmetic has its own sort. -/
inductive Op where
  | add | sub | mul | bitAnd | bitOr | bitXor | shl | lshr
  deriving Repr, DecidableEq

def compute := NatArith.compute

def computeWord (op : Op) (x y : UInt64) : Option UInt64 :=
  match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .bitAnd => some (x &&& y)
  | .bitOr => some (x ||| y)
  | .bitXor => some (x ^^^ y)
  | .shl => some (x <<< y)
  | .lshr => some (x >>> y)

/-- Source syntax after resolving names, annotating binder relevance and exposing
the reduction rules of constants. A delta step enters a closed definition.
The indices on pack and split refer to the local de Bruijn substitution. -/
inductive Term where
  | var (i : Nat)
  | word (n : UInt64)
  | nat (n : Nat)
  | string (s : String)
  | erased
  | delta (body : Term)
  | lam (zero : Bool) (body : Term)
  | app (zero : Bool) (fn arg : Term)
  | prim (op : Op)
  | natPrim (op : NatArith)
  | natBeq
  | natLow
  | natLoop (index : Nat)
  | natCases
  | pack (tag : UInt16) (params : Nat) (fields : List Nat)
  | proj (i : Nat) (obj : Term)
  | split (major : Nat) (tag : UInt16) (arity : Nat) (yes no : Term)
  | mkQ (a : Term)
  | rep (q : Term)
  | stuck
  deriving Repr

inductive CicVal where
  | scalar (n : UInt64)
  | nat (n : Nat)
  | string (s : String)
  | erasedTypeOrProp
  | indCtor (tag : UInt16) (erasedParams : Nat) (fields : List CicVal)
  | quotMk (a : CicVal)
  | closure (zero : Bool) (body : Term) (subst : List CicVal)
  deriving Repr

def gather (ρ : List CicVal) : List Nat → Option (List CicVal)
  | [] => some []
  | i :: is => do return (← ρ[i]?) :: (← gather ρ is)

/-- Strict computational beta reduction. Zero binders still extend the source
substitution. The application must agree with the actual closure's domain. -/
def reduce (fuel : Nat) (ρ : List CicVal) (t : Term) : Option CicVal :=
  match fuel with
  | 0 => none
  | k+1 =>
    match t with
    | .var i => ρ[i]?
    | .word n => some (.scalar n)
    | .nat n => some (.nat n)
    | .string s => some (.string s)
    | .erased => some .erasedTypeOrProp
    | .delta b => reduce k [] b
    | .lam z b => some (.closure z b ρ)
    | .app z f a => do
      let .closure w b σ ← reduce k ρ f | none
      if w != z then none else
        let v ← if z then some CicVal.erasedTypeOrProp else reduce k ρ a
        reduce k (v :: σ) b
    | .natPrim op => do
      let .nat x ← ρ[1]? | none
      let .nat y ← ρ[0]? | none
      return .nat (compute op x y)
    | .natBeq => do
      let .nat x ← ρ[1]? | none
      let .nat y ← ρ[0]? | none
      return .indCtor (if x = y then 1 else 0) 0 []
    | .natLow => do
      let .nat x ← ρ[0]? | none
      return .scalar x.toUInt64
    | .natLoop i =>
      match ρ[0]?, ρ[1]?, ρ[2]? with
      | some (CicVal.nat n), some f, some z =>
        if n = 0 then some z else
        do
          let acc ← reduce k [f,.nat i,z] (.app false (.app false (.var 0) (.var 1)) (.var 2))
          reduce k [.nat (n-1), f, acc] (.natLoop (i+1))
      | _, _, _ => none
    | .natCases =>
      match ρ[2]?, ρ[1]?, ρ[0]? with
      | some (CicVal.nat n), some z, some s =>
        if n = 0 then some z else
        reduce k [s] (.app false (.var 0) (.nat (n-1)))
      | _, _, _ => none
    | .prim op => do
      let .scalar x ← ρ[1]? | none
      let .scalar y ← ρ[0]? | none
      return .scalar (← computeWord op x y)
    | .pack tag np fs => (gather ρ fs).map (.indCtor tag np)
    | .proj i obj => do
      let .indCtor _ _ vs ← reduce k ρ obj | none
      vs[i]?
    | .split i tag ar yes no => do
      let .indCtor c _ fs ← ρ[i]? | none
      reduce k ρ (if c == tag && ar == fs.length then yes else no)
    | .mkQ a => (reduce k ρ a).map .quotMk
    | .rep q => do
      let .quotMk a ← reduce k ρ q | none
      return a
    | .stuck => none

/-! ## Closure conversion

Each expression is a worker. Its parameters are the computational slots of
its context, oldest first. Variables 0 through 3 are temporaries. A lambda
captures the current frame. Even a zero binder has a suspension, forced with
an empty argument vector, so erasure never speculatively executes its body.
-/
abbrev Mask := List Bool
abbrev Table := List AnfFunDecl

def ports : Mask → List Nat
  | [] => []
  | z :: Γ => if z then ports Γ else ports Γ ++ [Γ.length + 4]

/-- Erasure produces the untagged ANF zero. The lowering pass will
apply tagScalar once, obtaining erasedScalarWord at the machine ABI. -/
def slot : Mask → Nat → AnfAtom
  | [], _ => .scalar 0
  | z :: Γ, 0 => if z then .scalar 0 else .var (Γ.length + 4)
  | _ :: Γ, i+1 => slot Γ i

def captures (Γ : Mask) : List AnfAtom := (ports Γ).map AnfAtom.var

def worker (k : Nat) (Γ : Mask) (body : AnfExp) (extra : Nat := 0) : AnfFunDecl :=
  { name := s!"cic.{k}", params := (ports Γ).map (·, .owned), body, nextFreshId := Γ.length + 4 + extra }

def finish (rhs : AnfRhs) : AnfExp := .letVal 3 rhs (.ret (.var 3))

def arith (op : Op) (x y : AnfAtom) : AnfExp :=
  match op with
  | .add => finish (.prim .add x y)
  | .mul => finish (.prim .mul x y)
  | .bitAnd => finish (.prim .bitAnd x y)
  | .bitOr => finish (.prim .bitOr x y)
  | .bitXor => finish (.prim .bitXor x y)
  | .shl => finish (.prim .shl x y)
  | .lshr => finish (.prim .lshr x y)
  | .sub =>
    .letVal 0 (.prim .bitXor y (.scalar (-1)))
      (.letVal 1 (.prim .add (.var 0) (.scalar 1)) (finish (.prim .add x (.var 1))))

def makeCtor (tag : UInt16) (fs : List AnfAtom) : AnfExp :=
  if fs.isEmpty then .ret (.scalar tag.toUInt64) else finish (.ctorBox tag fs)

def callBody (Γ : Mask) (z : Bool) (left right : Nat) : AnfExp :=
  .letVal 0 (.directCall left (captures Γ))
    (if z then finish (.applyN (.var 0) []) else
     .letVal 1 (.directCall right (captures Γ)) (finish (.applyN (.var 0) [.var 1])))

/-- The alternative discards the pattern variables. A lexical join point
restores the original context for the chosen rule, which projects its fields. -/
def oneArm (Γ : Mask) (tag : UInt16) (ar : Nat) : List AnfAlt :=
  [.mk tag (ar == 0) (List.range' (Γ.length + 4) ar) (.jmp 0 [])]

def branchBody (Γ : Mask) (i : Nat) (tag : UInt16) (ar left right : Nat) : AnfExp :=
  .letVal 0 (.atom (slot Γ i))
    (.jp 0 [] (.tailCall left (captures Γ))
      (.cases 0 (oneArm Γ tag ar)
        (some (.tailCall right (captures Γ)))))

/-- Preorder layout. The right subtree starts immediately after the left one. -/
def emit (Γ : Mask) (k : Nat) : Term → Table
  | .var i => [worker k Γ (.ret (slot Γ i))]
  | .word n => [worker k Γ (.ret (.scalar n))]
  | .string s => [worker k Γ (finish (.runtimeCall (.literal s.toUTF8.data.toList) []))]
  | .nat n => [worker k Γ (finish (.runtimeCall (.natLiteral n) []))]
  | .natPrim op => [worker k Γ (finish (.runtimeCall (.numeric op.numOp) [slot Γ 1,slot Γ 0]))]
  | .natBeq => [worker k Γ (finish (.runtimeCall (.numeric .eq) [slot Γ 1,slot Γ 0]))]
  | .natLow => [worker k Γ (finish (.runtimeCall (.numeric .low) [slot Γ 0]))]
  | .erased => [worker k Γ (.ret (.scalar 0))]
  | .delta b => worker k Γ (.tailCall (k+1) []) :: emit [] (k+1) b
  | .lam z b =>
    worker k Γ (finish (.mkPap (k+1) (ports (z :: Γ)).length (captures Γ))) ::
      emit (z :: Γ) (k+1) b
  | .app z f a =>
    let l := emit Γ (k+1) f
    let r := k+1+l.length
    worker k Γ (callBody Γ z (k+1) r) :: (l ++ if z then [] else emit Γ r a)
  | .natLoop i =>
    [worker k Γ (.letVal 3 (.runtimeCall (.natLiteral i) [])
      (NatIter.start (slot Γ 0) (slot Γ 1) (slot Γ 2) (.var 3))) 5]
  | .natCases =>
    [worker k Γ (.letVal 1 (.runtimeCall (.numeric .eq) [slot Γ 2,.scalar 0])
      (.ifScalar (.var 1) (.ret (slot Γ 1))
        (.letVal 0 (.runtimeCall (.numeric .sub) [slot Γ 2,.scalar 1])
          (finish (.applyN (slot Γ 0) [.var 0])))))]
  | .prim op => [worker k Γ (arith op (slot Γ 1) (slot Γ 0))]
  | .pack tag _ fs => [worker k Γ (makeCtor tag (fs.map (slot Γ)))]
  | .proj i obj =>
    worker k Γ (.letVal 0 (.directCall (k+1) (captures Γ)) (finish (.projField 0 i))) ::
      emit Γ (k+1) obj
  | .split i tag ar yes no =>
    let l := emit Γ (k+1) yes
    let r := k+1+l.length
    worker k Γ (branchBody Γ i tag ar (k+1) r) ar ::
      (l ++ emit Γ r no)
  | .mkQ a | .rep a =>
    worker k Γ (.tailCall (k+1) (captures Γ)) :: emit Γ (k+1) a
  | .stuck => [worker k Γ (.cases 0 [] none)]

def Located (ds : Table) (k : Nat) (block : Table) : Prop :=
  ∃ tail, ds.drop k = block ++ tail

mutual
/-- Closures are tied to their actual code address and captured substitution.
The quotient case forgets exactly one wrapper. -/
inductive Related (ds : Table) : CicVal → PureVal → Prop where
  | string (s) : Related ds (.string s)
      (.array (s.toUTF8.data.toList.map fun b => .scalar b.toUInt64))
  | nat (n) : Related ds (.nat n) (.nat n)
  | scalar (n) : Related ds (.scalar n) (.scalar n)
  | erased : Related ds .erasedTypeOrProp (.scalar 0)
  | enum (tag np) : Related ds (.indCtor tag np []) (.scalar tag.toUInt64)
  | box {tag np a as' ps} : Fields ds (a :: as') ps →
      Related ds (.indCtor tag np (a :: as')) (.ctor tag ps)
  | quot {a p} : Related ds a p → Related ds (.quotMk a) p
  | clos {z b ρ Γ vs k} : Frame ds Γ ρ vs → Located ds k (emit (z :: Γ) k b) →
      Related ds (.closure z b ρ) (.pap k (ports (z :: Γ)).length vs)
inductive Fields (ds : Table) : List CicVal → List PureVal → Prop where
  | nil : Fields ds [] []
  | cons {v p xs ps} : Related ds v p → Fields ds xs ps → Fields ds (v :: xs) (p :: ps)
inductive Frame (ds : Table) : Mask → List CicVal → List PureVal → Prop where
  | nil : Frame ds [] [] []
  | skip {Γ ρ vs} : Frame ds Γ ρ vs →
      Frame ds (true :: Γ) (.erasedTypeOrProp :: ρ) vs
  | push {Γ ρ vs v p} : Frame ds Γ ρ vs → Related ds v p →
      Frame ds (false :: Γ) (v :: ρ) (vs ++ [p])
end

def ErasureRel (v : CicVal) (p : PureVal) : Prop := ∃ ds, Related ds v p

variable {ds : Table} {Γ : Mask} {ρ : List CicVal} {vs : List PureVal}
  {v : CicVal} {p : PureVal} {k : Nat}

theorem Located.head {d : AnfFunDecl} {xs : Table} (h : Located ds k (d :: xs)) :
    ds[k]? = some d := by
  obtain ⟨tail, he⟩ := h
  simpa using congrArg List.head? he

theorem Located.tail {d : AnfFunDecl} {xs : Table} (h : Located ds k (d :: xs)) :
    Located ds (k+1) xs := by
  obtain ⟨tail, he⟩ := h
  exact ⟨tail, by rw [← List.drop_drop, he]; rfl⟩

theorem Located.left {xs ys : Table} (h : Located ds k (xs ++ ys)) :
    Located ds k xs := by
  obtain ⟨tail, he⟩ := h
  exact ⟨ys ++ tail, by rw [he, List.append_assoc]⟩

theorem Located.right {xs ys : Table} (h : Located ds k (xs ++ ys)) :
    Located ds (k + xs.length) ys := by
  obtain ⟨tail, he⟩ := h
  exact ⟨tail, by rw [← List.drop_drop, he, List.append_assoc, List.drop_left]⟩

def locals (Γ : Mask) (vs : List PureVal) := PureEnv.bindMany [] (ports Γ) vs

theorem Frame.lengths (h : Frame ds Γ ρ vs) : (ports Γ).length = vs.length := by
  induction Γ generalizing ρ vs with
  | nil => cases h; rfl
  | cons _ Γ ih =>
    cases h with
    | skip h => exact ih h
    | push h _ => simp [ports, ih h]

theorem locals_push (h : Frame ds Γ ρ vs) (a : PureVal) :
    locals (false :: Γ) (vs ++ [a]) = (locals Γ vs).bind (Γ.length + 4) a := by
  simp [locals, PureEnv.bindMany, ports, List.zip_append h.lengths]

/-- An extension may shadow temporary variables, but not the live interval. -/
def Preserves (Γ : Mask) (e base : PureEnv) : Prop :=
  ∀ i, 4 ≤ i → i < Γ.length + 4 → e.lookup? i = base.lookup? i

theorem Preserves.bind {e base : PureEnv} (h : Preserves Γ e base)
    {i : Nat} (hi : i < 4) (a : PureVal) : Preserves Γ (e.bind i a) base := by
  intro j hj hj'
  have ne : i ≠ j := by omega
  simpa [PureEnv.lookup?, PureEnv.bind, ne] using h j hj hj'

theorem preserved (Γ : Mask) (e : PureEnv) : Preserves Γ e e := fun _ _ _ => rfl

theorem Frame.read {e : PureEnv} (h : Frame ds Γ ρ vs) (he : Preserves Γ e (locals Γ vs)) :
    evalPureAtoms e (captures Γ) = some vs ∧
    ∀ i a, ρ[i]? = some a → ∃ q, Related ds a q ∧ evalPureAtom e (slot Γ i) = some q := by
  induction Γ generalizing ρ vs with
  | nil =>
    cases h
    exact ⟨rfl, by simp⟩
  | cons z Γ ih =>
    cases h with
    | skip h =>
      obtain ⟨hc, hv⟩ := ih h (fun i lo hi => he i lo (by simp; omega))
      refine ⟨hc, ?_⟩
      intro i a ha
      cases i with
      | zero =>
        cases ha
        exact ⟨_, .erased, rfl⟩
      | succ j => exact hv j a ha
    | @push _ _ us a q h r =>
      rw [locals_push h] at he
      have hq : e.lookup? (Γ.length + 4) = some q := by
        rw [he _ (by omega) (by simp), PureEnv.lookup?, PureEnv.bind]
        simp
      have hr : Preserves Γ e (locals Γ us) := by
        intro j lo hi
        rw [he _ lo (by simp; omega)]
        have ne : Γ.length + 4 ≠ j := by omega
        simp [PureEnv.lookup?, PureEnv.bind, ne]
      obtain ⟨hc, hv⟩ := ih h hr
      constructor
      · have aux : ∀ as' ws, evalPureAtoms e as' = some ws →
            evalPureAtoms e (as' ++ [.var (Γ.length + 4)]) = some (ws ++ [q]) := by
          intro as'
          induction as' with
          | nil => intro ws hw; cases hw; simp [evalPureAtoms, evalPureAtom, hq]
          | cons x xs ih' =>
            intro ws hw
            simp only [evalPureAtoms] at hw
            split at hw <;> try contradiction
            next _ _ hx hxs =>
              cases hw
              simp [evalPureAtoms, hx, ih' _ hxs]
        simpa [captures, ports] using aux _ _ hc
      · intro i b hb
        cases i with
        | zero => cases hb; exact ⟨q, r, hq⟩
        | succ j => exact hv j b hb

theorem Fields.lengths {xs : List CicVal} (h : Fields ds xs vs) : vs.length = xs.length := by
  induction xs generalizing vs with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons _ h => simp [ih h]

theorem Fields.get {xs : List CicVal} (h : Fields ds xs vs)
    {i : Nat} (hx : xs[i]? = some v) : ∃ q, Related ds v q ∧ vs[i]? = some q := by
  induction xs generalizing i vs with
  | nil => simp at hx
  | cons _ _ ih =>
    cases h with
    | cons r h =>
      cases i with
      | zero => cases hx; exact ⟨_, r, rfl⟩
      | succ i => exact ih h hx

theorem Frame.collect (h : Frame ds Γ ρ vs) {is : List Nat} {xs : List CicVal}
    (hg : gather ρ is = some xs) :
    ∃ ps, Fields ds xs ps ∧ evalPureAtoms (locals Γ vs) (is.map (slot Γ)) = some ps := by
  induction is generalizing xs with
  | nil => cases hg; exact ⟨[], .nil, rfl⟩
  | cons i is ih =>
    cases hv : ρ[i]? with
    | none => simp [gather, hv] at hg
    | some a =>
      cases hs : gather ρ is with
      | none => simp [gather, hv, hs] at hg
      | some as' =>
        simp [gather, hv, hs] at hg
        subst xs
        obtain ⟨p, r, hp⟩ := (h.read (preserved _ _)).2 _ _ hv
        obtain ⟨ps, rs, hps⟩ := ih hs
        exact ⟨_, .cons r rs, by simp [evalPureAtoms, hp, hps]⟩

theorem slot_bind {e : PureEnv} {i j : Nat} (hi : i < 4) (q : PureVal) :
    evalPureAtom (e.bind i q) (slot Γ j) = evalPureAtom e (slot Γ j) := by
  induction Γ generalizing j with
  | nil => rfl
  | cons z Γ ih =>
    cases j with
    | succ j => exact ih
    | zero =>
      have ne : i ≠ Γ.length + 4 := by omega
      cases z <;> simp [slot, evalPureAtom, PureEnv.lookup?, PureEnv.bind, ne]

abbrev enter (n : Nat) (ds : Table) (k : Nat) (vs : List PureVal) : Option PureVal :=
  evalPureModule n ⟨ds, k⟩ vs

theorem Frame.enter {n extra : Nat} {b : AnfExp} {tail : Table} (fr : Frame ds Γ ρ vs)
    (h : Located ds k (worker k Γ b extra :: tail))
    (ev : evalPureExp n ds (locals Γ vs) [] b = some p) :
    CicErasureSim.enter n ds k vs = some p := by
  simpa [CicErasureSim.enter, evalPureModule, h.head, worker, fr.lengths, locals,
    Function.comp_def] using ev

theorem direct {n : Nat} {e : PureEnv} {as' : List AnfAtom}
    (ha : evalPureAtoms e as' = some vs) (hr : enter n ds k vs = some p) :
    evalPureRhs (n+1) ds e (.directCall k as') = some p := by
  unfold enter evalPureModule at hr
  cases hd : ds[k]? <;> simp [evalPureRhs, hd, ha] at hr ⊢
  exact hr

theorem tailCall {n : Nat} {e : PureEnv} {as' : List AnfAtom} {js : List PureJp}
    (ha : evalPureAtoms e as' = some vs) (hr : enter n ds k vs = some p) :
    evalPureExp (n+1) ds e js (.tailCall k as') = some p := by
  unfold enter evalPureModule at hr
  cases hd : ds[k]? <;> simp [evalPureExp, hd, ha] at hr ⊢
  exact hr

theorem applyPap {n : Nat} {args : List PureVal} {ar : Nat}
    (ha : ar = (vs ++ args).length) (hr : enter n ds k (vs ++ args) = some p) :
    evalPureApply (n+1) ds (.pap k ar vs) args = some p := by
  subst ar
  unfold enter evalPureModule at hr
  cases hd : ds[k]? with
  | none => simp [hd] at hr
  | some d =>
    by_cases he : d.params.length = (vs ++ args).length
    · simp only [evalPureApply, Nat.lt_irrefl, ↓reduceIte, hd, he, bne_self_eq_false,
        Bool.false_eq_true, List.take_length, List.drop_length, List.isEmpty_nil,
        show evalPureExp n ds (PureEnv.bindMany [] (d.params.map Prod.fst) (vs ++ args)) []
          d.body = some p from by simpa [hd, he] using hr]
    · simp only [hd, beq_iff_eq, he, ↓reduceIte, reduceCtorEq] at hr

theorem finish_eval {n : Nat} {e : PureEnv} {rhs : AnfRhs}
    (h : evalPureRhs (n+1) ds e rhs = some p) :
    evalPureExp (n+2) ds e [] (finish rhs) = some p := by
  simp [finish, evalPureExp, h, evalPureAtom, PureEnv.lookup?, PureEnv.bind]

/-- The target's saturating subtraction is never used for a word subtraction. -/
theorem wrap_sub (x y : UInt64) : x + ((y ^^^ (-1)) + 1) = x - y := by
  rw [UInt64.xor_neg_one, UInt64.not_eq_neg_sub, UInt64.sub_add_cancel,
    UInt64.sub_eq_add_neg]

private theorem u64_shl_and63 (x y : UInt64) : x <<< (y &&& 63) = x <<< y := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_and,
    show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem u64_lshr_and63 (x y : UInt64) : x >>> (y &&& 63) = x >>> y := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_and,
    show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem arith_eval {n : Nat} {e : PureEnv} {op : Op} {x y w : UInt64}
    (hx : evalPureAtom e (slot Γ 1) = some (.scalar x))
    (hy : evalPureAtom e (slot Γ 0) = some (.scalar y))
    (hc : computeWord op x y = some w) :
    evalPureExp (n+4) ds e [] (arith op (slot Γ 1) (slot Γ 0)) = some (.scalar w) := by
  cases op with
  | sub =>
    cases hc
    have h0 : evalPureRhs (n+3) ds e (.prim .bitXor (slot Γ 0) (.scalar (-1))) =
        some (.scalar (y ^^^ (-1))) := by
      simp only [evalPureRhs, hy]; rfl
    let e' := e.bind 0 (.scalar (y ^^^ (-1)))
    have h1 : evalPureRhs (n+2) ds e' (.prim .add (.var 0) (.scalar 1)) =
        some (.scalar ((y ^^^ (-1)) + 1)) := rfl
    rw [arith, evalPureExp, h0]
    change evalPureExp (n+3) ds e' [] _ = _
    rw [evalPureExp, h1]
    apply finish_eval
    simp only [evalPureRhs, e', slot_bind (by decide : 1 < 4),
      slot_bind (by decide : 0 < 4), hx]
    rw [← wrap_sub]; rfl
  | add | mul | bitAnd | bitOr | bitXor | shl | lshr =>
    cases hc
    apply finish_eval
    simp [evalPureRhs, hx, hy, evalAnfPrim, u64_shl_and63, u64_lshr_and63]

theorem match_arm (Γ : Mask) {c : UInt16} {np : Nat} {fs : List CicVal} {q : PureVal}
    (h : Related ds (.indCtor c np fs) q) (tag : UInt16) (ar : Nat) :
    ∃ ps, findMatchingPureAlt q (oneArm Γ tag ar) =
      if c == tag && ar == fs.length then some (List.range' (Γ.length + 4) ar, ps, .jmp 0 []) else none := by
  cases h with
  | enum =>
    refine ⟨[], ?_⟩
    cases ar <;> simp [oneArm, findMatchingPureAlt, UInt16.toUInt64_inj]
  | @box _ _ a as' ps hf =>
    refine ⟨ps, ?_⟩
    cases ar <;> simp [oneArm, findMatchingPureAlt, hf.lengths]

theorem branch_eval {n i l r np ar : Nat} {c tag : UInt16} {fs : List CicVal}
    (fr : Frame ds Γ ρ vs) (hv : ρ[i]? = some (.indCtor c np fs))
    (ht : if c == tag && ar == fs.length then enter (n+1) ds l vs = some p
      else enter (n+2) ds r vs = some p) :
    evalPureExp (n+6) ds (locals Γ vs) [] (branchBody Γ i tag ar l r) = some p := by
  obtain ⟨q, hq, he⟩ := (fr.read (preserved _ _)).2 _ _ hv
  obtain ⟨ps, hm⟩ := match_arm Γ hq tag ar
  let e := (locals Γ vs).bind 0 q
  have hcap : evalPureAtoms e (captures Γ) = some vs :=
    (fr.read ((preserved _ _).bind (by decide : 0 < 4) q)).1
  let jp : PureJp := ⟨0, [], e, .tailCall l (captures Γ)⟩
  have h0 : evalPureRhs (n+5) ds (locals Γ vs) (.atom (slot Γ i)) = some q := he
  rw [branchBody, evalPureExp, h0]
  change evalPureExp (n+4) ds e [jp]
    (.cases 0 (oneArm Γ tag ar) (some (.tailCall r (captures Γ)))) = _
  simp only [evalPureExp.eq_def (n+4), show e.lookup? 0 = some q from rfl, hm]
  split at ht
  next h =>
    rw [ite_eq_left h]
    exact tailCall (js := [jp]) hcap ht
  next h =>
    rw [ite_eq_right h]
    exact tailCall (js := [jp]) hcap ht

theorem app_zero {n l r j ar : Nat} {us : List PureVal} (fr : Frame ds Γ ρ vs)
    (hf : enter (n+3) ds l vs = some (.pap j ar us))
    (ha : ar = us.length) (hb : enter (n+1) ds j us = some p) :
    evalPureExp (n+5) ds (locals Γ vs) [] (callBody Γ true l r) = some p := by
  have h0 := direct (fr.read (preserved _ _)).1 hf
  rw [callBody, evalPureExp, h0]
  apply finish_eval
  exact applyPap (vs := us) (args := []) (by simpa using ha) (by simpa using hb)

theorem app_live {n l r j ar : Nat} {us : List PureVal} {q : PureVal} (fr : Frame ds Γ ρ vs)
    (hf : enter (n+3) ds l vs = some (.pap j ar us))
    (hx : enter (n+2) ds r vs = some q)
    (ha : ar = (us ++ [q]).length) (hb : enter n ds j (us ++ [q]) = some p) :
    evalPureExp (n+5) ds (locals Γ vs) [] (callBody Γ false l r) = some p := by
  have h0 := direct (fr.read (preserved _ _)).1 hf
  have h1 := direct (fr.read ((preserved _ _).bind (by decide : 0 < 4) (.pap j ar us))).1 hx
  rw [callBody, evalPureExp, h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evalPureExp, h1]
  apply finish_eval
  exact applyPap ha hb

theorem proj_eval {n l i np : Nat} {c : UInt16} {fs : List CicVal} {q : PureVal}
    (fr : Frame ds Γ ρ vs) (hf : enter (n+2) ds l vs = some q)
    (r : Related ds (.indCtor c np fs) q) (hx : fs[i]? = some v) :
    ∃ p, Related ds v p ∧ evalPureExp (n+4) ds (locals Γ vs) []
      (.letVal 0 (.directCall l (captures Γ)) (finish (.projField 0 i))) = some p := by
  cases r with
  | enum => simp at hx
  | box fs =>
    obtain ⟨p, hp, he⟩ := fs.get hx
    refine ⟨p, hp, ?_⟩
    rw [evalPureExp, direct (fr.read (preserved _ _)).1 hf]
    apply finish_eval
    exact he

theorem pack_eval {n np : Nat} {tag : UInt16} {is : List Nat} {fs : List CicVal}
    (fr : Frame ds Γ ρ vs) (h : gather ρ is = some fs) :
    ∃ p, Related ds (.indCtor tag np fs) p ∧
      evalPureExp (n+2) ds (locals Γ vs) [] (makeCtor tag (is.map (slot Γ))) = some p := by
  obtain ⟨ps, rs, he⟩ := fr.collect h
  cases is with
  | nil =>
    cases h
    exact ⟨_, .enum _ _, rfl⟩
  | cons i is =>
    cases fs with
    | nil => cases hv : ρ[i]? <;> cases hs : gather ρ is <;> simp [gather, hv, hs] at h
    | cons a as' =>
      refine ⟨_, .box rs, ?_⟩
      apply finish_eval
      simp only [evalPureRhs, he, Option.map_some]

theorem app_inv {z : Bool} {f a : Term}
    (ev : reduce (k+1) ρ (.app z f a) = some v) :
    ∃ b σ x, reduce k ρ f = some (.closure z b σ) ∧
      (if z then some .erasedTypeOrProp else reduce k ρ a) = some x ∧
      reduce k (x :: σ) b = some v := by
  rw [reduce] at ev
  cases hf : reduce k ρ f with
  | none => simp [hf] at ev
  | some fn =>
    cases fn with
    | closure w b σ =>
      by_cases hw : w = z
      · subst w
        cases z with
        | true => exact ⟨b, σ, .erasedTypeOrProp, rfl, rfl, by simpa [hf] using ev⟩
        | false =>
          cases hx : reduce k ρ a with
          | none => simp [hf, hx] at ev
          | some x => exact ⟨b, σ, x, rfl, rfl, by simpa [hf, hx] using ev⟩
      · simp [hf, hw] at ev
    | _ => simp [hf] at ev

theorem prim_inv {op : Op} (ev : reduce (k+1) ρ (.prim op) = some v) :
    ∃ x y w, ρ[1]? = some (.scalar x) ∧ ρ[0]? = some (.scalar y) ∧
      computeWord op x y = some w ∧ v = .scalar w := by
  rw [reduce] at ev
  cases h : ρ[1]? with
  | none => simp [h] at ev
  | some a =>
    cases a with
    | scalar x =>
      cases h' : ρ[0]? with
      | none => simp [h, h'] at ev
      | some b =>
        cases b with
        | scalar y =>
          cases hw : computeWord op x y with
          | none => simp [h, h', hw] at ev
          | some w => exact ⟨x, y, w, rfl, rfl, hw, by simpa [h, h', hw] using ev.symm⟩
        | _ => simp [h, h'] at ev
    | _ => simp [h] at ev

theorem proj_inv {i : Nat} {obj : Term} (ev : reduce (k+1) ρ (.proj i obj) = some v) :
    ∃ c np fs, reduce k ρ obj = some (.indCtor c np fs) ∧ fs[i]? = some v := by
  rw [reduce] at ev
  cases h : reduce k ρ obj with
  | none => simp [h] at ev
  | some a =>
    cases a with
    | indCtor c np fs => exact ⟨c, np, fs, rfl, by simpa [h] using ev⟩
    | _ => simp [h] at ev

theorem split_inv {i ar : Nat} {tag : UInt16} {yes no : Term}
    (ev : reduce (k+1) ρ (.split i tag ar yes no) = some v) :
    ∃ c np fs, ρ[i]? = some (.indCtor c np fs) ∧
      reduce k ρ (if c == tag && ar == fs.length then yes else no) = some v := by
  rw [reduce] at ev
  cases h : ρ[i]? with
  | none => simp [h] at ev
  | some a =>
    cases a with
    | indCtor c np fs => exact ⟨c, np, fs, rfl, by simpa [h] using ev⟩
    | _ => simp [h] at ev

theorem rep_inv {q : Term} (ev : reduce (k+1) ρ (.rep q) = some v) :
    reduce k ρ q = some (.quotMk v) := by
  rw [reduce] at ev
  cases h : reduce k ρ q with
  | none => simp [h] at ev
  | some a =>
    cases a <;> simp [h] at ev
    rw [ev]

/-- The motive is erased. The other slots are the trip count, the curried
    step closure and the running accumulator, in that order. -/
theorem loop_inv {i : Nat} (h : reduce (k+1) ρ (.natLoop i) = some v) :
    ∃ n f z, ρ[0]? = some (.nat n) ∧ ρ[1]? = some f ∧ ρ[2]? = some z ∧
      ((n = 0 ∧ z = v) ∨ (n ≠ 0 ∧ ∃ acc,
        reduce k [f,.nat i,z] (.app false (.app false (.var 0) (.var 1)) (.var 2)) = some acc ∧
        reduce k [.nat (n-1),f,acc] (.natLoop (i+1)) = some v)) := by
  rw [reduce] at h
  split at h <;> try contradiction
  rename_i n f z hn hf hz
  refine ⟨n,f,z,hn,hf,hz,?_⟩
  split at h
  · exact .inl ⟨by assumption, Option.some.inj h⟩
  rename_i nz
  refine .inr ⟨nz,?_⟩
  exact Option.bind_eq_some_iff.mp h

private def Simulates (ds : Table) (fuel : Nat) :=
  ∀ {n k : Nat} {t : Term} {v : CicVal} {Γ : Mask} {ρ : List CicVal} {vs : List PureVal},
    reduce fuel ρ t = some v → Frame ds Γ ρ vs → Located ds k (emit Γ k t) →
    8 * fuel ≤ n → ∃ p, Related ds v p ∧ enter n ds k vs = some p

private theorem loop_sim {fuel steps i : Nat} (e : PureEnv)
    (outer : ∀ j < fuel, Simulates ds j)
    (ev : reduce fuel ρ (.natLoop i) = some v) (fr : Frame ds Γ ρ vs)
    (enough : 8 * fuel ≤ steps+3) :
    ∃ n f z p, evalPureAtom (locals Γ vs) (slot Γ 0) = some (.nat n) ∧
      evalPureAtom (locals Γ vs) (slot Γ 1) = some f ∧
      evalPureAtom (locals Γ vs) (slot Γ 2) = some z ∧
      Related ds v p ∧ NatIter.run ds e steps n f z i = some p := by
  induction fuel generalizing steps i v Γ ρ vs with
  | zero => contradiction
  | succ k ih =>
    have read := (fr.read (preserved _ _)).2
    obtain ⟨n,f,z,hn,hf,hz,branch⟩ := loop_inv ev
    obtain ⟨_,rn,en⟩ := read _ _ hn
    cases rn
    obtain ⟨pf,rf,ef⟩ := read _ _ hf
    obtain ⟨pz,rz,ez⟩ := read _ _ hz
    suffices out : ∃ p, Related ds v p ∧ NatIter.run ds e steps n pf pz i = some p by
      obtain ⟨p,rp,ep⟩ := out
      exact ⟨n,pf,pz,p,en,ef,ez,rp,ep⟩
    rcases branch with ⟨rfl,rfl⟩ | ⟨nz,acc,happ,hr⟩
    · obtain ⟨s,rfl⟩ : ∃ s, steps = s+3 := ⟨steps-3,by omega⟩
      exact ⟨pz,rz,NatIter.done i⟩
    · obtain _|k := k
      · contradiction
      obtain ⟨c,τ,x,hg,hx,ha⟩ := app_inv happ
      obtain _|k := k
      · contradiction
      obtain ⟨b,σ,u,hf',hu,hc⟩ := app_inv hg
      obtain _|k := k
      · contradiction
      change some f = some _ at hf'
      change some (CicVal.nat i) = some _ at hu
      change some z = some _ at hx
      cases hf'
      cases hu
      cases hx
      obtain ⟨s,rfl⟩ : ∃ s, steps = s+7 := ⟨steps-7,by omega⟩
      cases rf with
      | clos cap code =>
        have ff := cap.push (.nat i)
        obtain ⟨g,rg,eg⟩ := outer (k+1) (by omega) (n := s+2) hc ff code (by omega)
        cases rg with
        | clos cap' code' =>
          have zz := cap'.push rz
          obtain ⟨a,ra,ea⟩ := outer (k+2) (by omega) (n := s+1) ha zz code' (by omega)
          have next := ((Frame.nil.push ra).push (.clos cap code)).push (.nat (n-1))
          obtain ⟨n',_,_,p,eq1,eq2,eq3,rp,run⟩ := ih (steps := s)
            (fun j hj => outer j (by omega)) hr next (by omega)
          have e1 : PureVal.nat (n-1) = PureVal.nat n' := Option.some.inj eq1
          have ee := congrArg PureVal.nat? e1
          rw [PureVal.nat_roundtrip, PureVal.nat_roundtrip] at ee
          cases ee
          cases eq2
          cases eq3
          refine ⟨p,rp,?_⟩
          rw [NatIter.step nz,applyPap ff.lengths eg]
          simp only [Option.bind_some,applyPap zz.lengths ea]
          exact run

set_option maxHeartbeats 1200000 in
/-- A single induction handles both evaluation of a function subtree and
entry into an arbitrary closure recovered from data or from the caller.
No termination, first-order restriction or target evaluation premise is needed. -/
theorem simulate {fuel n : Nat} {t : Term} (ev : reduce fuel ρ t = some v)
    (fr : Frame ds Γ ρ vs) (loc : Located ds k (emit Γ k t)) (hn : 8 * fuel ≤ n) :
    ∃ p, Related ds v p ∧ enter n ds k vs = some p := by
  induction fuel using Nat.strongRecOn generalizing n t v Γ ρ vs k with
  | ind j outer =>
    obtain _|fuel := j
    · contradiction
    have prev : ∀ j < fuel+1, Simulates ds j := fun j hj _ _ _ _ _ _ _ => outer j hj
    have ih : Simulates ds fuel := prev fuel (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m+6 := ⟨n-6, by omega⟩
    have read := fr.read (preserved _ _)
    cases t with
    | var i =>
      rw [emit] at loc
      obtain ⟨p, hp, he⟩ := read.2 i v ev
      exact ⟨p, hp, fr.enter loc he⟩
    | word w =>
      cases ev
      rw [emit] at loc
      exact ⟨_, .scalar w, fr.enter loc rfl⟩
    | string s =>
      cases ev
      rw [emit] at loc
      exact ⟨_, .string s, fr.enter loc rfl⟩
    | nat a =>
      cases ev
      rw [emit] at loc
      exact ⟨_, .nat a, fr.enter loc rfl⟩
    | natPrim op =>
      rw [emit] at loc
      rw [reduce] at ev
      simp only [Bind.bind, Option.bind_eq_some_iff] at ev
      obtain ⟨x,hx,h⟩ := ev
      split at h <;> try contradiction
      obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      cases h
      obtain ⟨_,rx,ex⟩ := read.2 _ _ hx
      obtain ⟨_,ry,ey⟩ := read.2 _ _ hy
      cases rx; cases ry
      refine ⟨_,.nat _,fr.enter loc (finish_eval ?_)⟩
      rw [evalPureRhs,evalPureAtoms,ex,evalPureAtoms,ey,evalPureAtoms]
      exact RuntimeOp.numeric_arithmetic op _ _
    | natBeq =>
      rw [emit] at loc
      rw [reduce] at ev
      simp only [Bind.bind, Option.bind_eq_some_iff] at ev
      obtain ⟨x,hx,h⟩ := ev
      split at h <;> try contradiction
      obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      cases h
      obtain ⟨_,rx,ex⟩ := read.2 _ _ hx
      obtain ⟨_,ry,ey⟩ := read.2 _ _ hy
      cases rx; cases ry
      refine ⟨_,.enum _ _,fr.enter loc (finish_eval ?_)⟩
      simp [evalPureRhs, evalPureAtoms, ex, ey, RuntimeOp.numeric_eq]
      split <;> rfl
    | natLow =>
      rw [emit] at loc
      rw [reduce] at ev
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ev
      split at h <;> try contradiction
      cases h
      obtain ⟨_,rx,ex⟩ := read.2 _ _ hx
      cases rx
      refine ⟨_,.scalar _,fr.enter loc (finish_eval ?_)⟩
      simp [evalPureRhs,evalPureAtoms,ex,RuntimeOp.numeric_low]
    | erased =>
      cases ev
      rw [emit] at loc
      exact ⟨_, .erased, fr.enter loc rfl⟩
    | stuck => contradiction
    | delta b =>
      rw [emit] at loc
      rw [reduce] at ev
      obtain ⟨p, hp, he⟩ := ih (n := m+5) ev .nil loc.tail (by omega)
      exact ⟨p, hp, fr.enter loc (tailCall (vs := []) rfl he)⟩
    | lam z b =>
      cases ev
      rw [emit] at loc
      refine ⟨_, .clos fr loc.tail, fr.enter loc (finish_eval ?_)⟩
      simp [evalPureRhs, read.1]
    | app z f a =>
      rw [emit] at loc
      obtain ⟨b, σ, x, hf, hx, hb⟩ := app_inv ev
      obtain ⟨fn, rf, ef⟩ := ih (n := m+4) hf fr loc.tail.left (by omega)
      cases rf with
      | clos cap code =>
        cases z with
        | true =>
          cases hx
          obtain ⟨p, hp, ep⟩ := ih (n := m+2) hb (.skip cap) code (by omega)
          exact ⟨p, hp, fr.enter loc (app_zero fr ef cap.lengths ep)⟩
        | false =>
          have ha : reduce fuel ρ a = some x := hx
          obtain ⟨q, rq, eq⟩ := ih (n := m+3) ha fr loc.tail.right (by omega)
          have pushed := cap.push rq
          obtain ⟨p, hp, ep⟩ := ih (n := m+1) hb pushed code (by omega)
          exact ⟨p, hp, fr.enter loc (app_live fr ef eq pushed.lengths ep)⟩
    | natLoop i =>
      rw [emit] at loc
      obtain ⟨n,f,z,p,en,ef,ez,rp,run⟩ :=
        loop_sim (steps := m+3) ((locals Γ vs).bind 3 (.nat i)) prev ev fr hn
      refine ⟨p,rp,fr.enter loc ?_⟩
      have hi : evalPureRhs (m+5) ds (locals Γ vs) (.runtimeCall (.natLiteral i) []) =
          some (.nat i) := rfl
      rw [evalPureExp,hi]
      let e := (locals Γ vs).bind 3 (.nat i)
      have aux (a : Nat) : evalPureAtom e (slot Γ a) = evalPureAtom (locals Γ vs) (slot Γ a) :=
        slot_bind (by decide : 3 < 4) _
      exact (NatIter.start_eq (k := m+3) ((aux 0).trans en) ((aux 1).trans ef) ((aux 2).trans ez)
        (show evalPureAtom e (.var 3) = some (.nat i) from rfl)).trans run
    | natCases =>
      rw [emit] at loc
      rw [reduce] at ev
      split at ev <;> try contradiction
      rename_i u zVal sVal hu hz hs
      obtain ⟨_, ru, eu⟩ := read.2 _ _ hu
      cases ru
      obtain ⟨pz, rz, ez⟩ := read.2 _ _ hz
      obtain ⟨ps, rs, es⟩ := read.2 _ _ hs
      have htest : evalPureRhs (m+5) ds (locals Γ vs) (.runtimeCall (.numeric .eq) [slot Γ 2,.scalar 0]) =
          some (.scalar (if u = 0 then 1 else 0)) := by
        rw [evalPureRhs,evalPureAtoms,eu]
        exact NatIter.zero u
      split at ev
      · rename_i huz
        subst u
        cases ev
        refine ⟨pz, rz, fr.enter loc ?_⟩
        rw [evalPureExp, htest]
        exact (slot_bind (by decide : 1 < 4) (.scalar 1)).trans ez
      · rename_i hunz
        obtain _|fuel' := fuel
        · contradiction
        obtain ⟨b, σ, x, hf', hx, hb⟩ := app_inv ev
        obtain _|fuel'' := fuel'
        · contradiction
        change some sVal = some _ at hf'
        change some (CicVal.nat (u - 1)) = some _ at hx
        cases hf'; cases hx
        cases rs with
        | @clos _ _ _ Γc vsc kc cap code =>
          have pushed := cap.push (.nat (u - 1))
          obtain ⟨p, hp, ep⟩ := outer (fuel'' + 1) (by omega) (n := m) hb pushed code (by omega)
          refine ⟨p, hp, fr.enter loc ?_⟩
          rw [ite_eq_right hunz] at htest
          rw [evalPureExp, htest]
          let e := (locals Γ vs).bind 1 (.scalar 0)
          change evalPureExp (m + 4) ds e []
            (.letVal 0 (.runtimeCall (.numeric .sub) [slot Γ 2,.scalar 1])
              (finish (.applyN (slot Γ 0) [.var 0]))) = some p
          have hsub : evalPureRhs (m+3) ds e (.runtimeCall (.numeric .sub) [slot Γ 2,.scalar 1]) =
              some (.nat (u-1)) := by
            rw [evalPureRhs,evalPureAtoms,show evalPureAtom e (slot Γ 2) = _ from
              (slot_bind (by decide : 1 < 4) _).trans eu]
            exact RuntimeOp.numeric_arithmetic .sub u 1
          rw [evalPureExp,hsub]
          apply finish_eval
          have hes : evalPureAtom (e.bind 0 (.nat (u-1))) (slot Γ 0) =
              some (.pap kc (ports (false :: Γc)).length vsc) := by
            rw [slot_bind (by decide : 0 < 4)]
            exact (slot_bind (by decide : 1 < 4) _).trans es
          rw [evalPureRhs, hes]
          change evalPureApply (m + 1) ds (.pap kc (ports (false :: Γc)).length vsc) [PureVal.nat (u - 1)] = some p
          exact applyPap pushed.lengths ep
    | prim op =>
      rw [emit] at loc
      obtain ⟨x, y, w, hx, hy, hc, rfl⟩ := prim_inv ev
      obtain ⟨_, rx, ex⟩ := read.2 _ _ hx
      obtain ⟨_, ry, ey⟩ := read.2 _ _ hy
      cases rx
      cases ry
      exact ⟨_, .scalar w, fr.enter loc (arith_eval ex ey hc)⟩
    | pack tag np is =>
      rw [emit] at loc
      rw [reduce] at ev
      obtain ⟨fs, hg, rfl⟩ := Option.map_eq_some_iff.mp ev
      obtain ⟨p, hp, ep⟩ := pack_eval (tag := tag) (np := np) (n := m+4) fr hg
      exact ⟨p, hp, fr.enter loc ep⟩
    | proj i obj =>
      rw [emit] at loc
      obtain ⟨c, np, fs, ha, hx⟩ := proj_inv ev
      obtain ⟨q, rq, eq⟩ := ih (n := m+4) ha fr loc.tail (by omega)
      obtain ⟨p, hp, ep⟩ := proj_eval (n := m+2) fr eq rq hx
      exact ⟨p, hp, fr.enter loc ep⟩
    | split i tag ar yes no =>
      rw [emit] at loc
      obtain ⟨c, np, fs, hv, he⟩ := split_inv ev
      split at he
      next h =>
        obtain ⟨p, hp, ep⟩ := ih (n := m+1) he fr loc.tail.left (by omega)
        exact ⟨p, hp, fr.enter loc (branch_eval fr hv (by rw [ite_eq_left h]; exact ep))⟩
      next h =>
        obtain ⟨p, hp, ep⟩ := ih (n := m+2) he fr loc.tail.right (by omega)
        exact ⟨p, hp, fr.enter loc (branch_eval fr hv (by rw [ite_eq_right h]; exact ep))⟩
    | mkQ a =>
      rw [emit] at loc
      rw [reduce] at ev
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
      obtain ⟨p, hp, ep⟩ := ih (n := m+5) hv fr loc.tail (by omega)
      exact ⟨p, .quot hp, fr.enter loc (tailCall read.1 ep)⟩
    | rep q =>
      rw [emit] at loc
      obtain ⟨p, hp, ep⟩ := ih (n := m+5) (rep_inv ev) fr loc.tail (by omega)
      cases hp with
      | quot r => exact ⟨p, r, fr.enter loc (tailCall read.1 ep)⟩

/-! ## Reading the computational fragment of an export

A binder's quantity and the fact that it denotes a proposition are distinct.
For example, in (P : Prop) (h : P), P has both flags and h has only the first.
A family (α : Type u) has only the first, so its elements remain live.
-/
structure Binder where
  zero : Bool
  propFamily : Bool
  domains : Mask
  ty : KExpr

def endsInSort : KExpr → Option KLevel
  | .sort u => some u
  | .forallE _ _ b => endsInSort b
  | _ => none

def propFamily (ty : KExpr) : Bool :=
  (endsInSort ty).any KLevel.isAlwaysZero

def namedProp (env : KEnv) (n : KName) (us : List KLevel) : Bool :=
  if [KName.mkSimple "Eq", .mkSimple "True", .mkSimple "False",
      .mkSimple "And", .mkSimple "Or", .mkSimple "Not"].contains n then true else
  match env.findDecl? n with
  | some (.defn _ ps ty ..) | some (.opaqueDecl _ ps ty ..) | some (.axiomDecl _ ps ty) =>
    propFamily (ty.instLevels (ps.zip us))
  | _ =>
    match env.findIndType? n with
    | some it => propFamily (it.type.instLevels (it.levelParams.zip us))
    | none => false

/-- Type aliases such as outParam can hide the telescope of a bound
predicate. Only unfold a transparent head in type position. -/
private def binderType (env : CompileEnv) (t : KExpr) : KExpr :=
  match t with
  | .app .. | .letE .. => TypedCore.typeHead env 4 t
  | _ => t

def zeroType (env : KEnv) (ctx : List Binder) : KExpr → Bool
  | .sort _ => true
  | .forallE _ a b | .letE _ a _ b =>
    zeroType env (⟨false, propFamily (binderType env a), [], a⟩ :: ctx) b
  | e@(.app f _) => zeroType env ctx f || isTypeOrMotiveFormer (binderType env e)
  | .bvar i => (ctx[i]?).any Binder.propFamily
  | .const n us => namedProp env n us
  | _ => false

def domains (env : KEnv) (ctx : List Binder) : KExpr → Mask
  | .forallE _ a b =>
    let z := zeroType env ctx a
    z :: domains env (⟨z, propFamily (binderType env a), [], a⟩ :: ctx) b
  | _ => []

def binder (env : KEnv) (ctx : List Binder) (ty : KExpr) : Binder :=
  ⟨zeroType env ctx ty, propFamily (binderType env ty), domains env ctx ty, ty⟩

/-- A proof of a bound predicate must supply its entire telescope.
A proposition or a type family is itself a type, not a proof. -/
def proofDomain (env : CompileEnv) (ctx : List KExpr) : KExpr → Bool
  | .forallE _ a b | .letE _ a _ b => proofDomain env (a :: ctx) b
  | e =>
    match e.getAppFnArgs with
    | (.bvar i, args) => ctx[i]?.any fun t =>
      let ty := binderType env t
      codomainIsAlwaysSortZero ty && (binderTypes ty).length == args.length
    | (.const _ (_ :: _), _) =>
      -- A polymorphic type former such as autoParam can return Prop
      -- at this instantiation, even when its generic result is Sort u.
      match TypedCore.inferType? env [] (ctx[·]?) e with
      | some (.sort u) => u.isAlwaysZero
      | _ => isPropProofType env e
    | _ => isPropProofType env e

/-- Recover the next domain from a dependent eliminator's instantiated
motive. A projected function in a recursive table can have no visible
telescope. In that case require a proof-typed operand and let reduction
check the actual closure. A known non-function never takes another slot. -/
def resultProofSlot (env : CompileEnv) (ctx : List KExpr) (f a : KExpr) : Bool := Id.run do
  let infer := TypedCore.inferType? env [] (ctx[·]?)
  if let some t := infer f then
    let .forallE _ d _ := TypedCore.typeHead env 12 t | return false
    return proofDomain env ctx d
  let (.proj .., _) := f.getAppFnArgs | return false
  return (infer a).any (proofDomain env ctx)

/-- Open terms may call through locals and dependent match results whose
masks are unavailable. Public closed applications use the exported mask.
Reduction checks the recovered quantity against the actual closure. -/
private def openProofSlot (env : KEnv) : List Binder → Mask → KExpr → KExpr → Bool
  | [], _, _, _ => false
  | ctx, ms, f, a => ms.isEmpty && resultProofSlot env (ctx.map Binder.ty) f a

/-- Canonicalize binder annotations only. Variables are already de Bruijn indices. -/
def alpha : KExpr → KExpr
  | .app f a => .app (alpha f) (alpha a)
  | .lam _ t b => .lam .anonymous (alpha t) (alpha b)
  | .forallE _ t b => .forallE .anonymous (alpha t) (alpha b)
  | .letE _ t a b => .letE .anonymous (alpha t) (alpha a) (alpha b)
  | .proj n i a => .proj n i (alpha a)
  | t => t

private def equalityRecursor (rv : KRecVal) : Bool := Id.run do
  let [⟨ctor,0,.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ (.bvar 0))))⟩] := rv.rules | return false
  return rv.name == .mkStr2 "Eq" "rec" && rv.k && rv.all == [.mkSimple "Eq"] &&
    ctor == .mkStr2 "Eq" "refl" && rv.numParams == 2 && rv.numIndices == 1 &&
    rv.numMotives == 1 && rv.numMinors == 1 && rv.levelParams.length == 2

private def constantMotive : KExpr → Bool
  | .lam _ _ (.lam _ _ body) =>
    let apply := fun x => substBVar0 0 x (substBVar0 0 x body)
    apply (.sort .zero) == apply (.sort (.succ .zero))
  | _ => false

-- Logical models for the two permitted values of the opaque Init
-- platform primitive. The subtype proof is an erased argument.
private def natTy := KExpr.const (.mkSimple "Nat") []
private def unitTy := KExpr.const (.mkSimple "Unit") []
private def widthPred : KExpr :=
  let eq := fun n =>
    let x := KExpr.lit (.natVal n)
    let numeral := KExpr.mkApps (.const (.mkStr2 "OfNat" "ofNat") [.zero])
      [natTy,x,.app (.const (.mkSimple "instOfNatNat") []) x]
    KExpr.mkApps (.const (.mkSimple "Eq") [.succ .zero]) [natTy,.bvar 0,numeral]
  .lam .anonymous natTy (KExpr.mkApps (.const (.mkSimple "Or") []) [eq 32,eq 64])

def widthType := KExpr.forallE .anonymous unitTy
  (KExpr.mkApps (.const (.mkSimple "Subtype") [.succ .zero]) [natTy,widthPred])

def widthBody (bits : Nat) := KExpr.lam .anonymous unitTy
  (KExpr.mkApps (.const (.mkStr2 "Subtype" "mk") [.succ .zero])
    [natTy,widthPred,.lit (.natVal bits),.sort .zero])

-- A closed USize round trip need not unfold Nat.modCore at 2^64.
-- Match the Init wrappers (including the BitVec dictionary) before
-- evaluating. Other definitions and open operands keep their own bodies.
private def wordLiteral (env : KEnv) (arg : KExpr) : Option Nat := do
  let bits := KName.mkStr3 "System" "Platform" "getNumBits"
  let some (.defn _ [] ty body none) := env.findDecl? bits | none
  guard (alpha ty == widthType)
  let w ← [32,64].find? fun w => body == widthBody w
  let nat := natTy
  let word := KExpr.const (.mkSimple "USize") []
  let width := KExpr.const (.mkStr3 "System" "Platform" "numBits") []
  let vec := KExpr.app (.const (.mkSimple "BitVec") []) width
  let pack := KExpr.app (.const (.mkStr2 "USize" "ofBitVec") [])
  let unpack := fun i => KExpr.app (.const (.mkStr2 "USize" "toBitVec") []) (.bvar i)
  let matchesDef : String → KExpr → Bool := fun (op : String) (rhs : KExpr) =>
    match env.findDecl? (.mkStr2 "USize" op) with
    | some (.defn _ [] _ v none) => alpha v == rhs
    | _ => false
  guard (matchesDef "toNat" (.lam .anonymous word
    (KExpr.mkApps (.const (.mkStr2 "BitVec" "toNat") []) [width,unpack 0])))
  guard (matchesDef "ofNat" (.lam .anonymous nat
    (pack (KExpr.mkApps (.const (.mkStr2 "BitVec" "ofNat") []) [width,.bvar 0]))))
  let bound := 2^w
  let rec go : Nat → KExpr → Option Nat
    | 0, _ => none
    | k+1, e => do
      match e.getAppFnArgs with
      | (.const n [], [x]) =>
        guard (n == .mkStr2 "USize" "ofNat")
        match x.getAppFnArgs with
        | (.lit (.natVal v), []) => return v % bound
        | (.const f [.zero], [ty,.lit (.natVal v),.app (.const inst []) (.lit (.natVal v'))]) =>
          guard (f == .mkStr2 "OfNat" "ofNat" && ty == nat && inst == .mkSimple "instOfNatNat" && v == v')
          return v % bound
        | _ => none
      | (.const (.str (.str .anonymous "USize") op) [], [a,b]) =>
        let (cls,fn) ← match op with
          | "add" => some ("Add","hAdd")
          | "sub" => some ("Sub","hSub")
          | "mul" => some ("Mul","hMul")
          | _ => none
        let dictionary := KExpr.mkApps (.const (.mkSimple ("instH" ++ cls)) [.zero])
          [vec,.app (.const (.mkStr2 "BitVec" ("inst" ++ cls)) []) width]
        let rhs := KExpr.mkApps (.const (.mkStr2 ("H" ++ cls) fn) [.zero,.zero,.zero])
          [vec,vec,vec,dictionary,unpack 1,unpack 0]
        guard (matchesDef op (.lam .anonymous word (.lam .anonymous word (pack rhs))))
        let x ← go k a
        let y ← go k b
        return (if op == "add" then x+y else if op == "sub" then x+bound-y else x*y) % bound
      | _ => none
  go 128 arg

-- Normalize inside definitions, preserving the compositional application
-- rule for external arguments and the independently checked entry mask.
private def simplifyBody (env : KEnv) : KExpr → KExpr
  | .app f a =>
    let f := simplifyBody env f
    let a := simplifyBody env a
    match f, a with
    | .const (.str (.str .anonymous "USize") "toNat") [], _ =>
      match wordLiteral env a with
      | some x => .lit (.natVal x)
      | none => .app f a
    | .app (.app (.app (.app (.app (.const n us) ty) lhs) motive) minor) rhs, _ =>
      if n == .mkStr2 "Eq" "rec" && us.length == 2 &&
          (lhs == rhs || constantMotive motive) && (env.findRec? n).any equalityRecursor then
        minor
      else if let some fn := NatMethod.project? env n us ty lhs motive minor then
        .app (.app fn rhs) a
      else .app f a
    | .app (.const n []) (.lit (.strVal x)), .lit (.strVal y) =>
      if n == .mkStr3 "String" "Internal" "append" && (env.findDecl? n).any (fun
          | .defn _ [] _ (.const target []) none => target == .mkStr2 "String" "append"
          | _ => false) then
        .lit (.strVal (x.append y))
      else .app f a
    | _, _ => .app f a
  | .lam n t b => .lam n t (simplifyBody env b)
  | .letE n t a b => .letE n t (simplifyBody env a) (simplifyBody env b)
  | .proj n i a => .proj n i (simplifyBody env a)
  | e => e

/-- Only transparent definitions without external implementations can be
substituted. Keeping the refusal reasons in lookup prevents name overrides
of even the primitive operations by an axiom or opaque declaration. -/
inductive Global where
  | delta (params : List KName) (ty body : KExpr)
  | proof
  | intrinsic (name : KName)
  | refuse (why : EraseError)
  deriving DecidableEq

def lookup (env : KEnv) (n : KName) : Global :=
  if n == .mkStr2 "Classical" "choice" then .refuse .choice else
  match env.findDecl? n with
  | some (.axiomDecl ..) => .refuse (.axiomDecl n)
  | some (.opaqueDecl ..) => .refuse (.opaqueDecl n)
  | some (.defn _ _ _ _ (some sym)) => .refuse (.unverifiedExtern n sym)
  | some (.defn _ ps ty body none) => .delta ps ty (simplifyBody ⟨env.decls,[]⟩ (alpha body))
  | some (.thm ..) => .proof
  | _ => .intrinsic n

structure Source where
  term : Term
  mask : Mask := []

def Source.call (f a : Source) : Source :=
  ⟨.app (f.mask.headD false) f.term a.term, f.mask.drop 1⟩

def eta (ms : Mask) (body : Term) : Source := ⟨ms.foldr Term.lam body, ms⟩

abbrev Resolve := KName → List KLevel → Except EraseError Source

structure SelfRef where
  name : KName
  levels : List KLevel
  mask : Mask

def fieldMask (env : KEnv) (c : KCtorVal) (us : List KLevel) : Mask :=
  ((domains env [] (c.type.instLevels (c.levelParams.zip us))).drop c.numParams).take c.numFields

def telescope (env : KEnv) (ctx : List Binder) : KExpr → List Binder
  | .forallE _ a b =>
    let x := binder env ctx a
    x :: telescope env (x :: ctx) b
  | _ => []

/-- Project by the index in the *source* telescope, counting only earlier
computational fields for the dense record representation. -/
def project (env : KEnv) (n : KName) (i : Nat) (obj : Term) : Except EraseError Source := do
  let some c := TypedCore.structureCtor? env n | throw (.badLayout n)
  let fs := ((telescope env [] c.type).drop c.numParams).take c.numFields
  let some x := fs[i]? | throw (.badLayout n)
  -- A projection carries no universe arguments. For structures such
  -- as PProd in Nat.brecOn, a zero universe can erase a field. Use a
  -- dense index only if the object retains every potentially live
  -- field. Fixed proof fields (e.g. Subtype.property) take no slots.
  let zeros := c.levelParams.map fun _ => KLevel.zero
  if fs.map Binder.zero != fieldMask env c zeros then
    unless fs.length == c.numFields && !x.zero do throw (.badLayout n)
    let count := (fs.map Binder.zero).count false
    let index := ((fs.take i).map Binder.zero).count false
    let read := Term.split 0 0 count (.proj index (.var 0)) .stuck
    return ⟨.app false (.lam false read) obj, x.domains⟩
  if x.zero then return ⟨.erased, []⟩
  return ⟨.proj (((fs.take i).map Binder.zero).count false) obj, x.domains⟩

/-- The simulation packs only live fields. This is the environment of a
constructor after parameters have been removed, in source order. -/
def denseFields (denote : KExpr → CicVal) : List Binder → List KExpr → List CicVal
  | b :: bs, x :: xs =>
    let tail := denseFields denote bs xs
    if b.zero then tail else denote x :: tail
  | _, _ => []

private theorem denseFields_get {bs : List Binder} {xs : List KExpr} {i : Nat}
    {b : Binder} {x : KExpr} (denote : KExpr → CicVal)
    (hb : bs[i]? = some b) (live : b.zero = false) (hx : xs[i]? = some x) :
    (denseFields denote bs xs)[((bs.take i).map Binder.zero).count false]? = some (denote x) := by
  induction i generalizing bs xs with
  | zero =>
    cases bs <;> cases xs <;> simp at hb hx
    subst_vars
    simp [denseFields, live]
  | succ i ih =>
    cases bs with
    | nil => simp at hb
    | cons y bs =>
      cases xs with
      | nil => simp at hx
      | cons z xs =>
        simp only [List.getElem?_cons_succ] at hb hx
        cases hy : y.zero <;> simpa [denseFields, hy] using ih hb hx

/-- Connect the executable reducer to projection simulation. Given the
denotations of the arguments, skipping constructor parameters and erased
fields yields the same live value in the dense CIC semantics. -/
theorem normalized_projection_eval {env : KEnv} {n : KName} {i : Nat}
    {obj field : KExpr} (denote : KExpr → CicVal)
    (h : TypedCore.normalizeProj? env n i obj = some field) :
    ∃ cv us args, TypedCore.structureCtor? env n = some cv ∧
      obj.getAppFnArgs = (.const cv.name us, args) ∧
      let fs := ((telescope env [] cv.type).drop cv.numParams).take cv.numFields
      ∀ b, fs[i]? = some b → b.zero = false →
      reduce 2 [.indCtor cv.cidx.toUInt16 cv.numParams
        (denseFields denote fs (args.drop cv.numParams))]
        (.proj (((fs.take i).map Binder.zero).count false) (.var 0)) = some (denote field) := by
  obtain ⟨cv, us, args, hc, ho, _, _, hx⟩ := TypedCore.normalizeProj_sound h
  refine ⟨cv, us, args, hc, ho, ?_⟩
  intro fs b hb live
  exact denseFields_get denote hb live (by simpa only [List.getElem?_drop] using hx)

-- Use the same dense constructor fields as projections and recursors.
-- The validity and bounds proofs occupy no slots.
private def stringLiteral (s : String) : Term :=
  let box := fun (params : Nat) (x : Term) => Term.app false (.lam false (.pack 0 params [0])) x
  let bytes := s.toUTF8.data.foldr (init := Term.pack 0 1 []) fun b tail =>
    let byte := box 0 (box 1 (box 1 (.nat b.toNat)))
    .app false (.app false (.lam false (.lam false (.pack 1 1 [1,0]))) byte) tail
  box 0 (box 0 (box 1 bytes))

/-- Decode expression structure independently of the depth of delta unfolding.
Recursive occurrences in recursor equations denote the recursor itself.
A let is a strict single beta redex. -/
def readExpr (env : KEnv) (resolve : Resolve) (self : Option SelfRef)
    (ctx : List Binder) : KExpr → Except EraseError Source
  | .bvar i => .ok ⟨.var i, (ctx[i]?.map Binder.domains).getD []⟩
  | .fvar _ => .error .unsupported
  | .lit (.strVal s) =>
    -- A full export can inspect the constructors of String. Partial
    -- exports use intrinsic String, whose payload is a byte array.
    .ok ⟨if (env.findIndType? (.mkSimple "String")).isSome then stringLiteral s
         else .string s, []⟩
  | .lit (.natVal n) => .ok ⟨.nat n, []⟩
  | .forallE .. | .sort _ => .ok ⟨.erased, []⟩
  | .const n us =>
    match self with
    | some s =>
      if s.name == n && s.levels == us then
        let i := ctx.length + s.mask.length
        .ok ⟨.app false (.var i) (.var i), s.mask⟩
      else resolve n us
    | none => resolve n us
  | .app f a => do
    let fn ← readExpr env resolve self ctx f
    -- An erased slot has no runtime operand. Its proof may be absent
    -- from a public export. The mask comes from the decoded callee.
    if fn.mask.headD false then return fn.call ⟨.erased, []⟩
    if openProofSlot env ctx fn.mask f a then
      return ⟨.app true fn.term .erased, []⟩
    let arg ← readExpr env resolve self ctx a
    return fn.call arg
  | .lam _ ty b => do
    let x := binder env ctx ty
    let body ← readExpr env resolve self (x :: ctx) b
    return ⟨.lam x.zero body.term, x.zero :: body.mask⟩
  | .letE _ ty a b => do
    let x := binder env ctx ty
    let val ← if x.zero then pure (Source.mk .erased x.domains)
      else readExpr env resolve self ctx a
    let body ← readExpr env resolve self ({ x with domains := val.mask } :: ctx) b
    return ⟨.app x.zero (.lam x.zero body.term) val.term, body.mask⟩
  | .proj n i a => do
    let val ← readExpr env resolve self ctx a
    project env n i val.term

def prim? (n : KName) : Option Op :=
  if n == .mkStr2 "UInt64" "add" then some .add else
  if n == .mkStr2 "UInt64" "sub" then some .sub else
  if n == .mkStr2 "UInt64" "mul" then some .mul else
  if n == .mkStr2 "UInt64" "land" then some .bitAnd else
  if n == .mkStr2 "UInt64" "lor" then some .bitOr else
  if n == .mkStr2 "UInt64" "xor" then some .bitXor else
  if n == .mkStr2 "UInt64" "shiftLeft" then some .shl else
  if n == .mkStr2 "UInt64" "shiftRight" then some .lshr else
  none

def natPrim? (n : KName) : Option NatArith :=
  if n == .mkStr2 "Nat" "add" then some .add else
  if n == .mkStr2 "Nat" "sub" then some .sub else
  if n == .mkStr2 "Nat" "mul" then some .mul else none

def ctorSource (env : KEnv) (c : KCtorVal) (us : List KLevel) : Except EraseError Source := do
  unless us.length == c.levelParams.length do throw (.badLevels c.name)
  let ms := domains env [] (c.type.instLevels (c.levelParams.zip us))
  unless c.cidx < 65536 && ms.length == c.numParams + c.numFields do
    throw (.badLayout c.name)
  let indices := (ms.drop c.numParams).zipIdx.filterMap fun (z, i) =>
    if z then none else some (c.numFields - 1 - i)
  return eta ms (.pack c.cidx.toUInt16 c.numParams indices)

/-- Supply the projected fields to a minor in telescope order. The source
minor still consumes proof arguments, which take no field in the record. -/
def feedFields (major : Nat) (ms : Mask) (fn : Term) : Term :=
  (ms.foldl (fun (s : Term × Nat) z =>
    if z then (.app true s.1 .erased, s.2)
    else (.app false s.1 (.proj s.2 (.var major)), s.2 + 1)) (fn, 0)).1

def casesSource (env : KEnv) (n : KName) (us : List KLevel) : Except EraseError Source := do
  let some it := env.findIndType? n | throw (.unknown (.str n "casesOn"))
  let cs := env.findCtorListForInd n
  unless us.length == it.levelParams.length + 1 do throw (.badLevels n)
  let ls := us.drop 1
  let ms := domains env [] (it.type.instLevels (it.levelParams.zip ls))
  let args := ms.take it.numParams ++ [true] ++ ms.drop it.numParams ++
    [false] ++ List.replicate cs.length false
  let mut body := Term.stuck
  for c in cs.reverse do
    let fields := fieldMask env c ls
    unless c.cidx < cs.length && c.cidx < 65536 && fields.length == c.numFields do
      throw (.badLayout n)
    let arm := feedFields cs.length fields (.var (cs.length - 1 - c.cidx))
    body := .split cs.length c.cidx.toUInt16 (fields.count false) arm body
  return eta args body

/-- The exported iota equation receives parameters, motives and minors,
followed by the constructor fields. Indices and the major are not part of
that prefix. Self application ties the recursive equations under the lambdas,
without recursively expanding the recursor in the compiler. -/
def recSource (env : KEnv) (resolve : Resolve) (rv : KRecVal)
    (us : List KLevel) : Except EraseError Source := do
  unless rv.levelParams.length == us.length do throw (.badLevels rv.name)
  let u := rv.levelParams.zip us
  let ms := domains env [] (rv.type.instLevels u)
  let pre := rv.numParams + rv.numMotives + rv.numMinors
  unless ms.length == pre + rv.numIndices + 1 do throw (.badLayout rv.name)
  if ms.getLast? == some true then
    -- An impossible branch is representable but cannot return data.
    -- Only a transport-free application above can bypass the stuck term.
    if equalityRecursor rv || (rv.name == .mkStr2 "False" "rec" &&
        rv.all == [.mkSimple "False"] && rv.rules.isEmpty && rv.numMinors == 0 &&
        rv.numParams == 0 && rv.numIndices == 0 && rv.numMotives == 1 &&
        ms == [true,true]) then return eta ms .stuck
    throw (.badLayout rv.name)
  let mut body := Term.stuck
  for rule in rv.rules.reverse do
    let some c := env.findCtor? rule.ctor | throw (.badLayout rv.name)
    let fs := fieldMask env c (us.drop (us.length - c.levelParams.length))
    unless rv.all.contains c.induct && c.cidx < 65536 && c.numFields == rule.nfields &&
        fs.length == rule.nfields do throw (.badLayout rv.name)
    let rhs ← readExpr env resolve (some ⟨rv.name, us, ms⟩) [] (rule.rhs.instLevels u)
    let fn := (ms.take pre).zipIdx.foldl (fun t (z, i) =>
      Term.app z t (.var (ms.length - 1 - i))) rhs.term
    let arm := feedFields 0 fs fn
    body := .split 0 c.cidx.toUInt16 (fs.count false) arm body
  let fix := Term.lam false (.app false (.var 0) (.var 0))
  return ⟨.app false fix (.lam false (eta ms body).term), ms⟩

def intrinsic (env : KEnv) (resolve : Resolve) (n : KName) (us : List KLevel) :
    Except EraseError Source := do
  if let some op := natPrim? n then
    unless us.isEmpty do throw (.badLevels n)
    return eta [false, false] (.natPrim op)
  if n == .mkStr2 "Nat" "beq" then
    unless us.isEmpty do throw (.badLevels n)
    return eta [false, false] .natBeq
  if n == .mkStr2 "Bool" "true" || n == .mkStr2 "Bool" "false" then
    unless us.isEmpty do throw (.badLevels n)
    return ⟨.pack (if n == .mkStr2 "Bool" "true" then 1 else 0) 0 [], []⟩
  if n == .mkStr2 "Bool" "not" then
    unless us.isEmpty do throw (.badLevels n)
    return eta [false] (.split 0 0 0 (.pack 1 0 []) (.split 0 1 0 (.pack 0 0 []) .stuck))
  if n == .mkStr2 "Bool" "and" then
    unless us.isEmpty do throw (.badLevels n)
    return eta [false,false] (.split 1 0 0 (.pack 0 0 []) (.split 1 1 0 (.var 0) .stuck))
  if n == .mkStr2 "Bool" "or" then
    unless us.isEmpty do throw (.badLevels n)
    return eta [false,false] (.split 1 0 0 (.var 0) (.split 1 1 0 (.pack 1 0 []) .stuck))
  if n == .mkStr2 "Bool" "rec" then
    unless us.length == 1 do throw (.badLevels n)
    return eta [true,false,false,false] (.split 0 0 0 (.var 2) (.split 0 1 0 (.var 1) .stuck))
  if let some op := prim? n then
    unless us.isEmpty do throw (.badLevels n)
    return eta [false, false] (.prim op)
  -- Natural literals and successors use the unbounded Nat representation.
  -- The kernel recursor must consume that representation even when its
  -- inductive block is present. A generic constructor split cannot do so.
  if n == .mkStr2 "Nat" "zero" then
    unless us.isEmpty do throw (.badLevels n)
    return ⟨.nat 0, []⟩
  if n == .mkStr2 "Nat" "rec" then
    unless us.length == 1 do throw (.badLevels n)
    return eta [true,false,false,false] (.natLoop 0)
  if n == .mkStr2 "Nat" "casesOn" && (env.findRec? n).isNone then
    unless us.length == 1 do throw (.badLevels n)
    return eta [true,false,false,false] .natCases
  if n == .mkStr2 "Nat" "succ" then
    unless us.isEmpty do throw (.badLevels n)
    return eta [false] (.app false (.lam false (.natPrim .add)) (.nat 1))
  if n == .mkStr2 "UInt64" "ofNat" then
    unless us.isEmpty do throw (.badLevels n)
    return eta [false] .natLow
  let quotKind ← match env.findDecl? n with
    | some (.quotDecl _ params _ kind) => do
      unless params.length == us.length do throw (.badLevels n)
      pure (some kind)
    | _ => pure (if n == .mkStr2 "Quot" "mk" then some KQuotKind.ctor
                else if n == .mkStr2 "Quot" "lift" then some KQuotKind.lift else none)
  if let some kind := quotKind then
    match kind with
    | .ctor => return eta [true, true, false] (.mkQ (.var 0))
    | .lift => return eta [true, true, true, false, true, false] (.app false (.var 2) (.rep (.var 0)))
    | .type | .ind => return ⟨.erased, []⟩
  if let some c := env.findCtor? n then return ← ctorSource env c us
  if let some rv := env.findRec? n then return ← recSource env resolve rv us
  if let .str ind "casesOn" := n then return ← casesSource env ind us
  if (env.findIndType? n).isSome || [KName.mkSimple "Nat", .mkSimple "UInt64", .mkSimple "Bool",
      .mkSimple "Quot", .mkSimple "Eq", .mkSimple "True", .mkSimple "False"].contains n then
    return ⟨.erased, []⟩
  throw (.unknown n)

def resolveGlobal (env : KEnv) (next : Resolve) (us : List KLevel) :
    Global → Except EraseError Source
  | .refuse why => .error why
  | .proof => .ok ⟨.erased, []⟩
  | .intrinsic n => intrinsic env next n us
  | .delta ps _ body => do
    unless ps.length == us.length do throw .unsupported
    let b ← readExpr env next none [] (body.instLevels (ps.zip us))
    return ⟨.delta b.term, b.mask⟩

def resolveAt (env : KEnv) (get : KName → Global) : Nat → Resolve
  | 0 => fun _ _ => .error .deltaDepth
  | d+1 => fun n us => resolveGlobal env (resolveAt env get d) us (get n)

def resolveBase (env : KEnv) : Resolve :=
  resolveAt env (lookup env) (env.decls.length + 2)

def decode (env : KEnv) : KExpr → Except EraseError Source :=
  readExpr env (resolveBase env) none []

/-- Source evaluation never consults the replacement table or any ANF code. -/
def evalCic (fuel : Nat) (env : KEnv) (subst : List CicVal) (e : KExpr) : Option CicVal :=
  (decode env e).toOption.bind fun src => reduce fuel subst src.term

def applyArgs (fuel : Nat) : CicVal → List CicVal → Option CicVal
  | v, [] => some v
  | .closure z b σ, x :: xs => do
    let r ← reduce fuel ((if z then .erasedTypeOrProp else x) :: σ) b
    applyArgs fuel r xs
  | _, _ :: _ => none

def evalCicApp (fuel : Nat) (env : KEnv) (n : KName) (args : List CicVal)
    (us : List KLevel := []) : Option CicVal := do
  let fn ← evalCic fuel env [] (.const n us)
  applyArgs fuel fn args

/-! ## Closed, definitionally equal replacement rules -/

def levelClosed (ps : List KName) : KLevel → Bool
  | .zero => true
  | .param n => ps.contains n
  | .succ u => levelClosed ps u
  | .max u v | .imax u v => levelClosed ps u && levelClosed ps v

def wellScoped (ps : List KName) (d : Nat) : KExpr → Bool
  | .bvar i => i < d
  | .fvar _ => false
  | .sort u => levelClosed ps u
  | .const _ us => us.all (levelClosed ps)
  | .app f a => wellScoped ps d f && wellScoped ps d a
  | .lam _ a b | .forallE _ a b => wellScoped ps d a && wellScoped ps (d+1) b
  | .letE _ a v b => wellScoped ps d a && wellScoped ps d v && wellScoped ps (d+1) b
  | .proj _ _ a => wellScoped ps d a
  | .lit _ => true

def bareEq (l : KLevel) (ty lhs rhs : KExpr) : KExpr :=
  .app (.app (.app (.const (.mkSimple "Eq") [l]) ty) lhs) rhs

def reflTerm (l : KLevel) (ty lhs : KExpr) : KExpr :=
  .app (.app (.const (.mkStr2 "Eq" "refl") [l]) ty) lhs

/-- Check the entire type, including its equality universe, sides and level
vectors. For this decidable subset we also require a reflexivity proof term.
There is no stripping of hypotheses, applications or universe parameters. -/
def bareWitness (env : KEnv) (r : KCsimpRule) : Bool :=
  match lookup env r.srcConst, env.findDecl? r.proofThm with
  | .delta ps ty body, some (.thm _ qs thmTy proof) =>
    match thmTy with
    | .app (.app (.app (.const _ [l]) _) _) _ =>
      let lhs := KExpr.const r.srcConst (ps.map KLevel.param)
      let rhs := KExpr.const r.targetConst (ps.map KLevel.param)
      ps == qs && decide ps.Nodup && levelClosed ps l &&
        wellScoped ps 0 ty && wellScoped ps 0 body &&
        thmTy == bareEq l ty lhs rhs && proof == reflTerm l ty lhs
    | _ => false
  | _, _ => false

def checkBareCsimpDefEq (env : KEnv) (r : KCsimpRule) : Bool :=
  bareWitness env r && decide (lookup env r.srcConst = lookup env r.targetConst)

def baseEnv (env : KEnv) : KEnv := { env with csimpRules := [] }

def ValidRule (env : KEnv) (r : KCsimpRule) : Prop :=
  bareWitness env r = true ∧
  ∀ (fuel : Nat) (args : List CicVal) (us : List KLevel),
    evalCicApp fuel (baseEnv env) r.srcConst args us =
    evalCicApp fuel (baseEnv env) r.targetConst args us

def VerifiedCsimpEnv (env : KEnv) : Prop :=
  ∀ r ∈ env.csimpRules, ValidRule env r

def checkRules (env : KEnv) : Bool := env.csimpRules.all (checkBareCsimpDefEq env)

theorem lookup_congr {env : KEnv} {a b : KName} (h : lookup env a = lookup env b)
    (us : List KLevel) :
    decode env (.const a us) = decode env (.const b us) := by
  change resolveGlobal env _ us (lookup env a) = resolveGlobal env _ us (lookup env b)
  rw [h]

theorem checkBareCsimpDefEq_sound {env : KEnv} {r : KCsimpRule}
    (h : checkBareCsimpDefEq env r = true) : ValidRule env r := by
  simp only [checkBareCsimpDefEq, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro fuel args us
  have eq : lookup (baseEnv env) r.srcConst = lookup (baseEnv env) r.targetConst := h.2
  unfold evalCicApp evalCic
  rw [lookup_congr eq us]

theorem checkRules_sound {env : KEnv} (h : checkRules env = true) :
    VerifiedCsimpEnv env := by
  intro r hr
  exact checkBareCsimpDefEq_sound (List.all_eq_true.mp h r hr)

def redirect (env : KEnv) (n : KName) : KName :=
  match env.csimpRules.find? (fun r => r.srcConst == n) with
  | some r => r.targetConst
  | none => n

/-- For the compiler the table is used at every delta lookup, including
lookups in the bodies of other definitions and recursor equations. -/
def rewritten (env : KEnv) (n : KName) : Global := lookup env (redirect env n)

theorem rewritten_sound {env : KEnv} (h : checkRules env = true) :
    rewritten env = lookup env := by
  funext n
  unfold rewritten redirect
  cases hr : env.csimpRules.find? (fun r => r.srcConst == n) with
  | none => rfl
  | some r =>
    have hm := List.mem_of_find?_eq_some hr
    have found := List.find?_some hr
    have hn : r.srcConst = n := eq_of_beq found
    have hc := List.all_eq_true.mp h r hm
    simp only [checkBareCsimpDefEq, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hn ▸ hc.2.symm

def declaredNames : KDecl → List KName
  | .defn n .. | .opaqueDecl n .. | .axiomDecl n .. | .thm n .. | .quotDecl n .. => [n]
  | .auxRec r => [r.name]
  | .indBlock ts cs rs => ts.map (·.name) ++ cs.map (·.name) ++ rs.map (·.name)

/-- Integrity of the exported name table and semantic validity of rewrites.
The simulation below in fact does not need uniqueness (lookup is first-match). -/
structure CicEnvWf (env : KEnv) : Prop where
  unique : (env.decls.flatMap declaredNames).Nodup
  verified : VerifiedCsimpEnv env

/-- A closed entry is called with an arbitrary prefix of its telescope.
The caller's environment lists the newest argument first. -/
def wrapper (fn : Source) (i : Nat) : Nat → Source
  | 0 => ⟨.delta fn.term, fn.mask⟩
  | n+1 => (wrapper fn (i+1) n).call ⟨.var i, []⟩

def compileSource (mask : Mask) (fn : Source) : Except EraseError AnfModule :=
  if fn.mask.take mask.length == mask then
    .ok ⟨emit mask.reverse 0 (wrapper fn 0 mask.length).term, 0⟩
  else .error .badMask

def eraseAtLevels (env : KEnv) (mask : Mask) (entry : KName) (us : List KLevel) :
    Except EraseError AnfModule :=
  if checkRules env then
    match resolveAt env (rewritten env) (env.decls.length + 2) entry us with
    | .ok fn => compileSource mask fn
    | .error why => .error why
  else .error .unverifiedCsimp

def eraseCicToAnf (env : KEnv) (mask : List Bool) (entry : KName) :
    Except EraseError AnfModule := eraseAtLevels env mask entry []

theorem erase_spec {env : KEnv} {mask : Mask} {entry : KName} {us : List KLevel}
    {m : AnfModule} (h : eraseAtLevels env mask entry us = .ok m) :
    VerifiedCsimpEnv env ∧ ∃ fn rest,
      decode env (.const entry us) = .ok fn ∧ fn.mask = mask ++ rest ∧
      m = ⟨emit mask.reverse 0 (wrapper fn 0 mask.length).term, 0⟩ := by
  unfold eraseAtLevels at h
  split at h
  next hc =>
    rw [rewritten_sound hc] at h
    refine ⟨checkRules_sound hc, ?_⟩
    split at h
    next fn hf =>
      unfold compileSource at h
      split at h
      next hm =>
        cases h
        refine ⟨fn, fn.mask.drop mask.length, hf, ?_, rfl⟩
        exact (List.take_append_drop mask.length fn.mask).symm.trans
          (congrArg (· ++ fn.mask.drop mask.length) (eq_of_beq hm))
      next => contradiction
    next => contradiction
  next => contradiction

theorem ports_count (mask : Mask) : (ports mask).length = mask.count false := by
  induction mask with
  | nil => rfl
  | cons z mask ih => cases z <;> simp [ports, ih]

theorem emit_arity (t : Term) (mask : Mask) (i : Nat) :
    ∃ d, (emit mask i t).head? = some d ∧ d.params.length = mask.count false := by
  cases t <;> refine ⟨_, rfl, ?_⟩ <;> simp [worker, ports_count]

/-- In particular no erased input occupies a parameter slot, independently
of whether the caller or the callee terminates. -/
theorem erased_entry_arity {env : KEnv} {mask : Mask} {entry : KName} {us : List KLevel}
    {m : AnfModule} (h : eraseAtLevels env mask entry us = .ok m) :
    ∃ d, m.funcs[m.entryFunc]? = some d ∧ d.params.length = mask.count false := by
  obtain ⟨_, fn, _, _, _, rfl⟩ := erase_spec h
  obtain ⟨d, hd, len⟩ := emit_arity (wrapper fn 0 mask.length).term mask.reverse 0
  refine ⟨d, ?_, by simpa using len⟩
  rw [← List.head?_drop]
  exact hd

/-! ## Concrete arguments and the entry calling convention -/

theorem reduce_mono {t : Term} {n : Nat} (h : reduce k ρ t = some v) (le : k ≤ n) :
    reduce n ρ t = some v := by
  induction k generalizing ρ t v n with
  | zero => contradiction
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : k ≤ n := by omega
      cases t with
      | var | word | nat | string | natPrim | natLow | natBeq | lam | erased | prim | pack | stuck => exact h
      | natLoop i =>
        obtain ⟨u,f,z,hu,hf,hz,branch⟩ := loop_inv h
        rw [reduce,hu,hf,hz]
        rcases branch with ⟨rfl,rfl⟩ | ⟨nz,acc,happ,hr⟩
        · rfl
        · simp [nz,ih happ hn,ih hr hn]
      | natCases =>
        rw [reduce] at h ⊢
        split at h <;> try contradiction
        split at h
        · rename_i huz; simp [huz, h]
        · rename_i hunz; simp [hunz, ih h hn]
      | delta b =>
        rw [reduce] at h ⊢
        exact ih h hn
      | app z f a =>
        obtain ⟨b, σ, x, hf, hx, hb⟩ := app_inv h
        rw [reduce]
        cases z with
        | true =>
          cases hx
          simp [ih hf hn, ih hb hn]
        | false =>
          have ha : reduce k ρ a = some x := hx
          simp [ih hf hn, ih ha hn, ih hb hn]
      | proj i obj =>
        obtain ⟨tag, np, fs, ho, hv⟩ := proj_inv h
        rw [reduce]
        simp [ih ho hn, hv]
      | split i tag ar yes no =>
        obtain ⟨c, np, fs, hv, hb⟩ := split_inv h
        rw [reduce]
        simpa [hv] using ih hb hn
      | mkQ a =>
        rw [reduce] at h ⊢
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ih hw hn]; rfl
      | rep q =>
        rw [reduce]
        simp [ih (rep_inv h) hn]

theorem reduce_unique {t : Term} {w : CicVal} {n : Nat}
    (h : reduce k ρ t = some v) (h' : reduce n ρ t = some w) : v = w := by
  exact Option.some.inj ((reduce_mono h (Nat.le_max_left k n)).symm.trans
    (reduce_mono h' (Nat.le_max_right k n)))

/-- Ground data carry neither a target address nor a target execution proof. -/
inductive Datum where
  | word (n : UInt64)
  | nat (n : Nat)
  | data (tag : UInt16) (params : Nat) (fields : List Datum)
  | quot (rep : Datum)
  deriving Repr

def Datum.source : Datum → CicVal
  | .word x => .scalar x
  | .nat x => .nat x
  | .quot a => .quotMk a.source
  | .data c np fs => .indCtor c np (fs.map Datum.source)

def Datum.target : Datum → PureVal
  | .word x => .scalar x
  | .nat x => .nat x
  | .quot a => a.target
  | .data c _ fs => if fs.isEmpty then .scalar c.toUInt64 else .ctor c (fs.map Datum.target)

mutual
theorem Datum.related (d : Datum) : Related ds d.source d.target := by
  cases d with
  | word x => rw [source, target]; exact .scalar x
  | nat x => rw [source, target]; exact .nat x
  | quot a => rw [source, target]; exact .quot (Datum.related a)
  | data c np fs =>
    rw [source, target]
    have h := Datum.fields_related fs
    cases fs with
    | nil => exact .enum c np
    | cons a as' => exact .box h
termination_by structural d

theorem Datum.fields_related (fs : List Datum) :
    Fields ds (fs.map Datum.source) (fs.map Datum.target) := by
  cases fs with
  | nil => exact .nil
  | cons a as' => exact .cons (Datum.related a) (Datum.fields_related as')
termination_by structural fs
end

/-- A vector of actual kernel expressions in application order. A live actual
can be any closed computation producing the given datum, with its own fuel.
Zero arguments need neither a target value nor evaluation of their proof. -/
inductive Inputs (env : KEnv) : List KExpr → Mask → List CicVal → List PureVal → Prop where
  | nil : Inputs env [] [] [] []
  | skip {es ms ρ ps} (a : KExpr) : Inputs env es ms ρ ps →
      Inputs env (es ++ [a]) (ms ++ [true]) (.erasedTypeOrProp :: ρ) ps
  | live {es ms ρ ps} (a : KExpr) (d : Datum) (fuel : Nat) : Inputs env es ms ρ ps →
      evalCic fuel env [] a = some d.source →
      Inputs env (es ++ [a]) (ms ++ [false]) (d.source :: ρ) (ps ++ [d.target])

variable {env : KEnv} {es : List KExpr} {ms : Mask}

theorem Inputs.frame (h : Inputs env es ms ρ vs) : Frame ds ms.reverse ρ vs := by
  induction h with
  | nil => exact .nil
  | skip _ _ ih => simpa using Frame.skip ih
  | live _ d _ _ _ ih => simpa using Frame.push ih (Datum.related d)

theorem decode_app {f a : KExpr} {r : Source} (h : decode env (.app f a) = .ok r) :
    ∃ fn arg, decode env f = .ok fn ∧
      (fn.mask.headD false = false → decode env a = .ok arg) ∧ r = fn.call arg := by
  change (do
    let fn ← decode env f
    if fn.mask.headD false then return fn.call ⟨.erased, []⟩
    let arg ← decode env a
    pure (fn.call arg) : Except EraseError Source) = .ok r at h
  cases hf : decode env f with
  | error => rw [hf] at h; contradiction
  | ok fn =>
    rw [hf] at h
    simp only [Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i erased
      cases h
      exact ⟨fn, _, rfl, fun live => by rw [live] at erased; contradiction, rfl⟩
    · cases ha : decode env a <;> rw [ha] at h <;> try contradiction
      cases h
      exact ⟨fn, _, rfl, fun _ => rfl, rfl⟩

theorem mkApps_snoc (e a : KExpr) (es : List KExpr) :
    e.mkApps (es ++ [a]) = .app (e.mkApps es) a := by
  simp [KExpr.mkApps]

theorem Inputs.wrap {e : KExpr} {fn g : Source} {rest : Mask}
    (inputs : Inputs env es ms ρ vs)
    (hd : decode env e = .ok fn) (hm : fn.mask = ms ++ rest)
    (hg : decode env (e.mkApps es) = .ok g) (pre : List CicVal) :
    g.mask = rest ∧ (wrapper fn pre.length ms.length).mask = rest ∧
    ∀ fuel v, reduce fuel [] g.term = some v →
      reduce (fuel+1) (pre ++ ρ) (wrapper fn pre.length ms.length).term = some v := by
  induction inputs generalizing g pre rest with
  | nil =>
    change decode env e = .ok g at hg
    rw [hd] at hg
    cases hg
    exact ⟨hm, hm, fun _ _ h => h⟩
  | @skip es ms ρ ps a prev ih =>
    rw [mkApps_snoc] at hg
    obtain ⟨f, x, hf, _, rfl⟩ := decode_app hg
    obtain ⟨h1, h2, sim⟩ := ih (rest := true :: rest) (by simpa using hm) hf
      (pre ++ [.erasedTypeOrProp])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
      at h2 sim
    simp only [List.length_append, List.length_singleton, wrapper, Source.call, h1, h2,
      List.drop_succ_cons, List.drop_zero, List.headD_cons, eq_self, true_and]
    intro fuel v ev
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨b, σ, y, he, hx, hb⟩ := app_inv ev
      cases hx
      rw [reduce]
      simp [sim _ _ he, reduce_mono hb (Nat.le_succ _)]
  | @live es ms ρ ps a d k prev ha ih =>
    rw [mkApps_snoc] at hg
    obtain ⟨f, x, hf, hx, rfl⟩ := decode_app hg
    obtain ⟨h1, h2, sim⟩ := ih (rest := false :: rest) (by simpa using hm) hf
      (pre ++ [d.source])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
      at h2 sim
    simp only [List.length_append, List.length_singleton, wrapper, Source.call, h1, h2,
      List.drop_succ_cons, List.drop_zero, List.headD_cons, eq_self, true_and]
    intro fuel v ev
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨b, σ, y, he, hy, hb⟩ := app_inv ev
      unfold evalCic at ha
      rw [hx (by simp [h1])] at ha
      have eq : y = d.source := reduce_unique (t := x.term) (k := fuel) (n := k) (ρ := []) hy ha
      subst y
      rw [reduce]
      have hv : reduce (fuel+1) (pre ++ d.source :: ρ) (.var pre.length) = some d.source := by
        rw [reduce]; simp
      simp [sim _ _ he, hv, reduce_mono hb (Nat.le_succ _)]

/-! ## Inhabited kernel environments and mutations -/

namespace Examples

def nat : KExpr := .const (.mkSimple "Nat") []
def num (n : Nat) : KExpr := .lit (.natVal n)
def one : KLevel := .succ .zero
def u : KName := .mkSimple "u"
def U : KLevel := .param u
def typeU : KExpr := .sort (.succ U)
def lam (ty b : KExpr) : KExpr := .lam .anonymous ty b
def piE (ty b : KExpr) : KExpr := .forallE .anonymous ty b
def constE (n : KName) : KExpr := .const n []

-- Both inputs of the motive must disappear. Reject a changed recursor
-- equation even when the transport itself would be constant.
#guard
  let eqName := KName.mkStr2 "Eq" "rec"
  let rule : KRecRule := ⟨.mkStr2 "Eq" "refl",0,lam typeU (lam nat (lam typeU (lam nat (.bvar 0))))⟩
  let rv : KRecVal := ⟨eqName,[u,.mkSimple "v"],typeU,[.mkSimple "Eq"],2,1,1,1,[rule],true⟩
  let run := fun (r : KRecVal) (v : KExpr) =>
    let motive := lam nat (lam (.sort .zero) v)
    let call := KExpr.mkApps (.const eqName [one,one]) [nat,num 0,motive,num 17,num 1,.bvar 0]
    simplifyBody ⟨[.auxRec r],[]⟩ call == num 17
  run rv nat && !run rv (.bvar 0) && !run rv (.bvar 1) && !run {rv with rules := []} nat

-- Decoding a dormant False eliminator succeeds. Trying to execute it
-- without an inhabitant cannot yield a value of the requested type.
#guard
  let n := KName.mkSimple "False"
  let f := KName.mkStr2 "False" "rec"
  let rv : KRecVal := ⟨f,[u],piE (piE (constE n) (.sort U)) (piE (constE n) nat),[n],0,0,1,0,[],false⟩
  let env : KEnv := ⟨[.indBlock [⟨n,[],.sort .zero,[n],[],0,0,false,0⟩] [] [rv]],[]⟩
  let e := KExpr.mkApps (.const f [one]) [lam (constE n) nat,.bvar 0]
  (decode env e).toOption.isSome && (evalCic 32 env [] e).isNone

def pairName : KName := .mkSimple "Pair"
def pair : KExpr := constE pairName
def pairMk : KName := .mkStr2 "Pair" "mk"
def pairBlock : KDecl :=
  .indBlock [⟨pairName, [], .sort one, [pairName], [pairMk], 0, 0, false, 0⟩]
    [⟨pairMk, [], piE nat (piE nat pair), pairName, 0, 0, 2⟩] []

def optionName : KName := .mkSimple "Option"
def noneName : KName := .mkStr2 "Option" "none"
def someName : KName := .mkStr2 "Option" "some"
def opt (l : KLevel) (a : KExpr) : KExpr := .app (.const optionName [l]) a
def optionBlock : KDecl :=
  .indBlock [⟨optionName, [u], piE typeU typeU, [optionName],
    [noneName, someName], 1, 0, false, 0⟩]
    [⟨noneName, [u], piE typeU (opt U (.bvar 0)), optionName, 0, 1, 0⟩,
     ⟨someName, [u], piE typeU (piE (.bvar 0) (opt U (.bvar 1))), optionName, 1, 1, 1⟩] []

def truth : KExpr := constE (.mkSimple "True")
def trivialProof : KExpr := constE (.mkStr2 "True" "intro")
def trueBlock : KDecl :=
  let n := KName.mkSimple "True"
  let c := KName.mkStr2 "True" "intro"
  .indBlock [⟨n, [], .sort .zero, [n], [c], 0, 0, false, 0⟩]
    [⟨c, [], truth, n, 0, 0, 0⟩] []

def original : KName := .mkSimple "applyPoly"
def optimized : KName := .mkSimple "applyPolyFast"
def proofName : KName := .mkSimple "applyPoly_eq"
def rule : KCsimpRule := ⟨original, optimized, proofName⟩

/-- (α : Type u) → (α → Nat) → α → Nat. The two binders use different names. -/
def polyTy : KExpr := piE typeU (piE (piE (.bvar 0) nat) (piE (.bvar 1) nat))
def polyBody (x : KName) : KExpr :=
  lam typeU (lam (piE (.bvar 0) nat) (.lam x (.bvar 1) (.app (.bvar 1) (.bvar 0))))
def lhs : KExpr := .const original [U]
def rhs : KExpr := .const optimized [U]
def eqLevel : KLevel := .succ (.succ U)
def theoremTy : KExpr := bareEq eqLevel polyTy lhs rhs

def polyDecls : List KDecl :=
  [.defn original [u] polyTy (polyBody (.mkSimple "x")),
   .defn optimized [u] polyTy (polyBody (.mkSimple "y")),
   .thm proofName [u] theoremTy (reflTerm eqLevel polyTy lhs)]

def addPair : KExpr :=
  lam pair (KExpr.mkApps (constE (.mkStr2 "Nat" "add"))
    [.proj pairName 0 (.bvar 0), .proj pairName 1 (.bvar 0)])

def choosePair (x : KExpr) : KExpr :=
  let boxed := KExpr.mkApps (constE pairMk) [x, num 10]
  let major := KExpr.mkApps (.const someName [.zero]) [pair, boxed]
  let onSome := KExpr.mkApps (.const original [.zero]) [pair, addPair]
  KExpr.mkApps (.const (.mkStr2 "Option" "casesOn") [one, .zero])
    [pair, lam (opt .zero pair) nat, major, num 0, onSome]

/-- Quotient by equality. The respectfulness proof is λ x y h, h. -/
def liftId (x : KExpr) : KExpr :=
  let r := KExpr.app (.const (.mkSimple "Eq") [one]) nat
  let q := KExpr.mkApps (.const (.mkStr2 "Quot" "mk") [one]) [nat, r, x]
  let h := lam nat (lam nat (lam (KExpr.mkApps r [.bvar 1, .bvar 0]) (.bvar 0)))
  KExpr.mkApps (.const (.mkStr2 "Quot" "lift") [one, one])
    [nat, r, nat, lam nat (.bvar 0), h, q]

def mainName : KName := .mkSimple "exampleMain"
def mainDecl : KDecl :=
  .defn mainName [] (piE (.sort .zero) (piE (.bvar 0) (piE nat nat)))
    (lam (.sort .zero) (lam (.bvar 0) (lam nat
      (.letE .anonymous (.bvar 2) (.bvar 1) (liftId (choosePair (.bvar 1)))))))

def multi : KEnv :=
  ⟨[trueBlock, pairBlock, optionBlock] ++ polyDecls ++ [mainDecl], [rule]⟩

def actuals : List KExpr := [truth, trivialProof, num 42]
def erasedMask : Mask := [true, true, false]
def application : KExpr := (constE mainName).mkApps actuals

def pairEntry : KName := .mkSimple "partialPair"
def partialPair : KEnv :=
  let applyTen := lam (piE nat pair) (.app (.bvar 0) (num 10))
  let pap := KExpr.app (constE pairMk) (num 42)
  ⟨[pairBlock, .defn pairEntry [] pair (.app applyTen pap)], []⟩

def wordEntry : KName := .mkSimple "wordSub"
def word (x : Nat) := KExpr.app (constE (.mkStr2 "UInt64" "ofNat")) (num x)
def wrapping : KEnv :=
  ⟨[.defn wordEntry [] (constE (.mkSimple "UInt64"))
    (KExpr.mkApps (constE (.mkStr2 "UInt64" "sub")) [word 0, word 1])], []⟩

def runCompiled (fuel : Nat) (env : KEnv) (mask : Mask) (entry : KName)
    (args : List PureVal) : Option PureVal := do
  let m ← (eraseCicToAnf env mask entry).toOption
  evalPureModule fuel m args

private def scalar? : Option PureVal → Option UInt64
  | some (.scalar w) => some w
  | _ => none

private theorem scalar_result {v : Option PureVal} {w : UInt64}
    (h : scalar? v = some w) : v = some (.scalar w) := by
  unfold scalar? at h
  split at h <;> cases h
  rfl

private def carry? : Option PureVal → Bool
  | some (.ctor tag [.scalar 0, .scalar 1]) => tag == bigNatObjTag
  | _ => false

private theorem carry_result {v : Option PureVal} (h : carry? v = true) :
    v = some (.ctor bigNatObjTag [.scalar 0,.scalar 1]) := by
  unfold carry? at h
  split at h <;> try contradiction
  rw [eq_of_beq h]

theorem multi_wf : CicEnvWf multi :=
  ⟨by decide, checkRules_sound rfl⟩

theorem multi_inputs : Inputs multi actuals erasedMask
    [.nat 42, .erasedTypeOrProp, .erasedTypeOrProp] [.scalar 42] := by
  simpa [Datum.source, Datum.target, actuals, erasedMask,show PureVal.nat 42 = .scalar 42 from rfl] using
    Inputs.live (env := multi) (num 42) (.nat 42) 2
      (.skip trivialProof (.skip truth .nil)) (by rw [Datum.source]; rfl)

theorem multi_redirect : redirect multi original = optimized := rfl

theorem multi_source : evalCic 48 multi [] application = some (.nat 52) := rfl

theorem partial_ctor_source :
    evalCic 20 partialPair [] (constE pairEntry) =
      some (.indCtor 0 0 [.nat 42, .nat 10]) := rfl

theorem wrapping_source :
    evalCic 16 wrapping [] (constE wordEntry) = some (.scalar 0xFFFFFFFFFFFFFFFF) := rfl

set_option maxRecDepth 8000 in
theorem partial_ctor_target :
    runCompiled 64 partialPair [] pairEntry [] = some (.ctor 0 [.scalar 42, .scalar 10]) := rfl

set_option maxRecDepth 8000 in
theorem wrapping_target :
    runCompiled 64 wrapping [] wordEntry [] = some (.scalar 0xFFFFFFFFFFFFFFFF) := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem multi_target : runCompiled 192 multi erasedMask mainName [.scalar 42] =
    some (.scalar 52) := by apply scalar_result; decide +kernel

/-! ### Dense projection, a captured closure and a recursive exported recursor -/

def stamp : KName := .mkSimple "Stamp"
def stamped : KName := .mkStr2 "Stamp" "mk"
def stampEntry : KName := .mkSimple "readStamp"
def aliasName : KName := .mkSimple "Precondition"
def stampTy : KExpr := piE (.sort .zero) (piE (.bvar 0) (piE nat nat))

/-- The function stored after the proof captures the enclosing let-bound x.
Its own first two parameters are erased at the indirect call. -/
def stampEnv : KEnv :=
  let decl := KDecl.indBlock
    [⟨stamp, [], .sort one, [stamp], [stamped], 0, 0, false, 0⟩]
    [⟨stamped, [], piE (constE aliasName) (piE stampTy (constE stamp)), stamp, 0, 0, 2⟩] []
  let fn := lam (.sort .zero) (lam (.bvar 0) (lam nat
    (KExpr.mkApps (constE (.mkStr2 "Nat" "add")) [.bvar 0, .bvar 3])))
  let obj := KExpr.mkApps (constE stamped) [trivialProof, fn]
  let get := KExpr.mkApps (.proj stamp 1 obj) [truth, trivialProof, num 1]
  ⟨[trueBlock, .defn aliasName [] (.sort .zero) truth, decl,
    .defn stampEntry [] nat (.letE .anonymous nat (num 41) get)], []⟩

theorem stamp_projection :
    evalCic 32 stampEnv [] (constE stampEntry) = some (.nat 42) ∧
    runCompiled 96 stampEnv [] stampEntry [] = some (.scalar 42) := ⟨rfl, by apply scalar_result; decide +kernel⟩

def chain : KName := .mkSimple "Chain"
def stop : KName := .mkStr2 "Chain" "stop"
def more : KName := .mkStr2 "Chain" "more"
def foldName : KName := .mkStr2 "Chain" "rec"
def countName : KName := .mkSimple "countFromFive"

/-- Exported equations for a unary inductive. The successor rule makes a
recursive call on its field before passing the result to the step minor. -/
def chainRec : KRecVal :=
  let ty := constE chain
  let mot := piE ty (.sort U)
  let base := KExpr.app (.bvar 0) (constE stop)
  let step := piE ty (piE (.app (.bvar 2) (.bvar 0))
    (.app (.bvar 3) (.app (constE more) (.bvar 1))))
  let recTy := piE mot (piE base (piE step (piE ty (.app (.bvar 3) (.bvar 0)))))
  let call := KExpr.mkApps (.const foldName [U]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let onStop := lam mot (lam base (lam step (.bvar 1)))
  let onMore := lam mot (lam base (lam step (lam ty (.app (.app (.bvar 1) (.bvar 0)) call))))
  ⟨foldName, [u], recTy, [chain], 0, 0, 1, 2,
    [⟨stop, 0, onStop⟩, ⟨more, 1, onMore⟩], false⟩

def chainEnv : KEnv :=
  let ty := constE chain
  let block := KDecl.indBlock [⟨chain, [], .sort one, [chain], [stop, more], 0, 0, true, 0⟩]
    [⟨stop, [], ty, chain, 0, 0, 0⟩, ⟨more, [], piE ty ty, chain, 1, 0, 1⟩] [chainRec]
  let inc := lam ty (lam nat (KExpr.mkApps (constE (.mkStr2 "Nat" "add")) [num 1, .bvar 0]))
  let fold := KExpr.mkApps (.const foldName [one]) [lam ty nat, num 5, inc]
  ⟨[block, .defn countName [] (piE ty nat) fold], []⟩

def two : KExpr := .app (constE more) (.app (constE more) (constE stop))
def twoData : Datum := .data 1 0 [.data 1 0 [.data 0 0 []]]

theorem chain_input : Inputs chainEnv [two] [false] [twoData.source] [twoData.target] :=
  .live two twoData 12 .nil (by simp [twoData, Datum.source]; rfl)

set_option maxRecDepth 16384 in
theorem chain_source :
    evalCic 80 chainEnv [] (.app (constE countName) two) = some (.nat 7) := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem chain_target :
    runCompiled 240 chainEnv [false] countName [.ctor 1 [.ctor 1 [.scalar 0]]] =
      some (.scalar 7) := by apply scalar_result; decide +kernel

/-- Inspect the unsaturated value before any subsequent indirect call. -/
theorem partial_ctor_is_pap :
    let e := KExpr.app (constE pairMk) (num 42)
    let ctx : KEnv := ⟨[pairBlock, .defn pairEntry [] (piE nat pair) e], []⟩
    (match evalCic 12 ctx [] (constE pairEntry), runCompiled 48 ctx [] pairEntry [] with
    | some (.closure false _ [.nat 42]), some (.pap _ 2 [.scalar 42]) => true
    | _, _ => false) = true := rfl

/-- The same input words have different subtraction semantics at different
types. A carry produces an additional limb. -/
theorem nat_bounds :
    evalCic 12 {} [] (KExpr.mkApps (constE (.mkStr2 "Nat" "sub")) [num 0, num 1]) =
      some (.nat 0) ∧
    evalCic 12 {} [] (.app (constE (.mkStr2 "Nat" "succ")) (num 0xFFFFFFFFFFFFFFFF)) =
      some (.nat (2^64)) := ⟨rfl, rfl⟩

def carryEnv : KEnv :=
  ⟨[.defn mainName [] nat (KExpr.mkApps (constE (.mkStr2 "Nat" "add"))
    [num (2^63), num (2^63)])], []⟩

set_option maxRecDepth 8192 in
theorem tooth_cic_nat_carry :
    evalCic 16 carryEnv [] (constE mainName) = some (.nat (2^64)) ∧
    runCompiled 96 carryEnv [] mainName [] =
      some (.ctor bigNatObjTag [.scalar 0,.scalar 1]) ∧
    evalCic 16 carryEnv [] (constE mainName) ≠ some (.nat 0) := by
  refine ⟨rfl,by apply carry_result; decide +kernel,?_⟩
  rw [show evalCic 16 carryEnv [] (constE mainName) = some (.nat (2^64)) from rfl]
  simp

/-- The returned function accepts the second operand after the first
application has completed. The multiplication wraps before the addition. -/
def overEntry : KName := .mkSimple "over"
def overEnv : KEnv :=
  let ty := constE (.mkSimple "UInt64")
  let add := constE (.mkStr2 "UInt64" "add")
  let mul := constE (.mkStr2 "UInt64" "mul")
  let factory := lam ty (.app add (.app (.app mul (.bvar 0)) (word 2)))
  ⟨[.defn overEntry [] ty (KExpr.mkApps factory [word 0xFFFFFFFFFFFFFFFF, word 7])], []⟩

theorem over_application :
    evalCic 24 overEnv [] (constE overEntry) = some (.scalar 5) ∧
    runCompiled 96 overEnv [] overEntry [] = some (.scalar 5) := ⟨rfl, by apply scalar_result; decide +kernel⟩

def badRule : KCsimpRule := ⟨.mkSimple "f", .mkSimple "g", .mkSimple "bad"⟩
def f : KExpr := constE badRule.srcConst
def g : KExpr := constE badRule.targetConst
def funEq : KExpr := bareEq one (piE nat nat) f g

def withEquality (prop proof : KExpr) : KEnv :=
  ⟨[.defn badRule.srcConst [] (piE nat nat)
      (lam nat (KExpr.mkApps (constE (.mkStr2 "Nat" "add")) [.bvar 0, num 1])),
    .defn badRule.targetConst [] (piE nat nat) (lam nat (num 1)),
    .thm badRule.proofThm [] prop proof], [badRule]⟩

def pointwise : KEnv :=
  withEquality (bareEq one nat (.app f (num 0)) (.app g (num 0)))
    (reflTerm one nat (.app f (num 0)))

def guarded : KEnv :=
  let bot := constE (.mkSimple "False")
  withEquality (piE bot funEq) (lam bot (KExpr.mkApps
    (.const (.mkStr2 "False" "elim") [.zero]) [funEq, .bvar 0]))

/-- #tooth. The true equation at zero says nothing about the value at 99. -/
theorem tooth_pointwise :
    evalCic 16 pointwise [] (.app f (num 99)) = some (.nat 100) ∧
    evalCic 16 pointwise [] (.app g (num 99)) = some (.nat 1) ∧
    bareWitness pointwise badRule = false ∧
    eraseCicToAnf pointwise [false] badRule.srcConst = .error .unverifiedCsimp :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- #tooth. Do not descend through a hypothesis to find an equality. -/
theorem tooth_guarded :
    bareWitness guarded badRule = false ∧
    eraseCicToAnf guarded [false] badRule.srcConst = .error .unverifiedCsimp := ⟨rfl, rfl⟩

/-- Even a fabricated reflexivity proof of the right shape fails if the
two definitions do not agree. -/
theorem tooth_forged :
    let env := withEquality funEq (reflTerm one (piE nat nat) f)
    bareWitness env badRule = true ∧ checkBareCsimpDefEq env badRule = false := ⟨rfl, rfl⟩

def forbidden : KName := .mkSimple "forbidden"

/-- #tooth. Choice is detected behind an ordinary definition. -/
theorem tooth_choice :
    eraseCicToAnf ⟨[.defn forbidden [] nat (constE (.mkStr2 "Classical" "choice"))], []⟩
      [] forbidden = .error .choice := rfl

/-- #tooth. An axiom cannot masquerade as a primitive by borrowing its name. -/
theorem tooth_axiom :
    let n := KName.mkStr2 "UInt64" "sub"
    eraseCicToAnf ⟨[.axiomDecl n [] nat], []⟩ [] n = .error (.axiomDecl n) := rfl

theorem tooth_opaque :
    eraseCicToAnf ⟨[.opaqueDecl forbidden [] nat (some (num 1))], []⟩ [] forbidden =
      .error (.opaqueDecl forbidden) := rfl

theorem tooth_extern :
    eraseCicToAnf ⟨[.defn forbidden [] nat (num 1) (some "unchecked")], []⟩ [] forbidden =
      .error (.unverifiedExtern forbidden "unchecked") := rfl

theorem tooth_wrong_mask :
    eraseCicToAnf multi [true, true, true] mainName = .error .badMask := rfl

end Examples

/-! ## Simulation at the exported entry point -/

/-- A compile success entails semantic validity of every substitution.
The result relation records the actual emitted function table, even when
the result contains higher-order functions. The bound allows one extra
source step for the wrapper's transition to the closed entry environment. -/
theorem cic_erasure_simulation_at_levels {entry : KName} {us : List KLevel}
    {m : AnfModule} {fuel n : Nat}
    (args : Inputs env es ms ρ vs)
    (compiled : eraseAtLevels env ms entry us = .ok m)
    (ev : evalCic fuel env [] (KExpr.mkApps (.const entry us) es) = some v)
    (enough : 8 * (fuel + 1) ≤ n) :
    VerifiedCsimpEnv env ∧ ∃ p, evalPureModule n m vs = some p ∧ Related m.funcs v p := by
  obtain ⟨valid, fn, rest, hd, hm, rfl⟩ := erase_spec compiled
  refine ⟨valid, ?_⟩
  unfold evalCic at ev
  cases hg : decode env (KExpr.mkApps (.const entry us) es) with
  | error why => rw [hg] at ev; contradiction
  | ok g =>
    rw [hg] at ev
    have h := (args.wrap hd hm hg []).2.2 fuel v ev
    let ds := emit ms.reverse 0 (wrapper fn 0 ms.length).term
    have loc : Located ds 0 ds := ⟨[], by simp⟩
    obtain ⟨p, hp, run⟩ := simulate h (args.frame (ds := ds)) loc enough
    exact ⟨p, run, hp⟩

/-- Forward simulation for concrete calls. This includes all well-formed
environments. No external validity hypothesis for csimp is required. -/
theorem cic_erasure_simulation_sound {entry : KName} {m : AnfModule} {fuel : Nat}
    (args : Inputs env es ms ρ vs)
    (compiled : eraseCicToAnf env ms entry = .ok m)
    (ev : evalCic fuel env [] (KExpr.mkApps (.const entry []) es) = some v) :
    ∃ anfFuel p, evalPureModule anfFuel m vs = some p ∧ ErasureRel v p := by
  obtain ⟨_, p, run, rel⟩ := cic_erasure_simulation_at_levels args compiled ev (Nat.le_refl _)
  exact ⟨_, p, run, m.funcs, rel⟩

namespace Examples

/-- All premises of the universal statement realized simultaneously. -/
theorem multi_simulation :
    CicEnvWf multi ∧ ∃ m, eraseCicToAnf multi erasedMask mainName = .ok m ∧
      ∃ n p, evalPureModule n m [.scalar 42] = some p ∧ ErasureRel (.nat 52) p := by
  refine ⟨multi_wf, ?_⟩
  cases h : eraseCicToAnf multi erasedMask mainName with
  | error why =>
    have he := multi_target
    unfold runCompiled at he
    rw [h] at he
    contradiction
  | ok m =>
    exact ⟨m, rfl, cic_erasure_simulation_sound multi_inputs h multi_source⟩

end Examples
end Sinter.Frontend.CicErasureSim
