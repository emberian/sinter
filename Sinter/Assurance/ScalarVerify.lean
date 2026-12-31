/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarGenerate

/-! Independently derive the decision tree of the pure source. Compare
this tree with the symbolic RC and SSA certificate. Pure joins capture
their declaration environment whereas RC jumps transfer live owners. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.Lowering.ScalarFlow.Generate
open Ir Perceus Perceus.RcSound

inductive Shape where
  | ret (value : Term)
  | test (a : Term) (yes no : Shape)
  deriving DecidableEq, Repr

def Shape.eval (xs : AbiWords) : Shape → UInt64
  | .ret t => t.eval xs
  | .test a y n => if a.eval xs = 0 then n.eval xs else y.eval xs

def Tree.shape : Tree → Shape
  | .ret t => .ret t
  | .test a y n => .test a y.shape n.shape
  | .small _ b | .fits _ b => b.shape

theorem Tree.shape_eval (t : Tree) (xs : AbiWords) : t.shape.eval xs = t.value xs := by
  induction t <;> simp_all only [Tree.shape,Tree.value,Shape.eval]

namespace Pure

def environment (xs : AbiWords) (e : Env) : PureEnv :=
  e.map (Prod.map id (fun t => PureVal.scalar (t.eval xs)))

theorem read_eval {e a t} (hit : atom e a = some t) (xs : AbiWords) :
    evalPureAtom (environment xs e) a = some (.scalar (t.eval xs)) := by
  cases a with
  | scalar => cases hit; rfl
  | var x =>
    unfold atom lookup at hit
    obtain ⟨⟨k,u⟩,find,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [evalPureAtom,PureEnv.lookup?,environment,List.find?_map]
    simp only [Function.comp_def,Prod.map,id_eq,find]
    rfl

theorem bind_eval (xs : AbiWords) (e : Env) (ps : List Nat) (ts : List Term) :
    environment xs (bind e ps ts) =
      (environment xs e).bindMany ps (ts.map (fun t => .scalar (t.eval xs))) := by
  induction ps generalizing e ts with
  | nil => cases ts <;> rfl
  | cons p ps ih =>
    cases ts with
    | nil => rfl
    | cons t ts => rw [bind,ih]; rfl

def arguments (e : Env) : (as : List AnfAtom) →
    Option {ts : List Term // ∀ xs, evalPureAtoms (environment xs e) as =
      some (ts.map (fun t => PureVal.scalar (t.eval xs)))}
  | [] => some ⟨[],fun _ => rfl⟩
  | a::as => do
    let ⟨t,h⟩ ← obtainSome (atom e a)
    let ⟨ts,hs⟩ ← arguments e as
    return ⟨t::ts,by
      intro xs
      rw [evalPureAtoms,read_eval h,hs]
      rfl⟩

structure Join where
  id : Nat
  params : List Nat
  saved : Env
  body : AnfExp

def Join.eval (xs : AbiWords) (j : Join) : PureJp :=
  ⟨j.id,j.params,environment xs j.saved,j.body⟩

theorem find_eval {js : List Join} {j : Join} {id : Nat}
    (hit : js.find? (fun a => a.id == id) = some j) (xs : AbiWords) :
    (js.map (Join.eval xs)).find? (fun a => a.jpId == id) = some (j.eval xs) := by
  rw [List.find?_map]
  change (js.find? (fun a => a.id == id)).map _ = _
  rw [hit]; rfl

abbrev Derivation (e : Env) (js : List Join) (b : AnfExp) :=
  {tree : Shape // ∀ xs ds, ∃ k, evalPureExp (k+1) ds (environment xs e)
    (js.map (Join.eval xs)) b = some (.scalar (tree.eval xs))}

abbrev Build := (e : Env) → (js : List Join) → (b : AnfExp) → Option (Derivation e js b)

def step (more : Build) : Build
  | e,_,.ret a => do
    let ⟨t,h⟩ ← obtainSome (atom e a)
    return ⟨.ret t,fun xs _ => ⟨0,read_eval h xs⟩⟩
  | e,js,.letVal dst (.atom a) body _ => do
    let ⟨t,h⟩ ← obtainSome (atom e a)
    let ⟨out,next⟩ ← more ((dst,t)::e) js body
    return ⟨out,by
      intro xs ds
      obtain ⟨k,run⟩ := next xs ds
      refine ⟨k+1,?_⟩
      rw [evalPureExp,evalPureRhs,read_eval h]
      exact run⟩
  | e,js,.letVal dst (.prim op a b) body _ => do
    let ⟨x,l⟩ ← obtainSome (atom e a)
    let ⟨y,r⟩ ← obtainSome (atom e b)
    let ⟨out,next⟩ ← more ((dst,.bin op x y)::e) js body
    return ⟨out,by
      intro xs ds
      obtain ⟨k,run⟩ := next xs ds
      refine ⟨k+1,?_⟩
      rw [evalPureExp,evalPureRhs,read_eval l,read_eval r]
      exact run⟩
  | e,js,.ifScalar a y n => do
    let ⟨t,h⟩ ← obtainSome (atom e a)
    let ⟨yes,hy⟩ ← more e js y
    let ⟨no,hn⟩ ← more e js n
    return ⟨.test t yes no,by
      intro xs ds
      by_cases zero : t.eval xs = 0
      · obtain ⟨k,run⟩ := hn xs ds
        refine ⟨k+1,?_⟩
        rw [evalPureExp,read_eval h,Shape.eval]
        simpa [zero] using run
      · obtain ⟨k,run⟩ := hy xs ds
        refine ⟨k+1,?_⟩
        rw [evalPureExp,read_eval h,Shape.eval]
        simpa [zero] using run⟩
  | e,js,.jp id ps target body => do
    let ⟨out,next⟩ ← more e (⟨id,ps,e,target⟩::js) body
    return ⟨out,by
      intro xs ds
      obtain ⟨k,run⟩ := next xs ds
      exact ⟨k+1,run⟩⟩
  | e,js,.jmp id as => do
    let ⟨jp,h⟩ ← obtainSome (js.find? (fun a => a.id == id))
    let ⟨ts,read⟩ ← arguments e as
    if size : jp.params.length = ts.length then
      let ⟨out,next⟩ ← more (bind jp.saved jp.params ts) js jp.body
      return ⟨out,by
        intro xs ds
        obtain ⟨k,run⟩ := next xs ds
        refine ⟨k+1,?_⟩
        rw [evalPureExp,find_eval h,read]
        rw [bind_eval] at run
        simp only [Join.eval,List.length_map,size,beq_self_eq_true,↓reduceIte]
        exact run⟩
    else none
  | _,_,_ => none

def build : Nat → Build
  | 0 => fun _ _ _ => none
  | k+1 => step (build k)

def analyze (fuel : Nat) (p : AnfModule) :
    Option {out : Nat × Shape // ∀ xs : AbiWords, out.1 = xs.length →
      ∃ k, evalPureModule k p (xs.map PureVal.scalar) = some (.scalar (out.2.eval xs))} := do
  let ⟨d,get⟩ ← obtainSome p.funcs[p.entryFunc]?
  let ⟨tree,proof⟩ ← build fuel (bind [] (d.params.map Prod.fst) (inputs d.params.length)) [] d.body
  return ⟨(d.params.length,tree),by
    intro xs len
    change d.params.length = xs.length at len
    obtain ⟨k,run⟩ := proof xs p.funcs
    rw [bind_eval,len] at run
    have eq : (inputs xs.length).map (fun t => PureVal.scalar (t.eval xs)) =
        xs.map PureVal.scalar := by
      simpa [List.map_map,Function.comp_def] using congrArg (List.map PureVal.scalar) (inputs_eval xs)
    rw [eq] at run
    refine ⟨k+1,?_⟩
    simp only [evalPureModule,get,List.length_map,len,beq_self_eq_true,↓reduceIte]
    exact run⟩

end Pure

def scope (p : AnfModule) :=
  decide (p.entryFunc < p.funcs.length) && p.funcs.all fun d =>
    NoShadowDecl d && Syntax.body p (d.params.map Prod.fst) [] d.body && scalarDecl d

theorem scope_ok {p} (ok : scope p = true) : PureWf p := by
  simp only [scope,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ⟨⟨ok.1,fun d h => (ok.2 d h).1⟩,List.all_eq_true.mpr fun d h => (ok.2 d h).2⟩

def verify (fuel : Nat) (p : AnfModule) :
    Option {s : Summary // ∀ xs, s.domain xs → Verified p xs (s.result xs)} := do
  if wf : scope p = true then
    let rc := perceusCompileModule p
    if valid : Runtime.checkSuffix Runtime.runtimeFuncs.size (linked rc) = true then
      let ⟨s,cert⟩ ← generate fuel rc
      let ⟨out,pureProof⟩ ← Pure.analyze fuel p
      if eq : out = (s.arity,s.tree.shape) then
        return ⟨s,by
          intro xs domain
          apply (cert xs domain).verified (scope_ok wf) (by rw [image,linked_wf_suffix]; exact valid)
          rw [eq] at pureProof
          obtain ⟨k,run⟩ := pureProof xs domain.1
          exact ⟨k,by simpa only [Tree.shape_eval,Summary.result] using run⟩⟩
      else none
    else none
  else none

theorem verify_sound {fuel p s} (checked : (verify fuel p).map Subtype.val = some s)
    (xs : AbiWords) (domain : s.domain xs) : Verified p xs (s.result xs) := by
  obtain ⟨⟨t,h⟩,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  exact h xs domain

/-- A conservative all-input range certificate. Saturate at the
machine-word ceiling so nested products cannot create huge bounds. -/
def Term.upper (limit : Nat) : Term → Nat
  | .arg _ => limit
  | .lit x => x.toNat
  | .bin .add a b => min (2^64-1) (a.upper limit + b.upper limit)
  | .bin .mul a b => min (2^64-1) (a.upper limit * b.upper limit)
  | .bin .bitAnd a b => min (a.upper limit) (b.upper limit)
  | .bin .bitOr a b | .bin .bitXor a b =>
    if a.upper limit < 2^63 ∧ b.upper limit < 2^63 then 2^63-1 else 2^64-1
  | .bin .eq .. | .bin .lt .. | .bin .le .. => 1
  | _ => 2^64-1

theorem Term.upper_sound {limit : Nat} {xs : AbiWords} (bounds : ∀ x ∈ xs, x.toNat ≤ limit)
    (a : Term) : (a.eval xs).toNat ≤ a.upper limit := by
  have all (x : UInt64) : x.toNat ≤ 2^64-1 := Nat.le_sub_one_of_lt x.toNat_lt
  induction a with
  | arg i =>
    rw [Term.eval,Term.upper]
    cases h : xs[i]? with
    | none => exact Nat.zero_le _
    | some x => exact bounds x (List.mem_of_getElem? h)
  | lit x => exact Nat.le_refl _
  | bin op a b left right =>
    cases op with
    | add =>
      rw [Term.upper]
      refine Nat.le_min.mpr ⟨all _,?_⟩
      rw [Term.eval,evalAnfPrim,UInt64.toNat_add]
      exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add left right)
    | mul =>
      rw [Term.upper]
      refine Nat.le_min.mpr ⟨all _,?_⟩
      rw [Term.eval,evalAnfPrim,UInt64.toNat_mul]
      exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul left right)
    | bitAnd =>
      rw [Term.upper,Term.eval,evalAnfPrim,UInt64.toNat_and]
      exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left left,Nat.le_trans Nat.and_le_right right⟩
    | bitOr | bitXor =>
      rw [Term.upper]
      split
      next h =>
        have ha := Nat.lt_of_le_of_lt left h.1
        have hb := Nat.lt_of_le_of_lt right h.2
        apply Nat.le_sub_one_of_lt
        rw [Term.eval,evalAnfPrim]
        first | rw [UInt64.toNat_or]; exact Nat.or_lt_two_pow ha hb
              | rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow ha hb
      · exact all _
    | eq | lt | le => rw [Term.eval,evalAnfPrim,Term.upper]; split <;> decide
    | _ => exact all _
  | shift | tagged | bias | xorPair => exact all _

def Tree.within (limit : Nat) : Tree → Bool
  | .ret t => t.upper limit < 2^63
  | .test _ y n => y.within limit && n.within limit
  | .small t b | .fits t b => t.upper limit < 2^63 && b.within limit

theorem Tree.within_sound {limit : Nat} {xs : AbiWords} {tree : Tree}
    (checked : tree.within limit = true) (bounds : ∀ x ∈ xs, x.toNat ≤ limit) :
    tree.valid xs := by
  have low {t : Term} (h : t.upper limit < 2^63) :=
    Nat.lt_of_le_of_lt (t.upper_sound bounds) h
  induction tree with
  | ret t => exact Or.inl (low (of_decide_eq_true checked))
  | test a y n yes no =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp checked
    rw [Tree.valid]; split
    · exact no r
    · exact yes l
  | small t b next =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨low (of_decide_eq_true l),next r⟩
  | fits t b next =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨Or.inl (low (of_decide_eq_true l)),next r⟩

/-- Discharge all generated range tests and return only the promised
input arity and result expression. -/
def uniform (fuel : Nat) (p : AnfModule) (limit : Nat) :
    Option {out : Nat × Shape // ∀ xs : AbiWords, xs.length = out.1 →
      (∀ x ∈ xs, x.toNat ≤ limit) → Verified p xs (out.2.eval xs)} := do
  let ⟨s,proof⟩ ← verify fuel p
  if h : limit < 2^63 ∧ s.tree.within limit = true then
    return ⟨(s.arity,s.tree.shape),by
      intro xs arity bounds
      have domain : s.domain xs := ⟨arity.symm,
        fun x hx => .inl (Nat.lt_of_le_of_lt (bounds x hx) h.1),Tree.within_sound h.2 bounds⟩
      simp only [Tree.shape_eval]
      exact proof xs domain⟩
  else none

theorem uniform_sound {fuel p limit out}
    (ok : (uniform fuel p limit).map Subtype.val = some out)
    (xs : AbiWords) (arity : xs.length = out.1) (bounds : ∀ x ∈ xs, x.toNat ≤ limit) :
    Verified p xs (out.2.eval xs) := by
  obtain ⟨⟨t,h⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact h xs arity bounds

end Sinter.Assurance.Lowering.ScalarFlow.Generate
