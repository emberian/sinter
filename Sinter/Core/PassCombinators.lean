-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.GaloisFixpoint
import Sinter.Perceus.CallArityExitify
import Sinter.Perceus.SpecConstr

set_option autoImplicit false
namespace Sinter.Core
open Perceus Perceus.CallArity GaloisFixpoint

inductive Fact where
  | bound
  | knownScalar (u : UInt64)
  | knownCtor (tag : UInt16) (fields : Array AnfAtom)
  | knownPap (fn arity : Nat) (args : Array AnfAtom)
  | nonZero
  | smallNatBound (bits : UInt8)
  deriving Repr, Inhabited, DecidableEq

def Fact.deps : Fact → Vars
  | .knownCtor _ as | .knownPap _ _ as => fv as.toList
  | _ => []

def Fact.TrueOf (ρ : PureEnv) (v : PureVal) : Fact → Prop
  | .bound => True
  | .knownScalar u => v = .scalar u
  | .knownCtor t as => ∃ vs, evalPureAtoms ρ as.toList = some vs ∧ v = .ctor t vs
  | .knownPap f ar as => ∃ vs, evalPureAtoms ρ as.toList = some vs ∧ v = .pap f ar vs
  | .nonZero => ∃ u, v = .scalar u ∧ u ≠ 0
  | .smallNatBound b => ∃ u, v = .scalar u ∧ u.toNat < 2^b.toNat

def Fact.shape : Fact → Forward.Shape
  | .knownCtor t _ => .tag t
  | .smallNatBound b => .range b
  | .knownScalar _ | .nonZero => .range 64
  | _ => .top

theorem Fact.move {ρ σ : PureEnv} {v : PureVal} {f : Fact} (h : f.TrueOf ρ v)
    (a : Agree f.deps ρ σ) : f.TrueOf σ v := by
  cases f <;> try exact h
  all_goals simp only [TrueOf]; rw [← Agree.atoms a]; exact h

/-- A recorded operand must also have a slot. This lets the common fresh
    binder path avoid walking the array to kill stale constructor facts. -/
structure FactCtx where
  slots : Array (Option Fact) := #[]
  layout : FieldLayout := {}

namespace FactCtx
variable {Γ : FactCtx} {ρ : PureEnv} {x : Nat} {v : PureVal} {f : Fact}

def lookup (Γ : FactCtx) (x : Nat) := Γ.slots[x]?.getD none
def Holds (Γ : FactCtx) (ρ : PureEnv) : Prop :=
  ∀ x f, Γ.lookup x = some f →
    (∃ v, ρ.lookup? x = some v ∧ f.TrueOf ρ v) ∧ ∀ y ∈ f.deps, (Γ.lookup y).isSome

theorem empty (ρ : PureEnv) (layout : FieldLayout := {}) : Holds {layout} ρ := by simp [Holds,lookup]

def store (Γ : FactCtx) (x : Nat) (f : Fact) : FactCtx :=
  ⟨(Demand.grow Γ.slots x none).set x (some f) (Demand.size_grow ..),Γ.layout⟩

theorem read_store (Γ : FactCtx) (x y : Nat) (f : Fact) :
    (Γ.store x f).lookup y = if x = y then some f else Γ.lookup y := by
  simp only [lookup,store,Array.getElem?_set]
  split <;> simp [Demand.get_grow]

def record (Γ : FactCtx) (x : Nat) (f : Fact) :=
  Γ.store x (if f.deps.all (fun y => (Γ.lookup y).isSome) then f else .bound)

theorem Holds.recorded (h : Holds Γ ρ) (e : ρ.lookup? x = some v) (hf : f.TrueOf ρ v) :
    Holds (Γ.record x f) ρ := by
  intro y g hg
  unfold record at hg ⊢
  rw [read_store] at hg
  have keep (z) (hz : (Γ.lookup z).isSome) (b : Fact) : ((Γ.store x b).lookup z).isSome := by
    rw [read_store]; split <;> first | rfl | exact hz
  split at hg
  next he =>
    subst y
    split at hg
    next hd =>
      cases hg
      exact ⟨⟨v,e,hf⟩,fun z hz => keep _ (List.all_eq_true.mp hd z hz) _⟩
    next =>
      cases hg
      exact ⟨⟨v,e,trivial⟩,by simp [Fact.deps]⟩
  next =>
    obtain ⟨a,b⟩ := h _ _ hg
    exact ⟨a,fun z hz => keep _ (b z hz) _⟩

/-- Re-entering the same header shadows its old formals. Forget exactly
the facts whose witnesses read a changed operand, preserving the unrelated
loop state and the boundness of every slot. -/
def invalidate (x : Nat) (f : Fact) : Fact :=
  if x ∈ f.deps then .bound else f

def rebind (Γ : FactCtx) (x : Nat) : FactCtx :=
  ⟨(Γ.store x .bound).slots.map (Option.map (invalidate x)),Γ.layout⟩

theorem lookup_rebind (Γ : FactCtx) (x y : Nat) : (Γ.rebind x).lookup y =
    if x = y then some .bound else (Γ.lookup y).map (invalidate x) := by
  have e : (Γ.rebind x).lookup y = ((Γ.store x .bound).lookup y).map (invalidate x) := by
    simp only [lookup,rebind,Array.getElem?_map]
    cases (Γ.store x .bound).slots[y]? <;> rfl
  rw [e,read_store]; split <;> rfl

def fresh (Γ : FactCtx) (x : Nat) := if (Γ.lookup x).isSome then Γ.rebind x else Γ

theorem Holds.fresh (h : Holds Γ ρ) (x : Nat) (v : PureVal) :
    Holds (Γ.fresh x) (ρ.bind x v) := by
  unfold FactCtx.fresh
  split
  · intro y g hy
    rw [lookup_rebind] at hy
    split at hy
    next he =>
      cases hy
      subst y
      exact ⟨⟨v,by simp [CallArity.lookup],trivial⟩,by simp [Fact.deps]⟩
    next ne =>
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hy
      obtain ⟨⟨w,hw,hg⟩,hd⟩ := h _ _ ha
      have hit : (ρ.bind x v).lookup? y = some w := by rw [CallArity.lookup,ite_eq_right ne,hw]
      unfold invalidate
      split
      · exact ⟨⟨w,hit,trivial⟩,by simp [Fact.deps]⟩
      next hn =>
        refine ⟨⟨w,hit,Fact.move hg ?_⟩,?_⟩
        · intro i hi; rw [CallArity.lookup,ite_eq_right (by rintro rfl; contradiction)]
        · intro i hi
          rw [lookup_rebind,ite_eq_right (by rintro rfl; contradiction),Option.isSome_map]
          exact hd _ hi
  next hx =>
    intro y g hy
    obtain ⟨⟨w,hw,hg⟩,hd⟩ := h _ _ hy
    have ne : x ≠ y := by rintro rfl; simp [hy] at hx
    refine ⟨⟨w,by rw [CallArity.lookup,ite_eq_right ne,hw],Fact.move hg ?_⟩,hd⟩
    intro z hz
    rw [CallArity.lookup,ite_eq_right (show x ≠ z from fun e => hx (e.symm ▸ hd z hz))]

def bind (Γ : FactCtx) (x : Nat) (f : Fact) :=
  (Γ.fresh x).record x (if x ∈ f.deps then .bound else f)

theorem Holds.bind (h : Holds Γ ρ) (x : Nat) (hf : f.TrueOf ρ v) :
    Holds (Γ.bind x f) (ρ.bind x v) := by
  apply (h.fresh x v).recorded (v := v) (by simp [CallArity.lookup])
  split
  · trivial
  next hx =>
    apply Fact.move hf
    intro y hy
    rw [CallArity.lookup,ite_eq_right (show x ≠ y by rintro rfl; contradiction)]

def params (Γ : FactCtx) (ps : Vars) := ps.foldl (fun a x => a.bind x .bound) Γ

theorem Holds.params {ps : Vars} {vs : List PureVal} (h : Holds Γ ρ)
    (len : ps.length = vs.length) : Holds (Γ.params ps) (ρ.bindMany ps vs) := by
  induction ps generalizing Γ ρ vs with
  | nil => cases vs <;> first | exact h | contradiction
  | cons x ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact ih (h.bind (v := v) (f := .bound) x trivial) (Nat.succ.inj len)

def test (Γ : FactCtx) (a : AnfAtom) (yes : Bool) :=
  match a with
  | .var x => Γ.record x (if yes then .nonZero else .knownScalar 0)
  | _ => Γ

theorem Holds.test {a : AnfAtom} {u : UInt64} (h : Holds Γ ρ)
    (e : evalPureAtom ρ a = some (.scalar u)) : Holds (Γ.test a (u != 0)) ρ := by
  cases a with
  | scalar => exact h
  | var x =>
    apply h.recorded e
    by_cases hu : u = 0
    · subst u; exact rfl
    · simp [hu,Fact.TrueOf]

def arm (Γ : FactCtx) (x : Nat) (tag : UInt16) (sc : Bool) (ps : Vars) :=
  let Δ := Γ.params ps
  if sc then Δ.record x (.knownScalar tag.toUInt64)
  else if x ∉ ps ∧ ps.Nodup then Δ.record x (.knownCtor tag (ps.map .var).toArray)
  else Δ

theorem Holds.arm {ps : Vars} {t : UInt16} {vs : List PureVal} (h : Holds Γ ρ)
    (e : ρ.lookup? x = some (.ctor t vs)) (len : ps.length = vs.length) :
    Holds (Γ.arm x t false ps) (ρ.bindMany ps vs) := by
  have h' := h.params len
  simp only [FactCtx.arm,Bool.false_eq_true,ite_false]
  split
  next hp =>
    apply h'.recorded ((outside ρ ps vs x hp.1).trans e)
    exact ⟨vs,by simp [readParams ρ hp.2 len],rfl⟩
  · exact h'

def bits : AnfPrimOp → UInt8
  | .eq | .lt | .le => 1
  | .mask8 => 8
  | .mask16 => 16
  | .mask32 => 32
  | _ => 64

theorem bits_ok (op : AnfPrimOp) (a b : UInt64) :
    (evalAnfPrim op a b).toNat < 2^(bits op).toNat := by
  cases op <;> try exact (evalAnfPrim _ a b).toNat_lt
  all_goals simp only [bits,evalAnfPrim]
  all_goals first
    | split <;> decide
    | rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

def abstractAtom (Γ : FactCtx) : AnfAtom → Forward.Shape
  | .scalar _ => .range 64
  | .var x => ((Γ.lookup x).getD .bound).shape

theorem Holds.abstractAtom (h : Holds Γ ρ) (a : AnfAtom) :
    Forward.Holds (Γ.abstractAtom a) (evalPureAtom ρ a) := by
  cases a with
  | scalar v => exact v.toNat_lt
  | var x =>
    simp only [FactCtx.abstractAtom,evalPureAtom]
    cases he : Γ.lookup x with
    | none => cases ρ.lookup? x <;> trivial
    | some f =>
      obtain ⟨w,hw,hg⟩ := (h _ _ he).1
      rw [hw]
      cases f <;> try trivial
      case knownCtor => obtain ⟨_,_,rfl⟩ := hg; rfl
      case knownScalar u => cases hg; exact u.toNat_lt
      case nonZero => obtain ⟨u,rfl,_⟩ := hg; exact u.toNat_lt
      case smallNatBound => obtain ⟨u,rfl,hb⟩ := hg; exact hb

def resultBits (Γ : FactCtx) (op : AnfPrimOp) (a b : AnfAtom) : UInt8 :=
  if op = .bitOr ∨ op = .bitXor then
    Forward.width (Forward.common (Forward.encode (Γ.abstractAtom a))
      (Forward.encode (Γ.abstractAtom b)))
  else bits op

theorem Holds.resultBits (h : Holds Γ ρ) {a b : AnfAtom} {u v : UInt64} (op : AnfPrimOp)
    (ha : evalPureAtom ρ a = some (.scalar u)) (hb : evalPureAtom ρ b = some (.scalar v)) :
    (evalAnfPrim op u v).toNat < 2^(Γ.resultBits op a b).toNat := by
  unfold FactCtx.resultBits
  split
  next hop =>
    have l := h.abstractAtom a
    have r := h.abstractAtom b
    rw [ha] at l
    rw [hb] at r
    obtain ⟨hl,hr⟩ := Forward.union_ok l r
    rcases hop with rfl|rfl
    · rw [evalAnfPrim,UInt64.toNat_or]; exact Nat.or_lt_two_pow hl hr
    · rw [evalAnfPrim,UInt64.toNat_xor]; exact Nat.xor_lt_two_pow hl hr
  · exact bits_ok _ _ _

def infer (Γ : FactCtx) : AnfRhs → Fact
  | .atom (.scalar u) => .knownScalar u
  | .atom (.var x) => (Γ.lookup x).getD .bound
  | .ctorBox t as => .knownCtor t as.toArray
  | .mkPap f ar as => .knownPap f ar as.toArray
  | .prim op a b => .smallNatBound (Γ.resultBits op a b)
  | _ => .bound

theorem Holds.infer {r : AnfRhs} {i : Nat} {ds : Table} (h : Holds Γ ρ)
    (e : R ds ρ r i = some v) : (Γ.infer r).TrueOf ρ v := by
  cases i with
  | zero => contradiction
  | succ i =>
    cases r <;> try trivial
    all_goals simp only [R,evalPureRhs] at e
    case atom a =>
      cases a with
      | scalar u => cases e; rfl
      | var x =>
        simp only [FactCtx.infer]
        cases hg : Γ.lookup x with
        | none => trivial
        | some g =>
          obtain ⟨w,hw,hg⟩ := (h _ _ hg).1
          rw [evalPureAtom,hw] at e; cases e; exact hg
    case prim op a b =>
      split at e <;> try contradiction
      next u w ha hb => cases e; exact ⟨_,rfl,h.resultBits op ha hb⟩
    all_goals
      obtain ⟨vs,he,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨vs,by simpa using he,rfl⟩

def shape (Γ : FactCtx) (a : AnfAtom) :=
  Forward.flow (Forward.encode (Γ.abstractAtom a))

def scalar (Γ : FactCtx) (a : AnfAtom) : Bool :=
  let w := Γ.shape a
  2 ≤ w && w < 258

theorem Holds.scalar {a : AnfAtom} (h : Holds Γ ρ) (ha : Γ.scalar a = true) :
    ∃ u, evalPureAtom ρ a = some (.scalar u) := by
  have hγ := h.abstractAtom a
  unfold FactCtx.scalar shape at ha
  rw [Forward.flow_ok] at ha
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  cases hs : Γ.abstractAtom a <;> rw [hs] at hγ ha <;> try contradiction
  case tag t =>
    have ht := t.toNat_lt
    simp [Forward.encode,UInt64.lt_iff_toNat_lt,UInt64.toNat_add] at ha
    omega
  case range b =>
    cases ev : evalPureAtom ρ a <;> rw [ev] at hγ
    case none => contradiction
    case some v =>
      cases v <;> try contradiction
      exact ⟨_,rfl⟩

end FactCtx

namespace Pass
variable {Γ : FactCtx} {ds : Table} {ρ σ : PureEnv} {js ks : Stack} {n : Nat}
variable {x j : Nat} {ps : Vars} {r : AnfRhs} {e u b : AnfExp}

theorem refl (ds : Table) (ρ : PureEnv) (js : Stack) (e : AnfExp) :
    Same (E ds ρ js e) (E ds ρ js e) := fun n => (self ds n).1 _ _ _

theorem chain {a b c : Run} (h : Refines n a b) (k : Same b c) : Refines n a c := by
  intro i hi v hv
  obtain ⟨m,hm⟩ := h i hi v hv
  exact (k (m+1)).1 m (by omega) v (hm m (Nat.le_refl _))

def Frames (ds : Table) (js ks : Stack) :=
  ∀ j, Option.Rel (fun a b : PureJp => a.params = b.params ∧
    ∀ vs : List PureVal, a.params.length = vs.length → ∀ ls,
      Same (E ds (a.declEnv.bindMany a.params vs) ls a.jpBody)
           (E ds (b.declEnv.bindMany b.params vs) ls b.jpBody)) (findJ js j) (findJ ks j)

theorem Frames.push {u' : AnfExp} (h : Frames ds js ks)
    (ok : ∀ vs : List PureVal, ps.length = vs.length → ∀ ls,
      Same (E ds (ρ.bindMany ps vs) ls u) (E ds (σ.bindMany ps vs) ls u')) :
    Frames ds (⟨j,ps,ρ,u⟩ :: js) (⟨j,ps,σ,u'⟩ :: ks) := by
  intro i
  simp only [findJ,List.find?]
  split
  · exact .some ⟨rfl,ok⟩
  · exact h i

/-- Dynamic jumps can re-enter an edited join, even through an older frame.
    Compare the unchanged code in both stacks first, then use the local
    equivalence at the destination stack. -/
theorem stack (ds : Table) (n : Nat) : ∀ {js ks}, Frames ds js ks → ∀ ρ e,
    Rel n (E ds ρ js e) (E ds ρ ks e) := by
  induction n with
  | zero => exact fun _ _ _ => Rel.zero ..
  | succ n ih =>
    intro js ks h ρ e
    cases e with
    | jmp j as =>
      rw [eJmp,eJmp]
      apply Rel.step
      apply Rel.option
      intro vs
      unfold J
      generalize ha : findJ js j = a
      generalize hb : findJ ks j = b
      have hh := h j
      rw [ha,hb] at hh
      cases hh with
      | none => exact Rel.const _ _
      | @some p q hp =>
        simp only [← hp.1]
        split
        next he =>
          have sim := hp.2 vs (eq_of_beq he)
          rw [← hp.1] at sim
          exact ⟨chain (ih h _ p.jpBody).1 (sim ks),
            chain (ih h _ q.jpBody).2 (fun k => (sim js k).symm)⟩
        · exact Rel.const _ _
    | jp =>
      rw [eJp,eJp]
      exact (ih (h.push fun _ _ _ => refl _ _ _ _) _ _).step
    | letVal x r e =>
      rw [eLet,eLet]
      exact (((self ds n).2.2.1 ρ r).seq fun _ => ih h _ _).step
    | ifScalar => exact Rel.test rfl (ih h _ _) (ih h _ _)
    | cases =>
      rw [eCases,eCases]
      apply Rel.step
      apply Rel.option
      intro v
      unfold branches
      split
      · exact ih h _ _
      · exact Rel.option _ (ih h ρ)
    | reset r x k ps e =>
      rw [peelE,peelE]
      apply Rel.step
      simp only [evalPureExp.eq_def (_+1)]
      cases ρ.lookup? x with
      | none => exact Rel.const n none
      | some v =>
        cases v <;> try exact Rel.const n none
        by_cases ht : (List.length ‹List PureVal› == k && ps.length == k) = true
        · simp only [ht,ite_true]; exact ih h _ _
        · simp only [ht,ite_false]; exact Rel.const n none
    | dup _ e | drop _ e | dropReuse _ e => rw [peelE,peelE]; exact (ih h ρ e).step
    | ret => rw [eRet,eRet]; exact (Rel.const _ _).step
    | tailCall f as => rw [eTail,eTail]; exact (Rel.option _ ((self ds n).2.1 f)).step

theorem jpCongr {u' e' : AnfExp}
    (body : ∀ vs : List PureVal, ps.length = vs.length → ∀ ls,
      Same (E ds (ρ.bindMany ps vs) ls u) (E ds (σ.bindMany ps vs) ls u'))
    (entry : ∀ ls, Same (E ds ρ ls e) (E ds σ ls e')) :
    Same (E ds ρ js (.jp j ps u e)) (E ds σ js (.jp j ps u' e')) := by
  have fr : Frames ds js js := by
    intro i
    cases findJ js i with
    | none => exact .none
    | some => exact .some ⟨rfl,fun _ _ _ => refl _ _ _ _⟩
  rw [eJp,eJp]
  intro n
  exact ((entry _).trans (fun k => stack ds k (fr.push body) _ _) n).both

theorem letCongr {rep : SlotRep} {e' : AnfExp} (he : R ds ρ r = R ds σ r)
    (p : ∀ i v, R ds ρ r i = some v →
      Same (E ds (ρ.bind x v) js e) (E ds (σ.bind x v) ks e')) :
    Same (E ds ρ js (.letVal x r e rep)) (E ds σ ks (.letVal x r e' rep)) := by
  rw [eLet,eLet,← he]
  have go {a b : PureVal → Run}
      (h : ∀ i v, R ds ρ r i = some v → Same (a v) (b v)) (m) :
      Refines m (seqR (R ds ρ r) a) (seqR (R ds ρ r) b) := by
    intro i hi v hv
    obtain ⟨w,hw,ha⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨k,hk⟩ := ((self ds m).2.2.1 ρ r).1 i hi w hw
    obtain ⟨l,hl⟩ := (h i w hw m).1 i hi v ha
    exact ⟨max k l,fun j hj => Option.bind_eq_some_iff.mpr ⟨w,hk j (by omega),hl j (by omega)⟩⟩
  exact fun n => Rel.both ⟨go p n,go (fun i v h k => (p i v h k).symm) n⟩

end Pass

namespace Pass
open GaloisFixpoint.Demand

/-- Unknown support disables erasure across an arbitrary bottom-up edit.
    A top-down edit is analyzed on its replacement, in the same walk. -/
abbrev Support := Option (Words × Vars)
def Fits (ρ σ : PureEnv) : Support → Prop
  | none => ρ = σ
  | some a => ∀ x, Live a.1 x → ρ.lookup? x = σ.lookup? x

def plus (seq : Bool) (l r : Support) : Support :=
  match l, r with
  | some a, some b => some (union seq a.1 b.1,a.2 ++ b.2)
  | _, _ => none

def read (a : Support) (xs : Vars) : Support := a.map (fun w => (add w.1 xs,w.2))
def hide (a : Support) (xs : Vars) : Support := a.map (fun w => (xs.foldl erase w.1,w.2))
def loopUses (j : Nat) (a : Support) : Support :=
  a.map fun w => if w.2.contains j then (backEdge w.1,w.2.filter (· != j)) else w

variable {Γ : FactCtx} {ds : Table} {ρ σ : PureEnv} {js : Stack} {n : Nat}
variable {x j : Nat} {ps : Vars} {r : AnfRhs} {e u b : AnfExp} {l w : Support}

theorem fitsSelf (ρ : PureEnv) (a : Support) : Fits ρ ρ a := by
  cases a with
  | none => rfl
  | some => exact fun _ _ => rfl

theorem Fits.pair {s : Bool} (h : Fits ρ σ (plus s l w)) : Fits ρ σ l ∧ Fits ρ σ w := by
  cases l <;> cases w
  all_goals try (change ρ = σ at h; subst σ; exact ⟨fitsSelf ..,fitsSelf ..⟩)
  exact ⟨fun x hx => h x ((live_union ..).mpr (.inl hx)),
         fun x hx => h x ((live_union ..).mpr (.inr hx))⟩

theorem Fits.reads {xs : Vars} (h : Fits ρ σ (read w xs)) : Agree xs ρ σ ∧ Fits ρ σ w := by
  cases w with
  | none => change ρ = σ at h; subst σ; exact ⟨fun _ _ => rfl,rfl⟩
  | some => exact ⟨fun x hx => h x ((live_add ..).mpr (.inr hx)),
      fun x hx => h x ((live_add ..).mpr (.inl hx))⟩

theorem Fits.loop (h : Fits ρ σ (loopUses j w)) : Fits ρ σ w := by
  cases w with
  | none => exact h
  | some a =>
    simp only [loopUses,Option.map_some] at h
    split at h
    · exact fun x hx => h x ((live_backEdge ..).mpr hx)
    · exact h

theorem Fits.more {vs : List PureVal} (h : Fits ρ σ (hide w ps)) (len : ps.length = vs.length) :
    Fits (ρ.bindMany ps vs) (σ.bindMany ps vs) w := by
  cases w with
  | none => change ρ = σ at h; subst σ; rfl
  | some a =>
    intro x hx
    by_cases hp : x ∈ ps
    · obtain ⟨_,h₁,h₂⟩ := inside ρ σ len x hp
      exact h₁.trans h₂.symm
    rw [outside _ _ _ _ hp,outside _ _ _ _ hp]
    exact h x (by change Live (ps.foldl erase a.1) x; unfold Live; rw [get_hide _ _ _ hp]; exact hx)

structure Tree (Γ : FactCtx) (e : AnfExp) where
  out : AnfExp
  uses : Support
  ok : ∀ {ds ρ σ js}, Γ.Holds ρ → Fits ρ σ uses → Same (E ds ρ js e) (E ds σ js out)

abbrev Edit (Γ : FactCtx) (e : AnfExp) :=
  {o : AnfExp // ∀ {ds ρ js}, Γ.Holds ρ → Same (E ds ρ js e) (E ds ρ js o)}
abbrev Rule := ∀ Γ e, Option (Edit Γ e)
/-- A selected branch or inlined arm can immediately expose a second
    redex at the same root. Stop at the first miss, with a bound even
    for rules which return their input or undo each other. -/
def repeatRule (rule : Rule) : Nat → Rule
  | 0, _, _ => none
  | k+1, Γ, e =>
    match rule Γ e with
    | none => none
    | some a =>
      match repeatRule rule k Γ a.val with
      | none => some a
      | some b => some ⟨b.val,fun h => (a.property h).trans (b.property h)⟩

abbrev Total (Γ : FactCtx) (r : AnfRhs) :=
  ∀ {ds ρ}, Γ.Holds ρ → ∃ v, ∀ i, evalPureRhs (i+1) ds ρ r = some v

structure Plan where
  pre : Rule := fun _ _ => none
  post : Option Rule := none
  discard : ∀ Γ r, Option (PLift (Total Γ r)) := fun _ _ => none
  demand : Bool := false

def stationary (Γ : FactCtx) (e : AnfExp) : Edit Γ e := ⟨e,fun _ => refl _ _ _ _⟩

def after (t : Tree Γ e) (post : Rule) : Tree Γ e :=
  match post Γ t.out with
  | none => t
  | some a => ⟨a.val,none,by
    intro ds ρ σ js h eq
    change ρ = σ at eq
    subst σ
    exact (t.ok h (fitsSelf ..)).trans (a.property h)⟩

def letNode {rep : SlotRep} (x : Nat) (r : AnfRhs) (drop : Option (PLift (Total Γ r)))
    (t : Tree (Γ.bind x (Γ.infer r)) e) : Tree Γ (.letVal x r e rep) :=
  let keep : Tree Γ (.letVal x r e rep) :=
    ⟨.letVal x r t.out rep,read (hide t.uses [x]) (reads r),by
      intro ds ρ σ js h a
      apply letCongr (a.reads.1.rhs ds)
      intro i v hv
      exact t.ok (h.bind _ (h.infer hv)) (a.reads.2.more (ps := [x]) (vs := [v]) rfl)⟩
  match hw : t.uses with
  | none => keep
  | some a =>
    if hx : get a.1 x = .absent then
      match drop with
      | none => keep
      | some proof => ⟨t.out,some a,by
        intro ds ρ σ js h eq n
        obtain ⟨v,hv⟩ := proof.down (ds := ds) h
        rw [constantLet hv]
        apply Rel.left
        apply t.ok (h.bind _ (h.infer (i := 1) (ds := ds) (hv 0)))
        rw [hw]
        intro y hy
        have ne : x ≠ y := by rintro rfl; exact hy hx
        rw [CallArity.lookup,ite_eq_right ne,eq y hy]⟩
    else keep

def jpNode (j : Nat) (ps : Vars) (t : Tree (Γ.params ps) u) (a : Tree Γ e) :
    Tree Γ (.jp j ps u e) :=
  ⟨.jp j ps t.out a.out,plus true (loopUses j (hide t.uses ps)) a.uses,by
    intro ds ρ σ js h eq
    exact jpCongr (fun _ len _ => t.ok (h.params len) (eq.pair.1.loop.more len))
      (fun _ => a.ok h eq.pair.2)⟩

def ifNode (c : AnfAtom) (t : Tree (Γ.test c true) u) (f : Tree (Γ.test c false) e) :
    Tree Γ (.ifScalar c u e) :=
  ⟨.ifScalar c t.out f.out,read (plus false t.uses f.uses) (av c),by
    intro ds ρ σ js h eq n
    rw [eIf,eIf,← eq.reads.1.atom]
    apply Rel.both
    split
    next v he =>
      have htest := h.test he
      cases hc : v != 0 <;> rw [hc] at htest
      · exact f.ok htest eq.reads.2.pair.2 n
      · exact t.ok htest eq.reads.2.pair.1 n
    · exact Rel.const _ _⟩

structure Arms (Γ : FactCtx) (x : Nat) (as : List AnfAlt) (d : Option AnfExp) where
  out : List AnfAlt
  other : Option AnfExp
  uses : Support
  ok : ∀ {ds ρ σ js v}, Γ.Holds ρ → Fits ρ σ uses → ρ.lookup? x = some v →
    Same (branches ds ρ js v as d) (branches ds σ js v out other)

def consArm {as : List AnfAlt} {d : Option AnfExp} (tag : UInt16) (sc : Bool) (ps : Vars)
    (t : Tree (Γ.arm x tag sc ps) u) (a : Arms Γ x as d) :
    Arms Γ x (.mk tag sc ps u :: as) d :=
  ⟨.mk tag sc ps t.out :: a.out,a.other,plus false (hide t.uses ps) a.uses,by
    intro ds ρ σ js v h eq hv
    have rest := a.ok (ds := ds) (js := js) h eq.pair.2 hv
    unfold branches at rest ⊢
    cases sc <;> cases v <;> simp only [findMatchingPureAlt] <;> try exact rest
    · rename_i tg vs
      by_cases he : (tg == tag && ps.length == vs.length) = true
      · simp only [he,ite_true]
        obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp he
        cases eq_of_beq ht
        exact t.ok (h.arm hv (eq_of_beq hl)) (eq.pair.1.more (eq_of_beq hl))
      · simp only [he,ite_false]; exact rest
    · rename_i n
      by_cases he : (n == tag.toUInt64 && ps.isEmpty) = true
      · simp only [he,ite_true]
        obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp he
        cases List.isEmpty_iff.mp hl
        rw [eq_of_beq ht] at hv
        exact t.ok (h.recorded (f := .knownScalar tag.toUInt64) hv rfl) (eq.pair.1.more (vs := []) rfl)
      · simp only [he,ite_false]; exact rest⟩

def caseNode {as : List AnfAlt} {d : Option AnfExp} (x : Nat) (a : Arms Γ x as d) :
    Tree Γ (.cases x as d) :=
  ⟨.cases x a.out a.other,read a.uses [x],by
    intro ds ρ σ js h eq n
    rw [eCases,eCases,← eq.reads.1 x (by simp)]
    apply Rel.both
    cases hv : ρ.lookup? x with
    | none => exact Rel.const _ _
    | some v => exact a.ok h eq.reads.2 hv n⟩

def mapArms (go : ∀ Γ e, Tree Γ e) (seed : Support) (Γ : FactCtx) (x : Nat) :
    ∀ as d, Arms Γ x as d
  | [], none => ⟨[],none,seed,by intro _ _ _ _ _ _ _ _ n; exact Rel.const _ _⟩
  | [], some e =>
    let t := go Γ e
    ⟨[],some t.out,t.uses,by intro _ _ _ _ _ h a _; exact t.ok h a⟩
  | .mk t sc ps b :: as, d => consArm t sc ps (go (Γ.arm x t sc ps) b) (mapArms go seed Γ x as d)

/-- One descent. Rules never have to reason about jumps, the evaluation
    stack, or the tables of recursive procedures to use this interface. -/
def descend (p : Plan) (go : ∀ Γ e, Tree Γ e) (Γ : FactCtx) (e : AnfExp) : Tree Γ e :=
  let seed := if p.demand then some (#[],[]) else none
  match e with
  | .ret a => ⟨.ret a,read seed (av a),by
      intro ds ρ σ js _ h n
      rw [eRet,eRet,h.reads.1.atom]; exact (Rel.const _ _).both⟩
  | .jmp i as => ⟨.jmp i as,read (if p.demand then some (#[],[i]) else none) (fv as),by
      intro ds ρ σ js _ h n
      rw [eJmp,eJmp,h.reads.1.atoms]; exact (Rel.option _ (stableJ ds n js i)).both⟩
  | .tailCall i as => ⟨.tailCall i as,read seed (fv as),by
      intro ds ρ σ js _ h n
      rw [eTail,eTail,h.reads.1.atoms]; exact (Rel.option _ ((self ds n).2.1 i)).both⟩
  | .letVal y rhs b rep => letNode y rhs (p.discard Γ rhs) (go (Γ.bind y (Γ.infer rhs)) b)
  | .ifScalar c t f => ifNode c (go (Γ.test c true) t) (go (Γ.test c false) f)
  | .jp i ys t f => jpNode i ys (go (Γ.params ys) t) (go Γ f)
  | .cases y as d => caseNode y (mapArms go seed Γ y as d)
  | .dup y b =>
    let a := go Γ b
    ⟨.dup y a.out,read a.uses [y],by
      intro ds ρ σ js h eq n; rw [peelE,peelE]; exact (a.ok h eq.reads.2 n).both⟩
  | .drop y b =>
    let a := go Γ b
    ⟨.drop y a.out,read a.uses [y],by
      intro ds ρ σ js h eq n; rw [peelE,peelE]; exact (a.ok h eq.reads.2 n).both⟩
  | .dropReuse y b =>
    let a := go Γ b
    ⟨.dropReuse y a.out,read a.uses [y],by
      intro ds ρ σ js h eq n; rw [peelE,peelE]; exact (a.ok h eq.reads.2 n).both⟩
  | .reset tok y k ys b =>
    let a := go (Γ.params ys) b
    ⟨.reset tok y k ys a.out,read (hide a.uses ys) [y],by
      intro ds ρ σ js h eq n
      rw [peelE,peelE]
      apply Rel.both
      simp only [evalPureExp.eq_def (_+1),← eq.reads.1 y (by simp)]
      cases ρ.lookup? y with
      | none => exact Rel.const n none
      | some v =>
        cases v <;> try exact Rel.const n none
        rename_i tag vs
        by_cases hl : (vs.length == k && ys.length == k) = true
        · simp only [hl,ite_true]
          have len : ys.length = vs.length := by simp at hl; omega
          exact a.ok (h.params len) (eq.reads.2.more len) n
        · simp only [hl,ite_false]; exact Rel.const n none⟩

def walk (p : Plan) : Nat → ∀ Γ e, Tree Γ e
  | 0, _, e => ⟨e,none,by intro ds ρ σ js _ eq; change ρ = σ at eq; subst σ; exact refl _ _ _ _⟩
  | k+1, Γ, e =>
    let a := (p.pre Γ e).getD (stationary Γ e)
    let t := match p.post with
      | none => descend p (walk p k) Γ a.val
      | some f => after (descend p (walk p k) Γ a.val) f
    ⟨t.out,t.uses,by
      intro ds ρ σ js h eq
      exact (a.property h).trans (t.ok h eq)⟩

end Pass

structure VerifiedAnfPass where
  edit : AnfFunDecl → AnfExp
  ok : Local edit

def VerifiedAnfPass.run (p : VerifiedAnfPass) (m : AnfModule) : AnfModule :=
  {m with funcs := edited m.funcs p.edit false}

theorem VerifiedAnfPass.sound (p : VerifiedAnfPass) (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ j, evalPureModule j (p.run m) args = some v) := by
  have run (n : Nat) := (transfer p.ok m.funcs n false).2.1 m.entryFunc args
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨k,hk⟩ := (run (i+1)).1 i (by omega) v h
    exact ⟨k,hk k (Nat.le_refl _)⟩
  · rintro ⟨j,h⟩
    obtain ⟨k,hk⟩ := (run (j+1)).2 j (by omega) v h
    exact ⟨k,hk k (Nat.le_refl _)⟩

namespace Pass
def seq (p q : VerifiedAnfPass) : VerifiedAnfPass :=
  ⟨fun d => q.edit {d with body := p.edit d},by
    intro d vs hl ds
    exact (p.ok d vs hl ds).trans (q.ok {d with body := p.edit d} vs hl ds)⟩

instance : HShiftRight VerifiedAnfPass VerifiedAnfPass VerifiedAnfPass := ⟨seq⟩

def iter : Nat → VerifiedAnfPass → VerifiedAnfPass
  | 0, _ => ⟨AnfFunDecl.body,by intro d vs _ ds; exact refl _ _ _ _⟩
  | k+1, p => p >>> iter k p

def build (p : Plan) : VerifiedAnfPass :=
  ⟨fun d => (walk p (Inline.depth d.body + 1) (({layout := d.layout} : FactCtx).params (d.params.map Prod.fst)) d.body).out,
    by
      intro d vs hl ds
      exact (walk _ _ _ _).ok ((FactCtx.empty [] d.layout).params (vs := vs)
        (ps := d.params.map Prod.fst) (by simp [hl])) (fitsSelf ..)⟩

def Sound (rule : FactCtx → AnfExp → Option AnfExp) :=
  ∀ Γ e e', rule Γ e = some e' → ∀ ds ρ js, Γ.Holds ρ →
    Same (E ds ρ js e) (E ds ρ js e')

def certify (rule : FactCtx → AnfExp → Option AnfExp) (ok : Sound rule) : Rule :=
  fun Γ e => match h : rule Γ e with
  | none => none
  | some o => some ⟨o,fun hΓ => ok Γ e o h _ _ _ hΓ⟩

def contextualTopDown (rule : FactCtx → AnfExp → Option AnfExp) (ok : Sound rule) :=
  build {pre := certify rule ok}

def contextualBottomUp (rule : FactCtx → AnfExp → Option AnfExp) (ok : Sound rule) :=
  build {post := some (certify rule ok)}

end Pass

namespace ModulePass
open SpecConstr
open TailModMonoid (invoke_some same)

def ClosedCalls (m : AnfModule) := m.entryFunc < m.funcs.length ∧ ClosedTable m.funcs

def appendWorkers (m : AnfModule) (ws : Table) : AnfModule := {m with funcs := m.funcs ++ ws}

theorem originalIndex (m : AnfModule) (ws : Table) {f : Nat} (lt : f < m.funcs.length) :
    (appendWorkers m ws).funcs[f]? = m.funcs[f]? := List.getElem?_append_left lt

/-- The original procedures never dispatch to an arbitrary input PAP.
    Returning a PAP is fine. Both its index and captures are unchanged.
    No property of the new declarations is needed until a call is redirected. -/
theorem originals {ds : Table} (safe : ClosedTable ds) (ws : Table) (fw : Bool) (n : Nat) :
    Originals ds (ds ++ ws) fw n n ∧ Kept ds (ds ++ ws) fw n n := by
  induction n with
  | zero => exact ⟨original_zero _ _ _ _,kept_zero _ _ _ _⟩
  | succ n ih =>
    have keep := kept_succ ih.1 ih.2 (Nat.lt_succ_self _)
    refine ⟨?_,keep⟩
    intro i j lim f lt vs
    have hf := List.getElem?_eq_getElem lt
    rw [invoke_some hf,invoke_some ((List.getElem?_append_left (l₁ := ds) (l₂ := ws) lt).trans hf)]
    split
    · exact (keep _ _ lim).1 _ [] _ (List.all_eq_true.mp safe _ (List.getElem_mem lt)) (by simp)
    · exact same _ _

theorem appendWorkers_sound {m : AnfModule} (h : ClosedCalls m) (ws : Table)
    (vs : List PureVal) (v : PureVal) (i : Nat) :
    evalPureModule i m vs = some v ↔ evalPureModule i (appendWorkers m ws) vs = some v :=
  ⟨(originals h.2 ws true i).1 i i ⟨Nat.le_refl _,Nat.le_refl _⟩ _ h.1 vs v,
   (originals h.2 ws false i).1 i i ⟨Nat.le_refl _,Nat.le_refl _⟩ _ h.1 vs v⟩

end ModulePass
end Sinter.Core

namespace Sinter.Core.Pass
open Perceus Perceus.CallArity
variable {Γ : FactCtx} {ds : Table} {ρ : PureEnv} {js : Stack} {x : Nat}

abbrev RhsEdit (Γ : FactCtx) (r : AnfRhs) :=
  {s : AnfRhs // ∀ {ds ρ}, Γ.Holds ρ → R ds ρ r = R ds ρ s}

def replace {rep : SlotRep} {r : AnfRhs} (a : RhsEdit Γ r) (x : Nat) (b : AnfExp) :
    Edit Γ (.letVal x r b rep) :=
  ⟨.letVal x a.val b rep,by
    intro ds ρ js h n
    rw [eLet,eLet,a.property h]
    exact (((self ds n).2.2.1 _ _).seq (fun _ => (self ds n).1 _ _ _)).both⟩

theorem bound {xs : Vars} (h : Γ.Holds ρ)
    (ha : xs.all (fun x => (Γ.lookup x).isSome) = true) : Bound xs ρ := by
  intro x hx
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ha x hx)
  obtain ⟨w,hw,_⟩ := (h x f hf).1
  exact ⟨w,hw⟩

theorem project {as : List AnfAtom} {vs : List PureVal} {i : Nat} {a : AnfAtom}
    (he : evalPureAtoms ρ as = some vs) (ha : as[i]? = some a) :
    vs[i]? = evalPureAtom ρ a := by
  induction as generalizing i vs with
  | nil => contradiction
  | cons b bs ih =>
    rw [evalPureAtoms] at he
    split at he <;> try contradiction
    next w ws hw hws =>
      cases he
      cases i with
      | zero => cases ha; exact hw.symm
      | succ i => exact ih (vs := ws) (i := i) hws ha

/-- Lower a parallel binding to a spine when none of its earlier writes
    can capture a later operand. A failed operand still fails strictly. -/
def copies (layout : FieldLayout) : Vars → List AnfAtom → AnfExp → AnfExp
  | x::ps, a::as, b => .letVal x (.atom a) (copies layout ps as b) (layout.rep x)
  | _, _, b => b

def sequential : Vars → List AnfAtom → Bool
  | x::ps,_::as => !(fv as).contains x && sequential ps as
  | _,_ => true

theorem sequential_ok (layout : FieldLayout) {ps : Vars} {as : List AnfAtom} {vs : List PureVal} {b : AnfExp}
    (len : ps.length = as.length) (fresh : sequential ps as = true) (he : evalPureAtoms ρ as = some vs) :
    Same (E ds (ρ.bindMany ps vs) js b) (E ds ρ js (copies layout ps as b)) := by
  induction ps generalizing as vs ρ with
  | nil => cases as <;> try contradiction
           cases he; exact refl _ _ _ _
  | cons y ps ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      rw [evalPureAtoms] at he
      split at he <;> try contradiction
      next v vs ha hv =>
        cases he
        simp [sequential] at fresh
        have eq : Agree (fv as) (ρ.bind y v) ρ := by
          intro z hz
          rw [lookup,ite_eq_right (by rintro rfl; exact fresh.1 hz)]
        rw [copies,constantLet (ds := ds) (ρ := ρ) (r := .atom a) (v := v) (fun _ => ha)]
        exact fun n => (ih (Nat.succ.inj len) fresh.2
          (eq.atoms.trans hv) n).right

theorem copies_ok (layout : FieldLayout) {ps : Vars} {as : List AnfAtom} {vs : List PureVal} {b : AnfExp}
    (len : ps.length = as.length) (fresh : ∀ y ∈ ps, y ∉ fv as) (he : evalPureAtoms ρ as = some vs) :
    Same (E ds (ρ.bindMany ps vs) js b) (E ds ρ js (copies layout ps as b)) := by
  apply sequential_ok layout len _ he
  clear he len
  induction ps generalizing as with
  | nil => rfl
  | cons x ps ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      have small (z) (h : z ∈ x::ps) : z ∉ fv as :=
        fun e => fresh z h (List.mem_append_right (av a) e)
      simp [sequential,small x (by simp),ih (as := as) (fun z hz => small z (by simp [hz]))]

theorem selected {t : UInt16} {as : List AnfAlt} {ps : Vars} {b : AnfExp}
    {vs : List PureVal} {d : Option AnfExp}
    (hv : ρ.lookup? x = some (.ctor t vs))
    (ha : UnboxContify.selectArm t vs.length as = some (ps,b)) :
    E ds ρ js (.cases x as d) = later (E ds (ρ.bindMany ps vs) js b) := by
  rw [eCases,hv]
  simp only [Option.elim,branches,UnboxContify.select_ok,ha,Option.map_some]

end Sinter.Core.Pass
