-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.StreamObservation
import Sinter.Perceus.ObservationRecipe

/-!
Translation validation for a recursive observation of a binary tree.

The producer builds both subtrees, passing a shifted seed to the right.
The observer combines the stored seed and the two answers in order.
A scalar worker can recurse directly on the producer's inputs. The checker
validates the supplied worker against the current ANF table. The client
keeps its declaration slot and ABI, so other callers can still materialize
the original tree.

The semantic boundary is pure ANF followed by an effectful continuation.
This does not prove the native calling convention, RC insertion or lowering.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationCheck
open Uplift TailModMonoid Sinter.Core.Observation Sinter.Core.Omni

/-- Both child calls see the decremented depth. A worker may omit the second
    call only if it can reuse the first answer in the same operand position. -/
private def recurse (self : Nat) (stride : UInt64) (node : AnfExp) (leaf : UInt64)
    (share := false) : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 2 (.prim .sub (.var 0) (.scalar 1)) (
     .letVal 3 (.prim .add (.var 1) (.scalar stride)) (
     .letVal 4 (.directCall self [.var 2,.var 1]) (
     if share then node else .letVal 5 (.directCall self [.var 2,.var 3]) node))))
    (.ret (.scalar leaf))

def producer (self : Nat) (stride : UInt64) : AnfExp :=
  recurse self stride (.letVal 6 (.ctorBox 1 [.var 1,.var 4,.var 5]) (.ret (.var 6))) 0

structure Fold where
  leaf : UInt64
  first : AnfPrimOp
  second : AnfPrimOp
  deriving Inhabited

private def combine (p : Fold) (right := 5) : AnfExp :=
  .letVal 6 (.prim p.first (.var 1) (.var 4)) (
  .letVal 7 (.prim p.second (.var 6) (.var right)) (.ret (.var 7)))

def observer (self : Nat) (p : Fold) : AnfExp :=
  .cases 0 [.mk 0 true [] (.ret (.scalar p.leaf)),
    .mk 1 false [1,2,3] (
      .letVal 4 (.directCall self [.var 2]) (
      .letVal 5 (.directCall self [.var 3]) (combine p)))] none

def client (src obs : Nat) : AnfExp :=
  .letVal 2 (.directCall src [.var 0,.var 1]) (.tailCall obs [.var 2])

/-- At zero stride the two subtrees have identical inputs. Retain the
    scalar check on the seed before the call. A nonscalar seed at positive
    depth must still fail before the client can observe an answer. -/
def worker (self : Nat) (stride : UInt64) (p : Fold) (allowShare := true) : AnfExp :=
  let share := allowShare && stride == 0
  recurse self stride (combine p (if share then 4 else 5)) p.leaf share

inductive Tree where
  | leaf
  | node (seed : UInt64) (left right : Tree)

def Tree.encode : Tree → PureVal
  | .leaf => .scalar 0
  | .node i l r => .ctor 1 [.scalar i,l.encode,r.encode]

def generateTree (stride : UInt64) : Nat → UInt64 → Tree
  | 0, _ => .leaf
  | n+1, i => .node i (generateTree stride n i) (generateTree stride n (i + stride))

def observe (p : Fold) : Tree → UInt64
  | .leaf => p.leaf
  | .node i l r => evalAnfPrim p.second (evalAnfPrim p.first i (observe p l)) (observe p r)

variable {ds os : Table} {src obs f : Nat} {stride : UInt64} {p : Fold} {allowShare : Bool}

theorem produce_eq (hs : Has ds src [0,1] (producer src stride)) (n : Nat) (u : UInt64)
    (hu : u.toNat = n) (i : UInt64) :
    call ds src [.scalar u,.scalar i] = some (generateTree stride n i).encode := by
  induction n generalizing u i with
  | zero =>
    have : u = 0 := UInt64.toNat_inj.mp hu
    subst u
    simp [hs.eqn,producer,recurse,branch,ret,evalPureAtom,PureEnv.bindMany,
      PureEnv.bind,PureEnv.lookup?,generateTree,Tree.encode]
  | succ n ih =>
    have nz : u ≠ 0 := by intro he; subst u; simp at hu
    rw [hs.eqn]
    simp [producer,recurse,branch,let_prim,let_call,let_box,ret,evalPureAtom,evalPureAtoms,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,nz,ih _ (pred_eq hu),generateTree,Tree.encode]
    <;> rfl

theorem observe_eq (hk : Has ds obs [0] (observer obs p)) (t : Tree) :
    call ds obs [t.encode] = some (.scalar (observe p t)) := by
  induction t with
  | leaf =>
    simp [hk.eqn,observer,case_of,ret,evalPureAtom,findMatchingPureAlt,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,Tree.encode,observe]
  | node i l r hl hr =>
    rw [hk.eqn]
    simp [observer,combine,case_of,ret,let_prim,let_call,evalPureAtom,evalPureAtoms,
      findMatchingPureAlt,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,Tree.encode,hl,hr,observe]

theorem worker_eq (hw : Has os f [0,1] (worker f stride p allowShare)) (n : Nat) (u : UInt64)
    (hu : u.toNat = n) (i : UInt64) :
    call os f [.scalar u,.scalar i] = some (.scalar (observe p (generateTree stride n i))) := by
  induction n generalizing u i with
  | zero =>
    have : u = 0 := UInt64.toNat_inj.mp hu
    subst u
    simp [hw.eqn,worker,recurse,branch,ret,evalPureAtom,PureEnv.bindMany,
      PureEnv.bind,PureEnv.lookup?,generateTree,observe]
  | succ n ih =>
    have nz : u ≠ 0 := by intro he; subst u; simp at hu
    rw [hw.eqn]
    cases allowShare <;> by_cases h : stride = 0 <;>
      simp [worker,recurse,combine,branch,let_prim,let_call,ret,evalPureAtom,evalPureAtoms,
        PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,nz,ih _ (pred_eq hu),generateTree,observe,h,
        show ∀ a b, evalAnfPrim .add a b = a + b from fun _ _ => rfl]
      <;> rfl

/-- Including bad argument counts, nonscalar inputs and failure. A zero-depth
    producer never touches the seed, even when it is not a scalar. -/
theorem fusion (hs : Has ds src [0,1] (producer src stride))
    (hk : Has ds obs [0] (observer obs p)) (hf : Has ds f [0,1] (client src obs))
    (hw : Has os f [0,1] (worker f stride p allowShare)) (xs : List PureVal) :
    call ds f xs = call os f xs := by
  match xs with
  | [x,y] =>
    rw [hf.eqn]
    simp [client,let_call,tail_call,evalPureAtom,evalPureAtoms,PureEnv.bindMany,
      PureEnv.bind,PureEnv.lookup?]
    cases x with
    | scalar u =>
      by_cases h : u = 0
      · subst u
        rw [hs.eqn,hw.eqn]
        simp [producer,worker,recurse,branch,ret,evalPureAtom,PureEnv.bindMany,
          PureEnv.bind,PureEnv.lookup?]
        exact observe_eq hk .leaf
      cases y with
      | scalar i =>
        rw [produce_eq hs u.toNat u rfl i,worker_eq hw u.toNat u rfl i]
        exact observe_eq hk _
      | ctor | pap | array =>
        simp [hs.eqn,hw.eqn,producer,worker,recurse,branch,let_prim,evalPureAtom,
          PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,h]
    | ctor | pap | array =>
      simp [hs.eqn,hw.eqn,producer,worker,recurse,branch,evalPureAtom,PureEnv.bindMany,
        PureEnv.bind,PureEnv.lookup?]
  | [] | [_] | _::_::_::_ => simp [hf.eqn,hw.eqn]

/-- Recover only the literals needed to propose a worker. Full validation below
    rechecks every slot, recursive callee, operand and binder representation. -/
private def parameters? (ds : Table) (src obs : Nat) : Option (UInt64 × Fold) := do
  let s ← ds[src]?
  let o ← ds[obs]?
  let .ifScalar _ (.letVal _ _ (.letVal _ (.prim .add _ (.scalar stride)) _ _) _) _ :=
    s.body | none
  let .cases _ [.mk _ _ _ (.ret (.scalar leaf)),.mk _ _ _
      (.letVal _ _ (.letVal _ _ (.letVal _ (.prim a ..) (.letVal _ (.prim b ..) _ _) _) _) _)]
      _ := o.body | none
  return (stride,⟨leaf,a,b⟩)

/-- An external proposal may supply code, never a trusted summary or an ABI.
    Reject noncanonical signatures to avoid stale slot data on new binders. -/
def check? (ds : Table) (f src obs : Nat) (proposed : AnfExp) : Option (Change ds f) :=
  match hd0 : ds[f]? with
  | none => none
  | some d => do
    let (k,q) ← parameters? ds src obs
    guard (decide (d.signature = {} ∧ (← ds[src]?).signature = {} ∧ (← ds[obs]?).signature = {}))
    if h : has ds f [0,1] (client src obs) ∧
        has ds src [0,1] (producer src k) ∧ has ds obs [0] (observer obs q) ∧
        (fits proposed (worker f k q true) ∨ fits proposed (worker f k q false)) then
      let o := replace d proposed 8
      return ⟨o,by
        obtain ⟨d',hd,ps,body⟩ := has_ok h.1
        rw [hd0] at hd
        cases hd
        have hf : Has ds f [0,1] (client src obs) := ⟨_,hd0,ps,body⟩
        have ho : Has (ds.set f o) f [0,1] proposed := hf.set o ps
        have ok : ∃ b, proposed = worker f k q b := by
          rcases h.2.2.2 with ht | hf
          · exact ⟨true,fits_eq ht⟩
          · exact ⟨false,fits_eq hf⟩
        obtain ⟨b,hb⟩ := ok
        rw [hb] at ho
        exact ⟨d,hd0,rfl,fusion (has_ok h.2.1) (has_ok h.2.2.1) hf ho⟩⟩
    none

/-- Applies to arbitrary callers, including callers outside the recognized
    fragment. Each evaluator is free to use its own fuel bound. -/
theorem sound (ds : Table) (f src obs : Nat) (proposed : AnfExp) (g : Nat)
    (xs : List PureVal) (v : PureVal) :
    results ⟨ds,g⟩ xs v ↔ results ⟨commit ds f (check? ds f src obs proposed),g⟩ xs v := by
  change (∃ j, invoke ds j g xs = some v) ↔ ∃ j, invoke _ j g xs = some v
  rw [← call_ok,← call_ok,commit_sound f (check? ds f src obs proposed) g xs]

/-- The producer's entire tree can be replaced by its ordered answer.
    This contract covers the installed code and the materializing fallback. -/
theorem answers {E : EffectSig} (hs : Has ds src [0,1] (producer src stride))
    (hk : Has ds obs [0] (observer obs p)) (hf : Has ds f [0,1] (client src obs))
    (proposed : AnfExp) (u i : UInt64) :
    Answers (E := E) (.ret (generateTree stride u.toNat i))
      (fun t => some (PureVal.scalar (observe p t)))
      (.ret (call (commit ds f (check? ds f src obs proposed)) f [.scalar u,.scalar i])) := by
  apply StreamObservation.commit_answers
  apply Answers.pure
  rw [hf.eqn]
  simp [client,let_call,tail_call,evalPureAtom,evalPureAtoms,PureEnv.bindMany,
    PureEnv.bind,PureEnv.lookup?,produce_eq hs u.toNat u rfl i,observe_eq hk]

open ObservationRecipe

/-- Generate alternatives for the tail-client subset of the common requests.
    Keep both the shared and ordinary fold available to the cost model when
    they differ. The slot is reused, so recursion targets the existing caller. -/
def proposals (ds : Table) (r : Request) : List Recipe := Id.run do
  let some (s,o) := r.scalarTail? | return []
  let some (k,q) := parameters? ds s o | return []
  let some d := ds[r.caller]? | return []
  let make := fun b => r.propose (replace d (worker r.caller k q b) 8) [0,1]
  return if k == 0 then [make true,make false] else [make false]

def propose? (ds : Table) (r : Request) : Option Recipe := (proposals ds r).head?

/-- Only the body is installed. Reconstruct metadata from the existing client,
    and refuse proposals for changed calling conventions or extra workers. -/
def validate? (ds : Table) (r : Recipe) : Option (Change ds r.request.caller) := do
  let (s,o) ← r.request.scalarTail?
  let d ← ds[r.request.caller]?
  guard (r.request.binder == 2 && r.request.args == [.var 0,.var 1] &&
    r.inputSlots == [0,1] && r.more.isNone &&
    decide (r.worker.signature = d.signature ∧ r.worker.params = d.params))
  check? ds r.request.caller s o r.worker.body

def install (ds : Table) (r : Recipe) : Table :=
  commit ds r.request.caller (validate? ds r)

/-- Use the shared graph once. Only slot-based proposals survive extraction.
    Each install independently checks the actual table at the point of use. -/
def optimize (m : AnfModule) : AnfModule :=
  let proposals := (extract m).toList.filterMap (propose? m.funcs)
  { m with funcs := proposals.foldl install m.funcs }

theorem install_all (rs : List Recipe) (ds : Table) (g : Nat) (xs : List PureVal) :
    call ds g xs = call (rs.foldl install ds) g xs := by
  induction rs generalizing ds with
  | nil => rfl
  | cons r rs ih =>
    exact (commit_sound r.request.caller (validate? ds r) g xs).trans (ih _)

theorem optimize_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    results m xs v ↔ results (optimize m) xs v := by
  unfold results optimize
  change (∃ j, invoke m.funcs j m.entryFunc xs = some v) ↔
    (∃ j, invoke _ j m.entryFunc xs = some v)
  rw [← call_ok,← call_ok,← install_all]

/-- Arbitrary adaptive clients can observe the result. Execution on each side
    must produce the identical final state, trace and bill for that client. -/
theorem exec_iff {E : EffectSig} {S R : Type} (m : AnfModule) (xs : List PureVal)
    (h : Handler E S) (k : PureVal → OmniTree E R) (s : S) (r : R) (u : S) (b : Bill) :
    (∃ fuel v, evalPureModule fuel m xs = some v ∧ Exec h (k v) s r u b) ↔
      ∃ fuel v, evalPureModule fuel (optimize m) xs = some v ∧ Exec h (k v) s r u b := by
  constructor
  · rintro ⟨j,v,hv,hk⟩
    obtain ⟨i,hi⟩ := (optimize_sound m xs v).mp ⟨j,hv⟩
    exact ⟨i,v,hi,hk⟩
  · rintro ⟨j,v,hv,hk⟩
    obtain ⟨i,hi⟩ := (optimize_sound m xs v).mpr ⟨j,hv⟩
    exact ⟨i,v,hi,hk⟩

end Sinter.Perceus.ObservationCheck
