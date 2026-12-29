/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UpliftAppend

/-! First-order streams over tagged scalar elements. Every input helper
is ordinary recursive ANF. No procedure name participates in recognition. -/
set_option autoImplicit false
namespace Sinter.Perceus.Uplift
open TailModMonoid

inductive Stage where
  | map (op : AnfPrimOp) (k : UInt64)
  | filter (op : AnfPrimOp) (k c : UInt64)
  deriving Inhabited

def Stage.apply (s : Stage) (x : UInt64) : Option UInt64 :=
  match s with
  | .map op k => some (evalAnfPrim op x k)
  | .filter op k c => if evalAnfPrim op x k == c then some x else none

/-- The counted source carries its next value and a literal stride.
    Strides zero and one give replication and ascending range. -/
def sourceBody (f : Nat) (stride : UInt64) : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 3 (.prim .sub (.var 0) (.scalar 1)) (
     .letVal 4 (.prim .add (.var 1) (.scalar stride)) (
     .letVal 5 (.directCall f [.var 3,.var 4]) (
     .letVal 6 (.ctorBox 1 [.var 1,.var 5]) (.ret (.var 6))))))
    (.ret (.scalar 0))

def stageBody (f : Nat) (s : Stage) : AnfExp :=
  let keep := fun x => AnfExp.letVal 5 (.directCall f [.var 2]) (
    .letVal 6 (.ctorBox 1 [x,.var 5]) (.ret (.var 6)))
  listCases 0 1 2 (.ret (.scalar 0)) (match s with
    | .map op k => .letVal 3 (.prim op (.var 1) (.scalar k)) (keep (.var 3))
    | .filter op k c =>
      .letVal 3 (.prim op (.var 1) (.scalar k)) (
      .letVal 4 (.prim .eq (.var 3) (.scalar c)) (
      .ifScalar (.var 4) (keep (.var 1)) (.tailCall f [.var 2]))))

inductive Sink where
  | fold (op : AnfPrimOp)
  | length
  | collect
  deriving Inhabited

def sinkBody (f : Nat) (s : Sink) : AnfExp :=
  listCases 0 2 3 (.ret (.var 1)) (match s with
    | .fold op => .letVal 4 (.prim op (.var 1) (.var 2)) (.tailCall f [.var 3,.var 4])
    | .length => .letVal 4 (.prim .add (.var 1) (.scalar 1)) (.tailCall f [.var 3,.var 4])
    | .collect => .letVal 4 (.directCall f [.var 3,.var 1]) (
        .letVal 5 (.ctorBox 1 [.var 2,.var 4]) (.ret (.var 5))))

def encode : List UInt64 → PureVal
  | [] => nilV
  | x::xs => consV (.scalar x) (encode xs)

def generate (stride : UInt64) : Nat → UInt64 → List UInt64
  | 0, _ => []
  | n+1, i => i :: generate stride n (i + stride)

def consume (s : Sink) : List UInt64 → PureVal → Option PureVal
  | [], z => some z
  | x::xs, z =>
    match s,z with
    | .collect,_ => (consume s xs z).map (consV (.scalar x))
    | .fold op,.scalar a => consume s xs (.scalar (evalAnfPrim op a x))
    | .length,.scalar a => consume s xs (.scalar (a+1))
    | _,_ => none

variable {ds : Table} {f : Nat} {stride : UInt64}

theorem source_eq (hf : Has ds f [0,1] (sourceBody f stride)) (n : Nat) (u : UInt64)
    (hu : u.toNat = n) (i : UInt64) :
    call ds f [.scalar u,.scalar i] = some (encode (generate stride n i)) := by
  induction n generalizing u i with
  | zero =>
    have : u = 0 := UInt64.toNat_inj.mp hu
    subst u
    simp [hf.eqn,sourceBody,branch,ret,evalPureAtom,PureEnv.bindMany,PureEnv.bind,
      PureEnv.lookup?,generate,encode,nilV]
  | succ n ih =>
    have nz : u ≠ 0 := by intro he; subst u; simp at hu
    rw [hf.eqn]
    simp [sourceBody,branch,let_prim,let_call,let_box,ret,evalPureAtom,evalPureAtoms,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,nz,ih _ (pred_eq hu),generate,encode,consV]
    <;> rfl

theorem stage_eq {s : Stage} (hf : Has ds f [0] (stageBody f s)) (xs : List UInt64) :
    call ds f [encode xs] = some (encode (xs.filterMap s.apply)) := by
  induction xs with
  | nil =>
    cases s <;> simp [hf.eqn,stageBody,listCases,case_of,ret,evalPureAtom,findMatchingPureAlt,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,encode,nilV]
  | cons x xs ih =>
    rw [hf.eqn]
    cases s with
    | map op k =>
      simp [stageBody,listCases,case_of,ret,let_prim,let_call,let_box,evalPureAtom,evalPureAtoms,
        findMatchingPureAlt,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,encode,consV,ih,Stage.apply]
    | filter op k c =>
      by_cases h : evalAnfPrim op x k = c <;>
        simp [stageBody,listCases,case_of,ret,let_prim,let_call,let_box,branch,tail_call,
          evalPureAtom,evalPureAtoms,findMatchingPureAlt,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,
          encode,consV,ih,Stage.apply,show ∀ a b, evalAnfPrim .eq a b = if a == b then 1 else 0 from
            fun _ _ => rfl,h]

theorem sink_eq {s : Sink} (hf : Has ds f [0,1] (sinkBody f s)) (xs : List UInt64) (z : PureVal) :
    call ds f [encode xs,z] = consume s xs z := by
  induction xs generalizing z with
  | nil =>
    cases s <;> simp [hf.eqn,sinkBody,listCases,case_of,ret,evalPureAtom,findMatchingPureAlt,
      PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,encode,nilV,consume]
  | cons x xs ih =>
    rw [hf.eqn]
    cases s
    case collect =>
      simp [sinkBody,listCases,case_of,ret,let_call,let_box,evalPureAtom,evalPureAtoms,
        findMatchingPureAlt,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,encode,consV,ih,consume]
      cases consume .collect xs z <;> rfl
    all_goals
      cases z <;> simp [sinkBody,listCases,case_of,let_prim,tail_call,evalPureAtom,evalPureAtoms,
        findMatchingPureAlt,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,encode,consV,ih,consume]
      <;> rfl

abbrev Stages := List (Nat × Stage)

def passes (sink : Nat) : Stages → Nat → AnfExp
  | [], x => .tailCall sink [.var x,.var 2]
  | (f,_) :: ss, x => .letVal (x+1) (.directCall f [.var x]) (passes sink ss (x+1))

def pipeline (src sink : Nat) (ss : Stages) : AnfExp :=
  .letVal 3 (.directCall src [.var 0,.var 1]) (passes sink ss 3)

def validStages (ds : Table) (ss : Stages) : Prop :=
  ∀ p ∈ ss, Has ds p.1 [0] (stageBody p.1 p.2)

def through : Stages → List UInt64 → List UInt64
  | [], xs => xs
  | (_,s)::ss, xs => through ss (xs.filterMap s.apply)

theorem passes_eq {sink : Nat} {s : Sink} (hk : Has ds sink [0,1] (sinkBody sink s))
    (ss : Stages) (ok : validStages ds ss) (xs : List UInt64) (z : PureVal)
    (x : Nat) (hx : 2 < x) (ρ : PureEnv) (atX : ρ.lookup? x = some (encode xs))
    (atZ : ρ.lookup? 2 = some z) :
    run ds ρ [] (passes sink ss x) = consume s (through ss xs) z := by
  induction ss generalizing x xs ρ with
  | nil => simp [passes,tail_call,evalPureAtoms,evalPureAtom,atX,atZ,sink_eq hk,through]
  | cons p ss ih =>
    obtain ⟨i,t⟩ := p
    have stage : Has ds i [0] (stageBody i t) := ok (i,t) (by simp)
    simp [passes,let_call,evalPureAtom,evalPureAtoms,atX,stage_eq stage,through]
    apply ih (fun p hp => ok p (by simp [hp])) _ _ (by omega)
    · simp [lookup_bind]
    · simp [lookup_bind,show x+1 ≠ 2 by omega,atZ]

/-- One test per filter. A rejected item jumps directly to the next
    iteration with the same accumulator. The only list construction in
    the generated loop is the final output of a list-valued sink. -/
def finish (f : Nat) (s : Sink) (x : AnfAtom) : AnfExp :=
  match s with
  | .fold op => .letVal 5 (.prim op (.var 2) x) (.tailCall f [.var 3,.var 4,.var 5])
  | .length => .letVal 5 (.prim .add (.var 2) (.scalar 1)) (.tailCall f [.var 3,.var 4,.var 5])
  | .collect => .letVal 5 (.directCall f [.var 3,.var 4,.var 2]) (
      .letVal 6 (.ctorBox 1 [x,.var 5]) (.ret (.var 6)))

def emit (f : Nat) (s : Sink) : Stages → Nat → AnfAtom → AnfExp
  | [], _, x => finish f s x
  | (_, .map op k) :: ss, j, x =>
    .letVal j (.prim op x (.scalar k)) (emit f s ss (j+1) (.var j))
  | (_, .filter op k c) :: ss, j, x =>
    .letVal j (.prim op x (.scalar k)) (
    .letVal (j+1) (.prim .eq (.var j) (.scalar c)) (
    .ifScalar (.var (j+1)) (emit f s ss (j+2) x) (.tailCall f [.var 3,.var 4,.var 2])))

def fused (f : Nat) (stride : UInt64) (ss : Stages) (s : Sink) : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 3 (.prim .sub (.var 0) (.scalar 1)) (
     .letVal 4 (.prim .add (.var 1) (.scalar stride)) (
     emit f s ss 7 (.var 1))))
    (.ret (.var 2))

theorem through_nil (ss : Stages) : through ss [] = [] := by
  induction ss <;> simp_all [through]

theorem emit_eq (ss : Stages) (s : Sink) (xs : List UInt64) (u i : PureVal) (z : PureVal) (valid : Bool)
    (rec : ∀ w, call ds f [u,i,w] = if valid then consume s (through ss xs) w else none)
    (j x : Nat) (jx : x < j) (lo : 7 ≤ j) (safe : x = 1 ∨ 7 ≤ x)
    (v : UInt64) (ρ : PureEnv) (a : ρ.lookup? 2 = some z)
    (b : ρ.lookup? 3 = some u) (c : ρ.lookup? 4 = some i)
    (d : ρ.lookup? x = some (.scalar v)) :
    run ds ρ [] (emit f s ss j (.var x)) = if valid then consume s (through ss (v::xs)) z else none := by
  induction ss generalizing xs j x v ρ with
  | nil =>
    simp only [through] at rec ⊢
    cases s
    case collect =>
      simp [emit,finish,let_call,let_box,ret,evalPureAtoms,evalPureAtom,a,b,c,rec,lookup_bind,
        d,show 5 ≠ x by omega,consume]
      cases valid <;> simp <;> cases consume .collect xs z <;> rfl
    all_goals
      cases z <;> simp [emit,finish,let_prim,tail_call,evalPureAtoms,evalPureAtom,a,b,c,d,rec,
        lookup_bind,consume] <;> cases valid <;> rfl
  | cons p ss ih =>
    obtain ⟨idx,t⟩ := p
    simp only [through] at rec ⊢
    cases t with
    | map op k =>
      simp [emit,let_prim,evalPureAtom,d,Stage.apply]
      apply ih _ rec _ _ (by omega) (by omega) (by omega) _ _
      all_goals simp [lookup_bind,a,b,c,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]
    | filter op k r =>
      by_cases h : evalAnfPrim op v k = r
      · simp [emit,let_prim,branch,evalPureAtom,d,lookup_bind,Stage.apply,
          show ∀ t w, evalAnfPrim .eq t w = if t == w then 1 else 0 from fun _ _ => rfl,h]
        apply ih _ rec _ _ (by omega) (by omega) safe _ _
        all_goals simp [lookup_bind,a,b,c,d,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega,
          show j+1 ≠ 2 by omega,show j+1 ≠ 3 by omega,show j+1 ≠ 4 by omega,
          show j ≠ x by omega,show j+1 ≠ x by omega]
      · simp [emit,let_prim,branch,tail_call,evalPureAtom,evalPureAtoms,d,lookup_bind,Stage.apply,
          show ∀ t w, evalAnfPrim .eq t w = if t == w then 1 else 0 from fun _ _ => rfl,h,a,b,c,
          show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega,
          show j+1 ≠ 2 by omega,show j+1 ≠ 3 by omega,show j+1 ≠ 4 by omega,rec]

theorem fused_eq {s : Sink} {ss : Stages} (hf : Has ds f [0,1,2] (fused f stride ss s))
    (n : Nat) (u : UInt64) (hu : u.toNat = n) (i : UInt64) (z : PureVal) :
    call ds f [.scalar u,.scalar i,z] = consume s (through ss (generate stride n i)) z := by
  induction n generalizing u i z with
  | zero =>
    have : u = 0 := UInt64.toNat_inj.mp hu
    subst u
    simp [hf.eqn,fused,branch,ret,evalPureAtom,PureEnv.bindMany,PureEnv.bind,
      PureEnv.lookup?,generate,through_nil,consume]
  | succ n ih =>
    have nz : u ≠ 0 := by intro he; subst u; simp at hu
    rw [hf.eqn]
    simp [fused,branch,let_prim,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,nz,generate]
    exact emit_eq ss s _ _ _ _ true (ih _ (pred_eq hu) (i + stride)) 7 1 (by decide)
      (by decide) (.inl rfl) i _ rfl rfl rfl rfl

theorem fusion {src sink : Nat} {s : Sink} {ss : Stages}
    (hs : Has ds src [0,1] (sourceBody src stride)) (ok : validStages ds ss)
    (hk : Has ds sink [0,1] (sinkBody sink s)) (hf : Has ds f [0,1,2] (pipeline src sink ss))
    {os : Table} (ho : Has os f [0,1,2] (fused f stride ss s)) (vs : List PureVal) :
    call ds f vs = call os f vs := by
  match vs with
  | [x,y,z] =>
    rw [hf.eqn]
    simp [pipeline,let_call,evalPureAtom,evalPureAtoms,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
    cases x with
    | scalar u =>
      by_cases h : u = 0
      · subst u
        rw [hs.eqn,ho.eqn]
        simp [sourceBody,fused,branch,ret,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
        have p := passes_eq hk ss ok [] z 3 (by decide)
          [(3,.scalar 0),(2,z),(1,y),(0,.scalar 0)] rfl rfl
        simpa [through_nil,consume] using p
      cases y with
      | scalar i =>
        rw [source_eq hs u.toNat u rfl i, fused_eq ho u.toNat u rfl i z]
        exact passes_eq hk ss ok _ z 3 (by decide) _ rfl rfl
      | ctor | pap | array =>
        simp [hs.eqn,ho.eqn,sourceBody,fused,branch,let_prim,evalPureAtom,PureEnv.bindMany,
          PureEnv.bind,PureEnv.lookup?,h]
    | ctor | pap | array =>
      simp [hs.eqn,ho.eqn,sourceBody,fused,branch,evalPureAtom,PureEnv.bindMany,
        PureEnv.bind,PureEnv.lookup?]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [hf.eqn,ho.eqn]

#trjitt_verify_axioms source_eq
#trjitt_verify_axioms stage_eq
#trjitt_verify_axioms sink_eq
#trjitt_verify_axioms passes_eq
#trjitt_verify_axioms through_nil
#trjitt_verify_axioms emit_eq
#trjitt_verify_axioms fused_eq
#trjitt_verify_axioms fusion

end Sinter.Perceus.Uplift
