/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringSteps
import Sinter.Assurance.Path

/-! Symbolic execution up to the next related control point. Branch
predictions are proof obligations on the actual source values. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation Sinter.Runtime

def follow (m : SinterModule) : Nat → StepOutcome → List Bool → Prop × Option StepOutcome
  | 0,o,_ => (True,some o)
  | _+1,.returned ..,_ | _+1,.trapped ..,_ => (False,none)
  | n+1,.next s,p =>
    let (condition,rest,out) := Path.next m s p
    match out with
    | none => (False,none)
    | some t =>
      let tail := follow m n t rest
      (Path.requireEdge condition tail.1,tail.2)

theorem follow_segment {m : SinterModule} {n : Nat} {o t : StepOutcome} {p : List Bool}
    (test : (follow m n o p).1) (eq : (follow m n o p).2 = some t) : Segment m o t := by
  induction n generalizing o p with
  | zero => cases eq; exact .refl
  | succ n ih =>
    cases o with
    | returned | trapped => contradiction
    | next s =>
      simp only [follow] at test eq
      cases out : (Path.next m s p).2.2 with
      | none => simp [out] at eq
      | some u =>
        rw [out] at test eq
        obtain ⟨head,tail⟩ := Path.splitEdge test
        exact .step (.step ((Path.next_ok m s p head).symm.trans out)) (ih tail eq)

namespace Count

def main : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 1 (.directCall 1 [.var 0]) (.tailCall 2 [.var 1]))
    (.ret (.scalar 42))

def dec : AnfExp :=
  .letVal 1 (.prim .sub64 (.var 0) (.scalar 1)) (.ret (.var 1))

def route : AnfExp :=
  .jp 7 [1] (.tailCall 0 [.var 1])
    (.cases 0 [.mk 0 true [] (.jmp 7 [.scalar 0])] (some (.jmp 7 [.var 0])))

def unary (name : String) (body : AnfExp) : AnfFunDecl :=
  {name,params := [(0,.owned)],signature := .scalars [0] true,body}

def source : AnfModule :=
  ⟨[unary "count" main,unary "dec" dec,unary "route" route],0⟩
def rc := perceusCompileModule source
def code := linked rc

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem pure_wf : PureWf source := by
  refine ⟨⟨by decide,fun d hd => ?_⟩,rfl⟩
  simp only [source,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl <;> refine ⟨?_,rfl⟩ <;>
      simp [unary,main,dec,route,NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,AlphaHygiene.scan,
        AlphaHygiene.scanArms,AlphaHygiene.scanDefault,BitSet.contains_empty,BitSet.contains_insert]

theorem wf : checkModuleWf code = true := by
  rw [code,linked_wf_suffix]; witness_refl

/-- High registers and the accumulated observation log are unrestricted
at these cuts. They are carried by the actual target transitions. -/
private def visible : Option StepOutcome → Option StepOutcome
  | some (.next s) => some (.next {s with regsHi := #[],snaps := []})
  | some (.returned x vs _) => some (.returned x vs [])
  | _ => none

private def enter (route : Bool) (x : UInt64) (vs : Arenas) (hi : Array UInt64)
    (log : List ObserveSnap) : StepOutcome :=
  .next {funcId := if route then code.entryFunc + 2 else code.entryFunc
         blkId := 0,pc := 0,frames := [],arenas := vs,regsHi := hi,snaps := log
         regs := if route then #[tagScalar x,0,0,0,0,0,0,0,0] else #[tagScalar x,0,0,0,0,0,0,0]}

private theorem transfer {n : Nat} {s : StepOutcome} {p : List Bool} {next x vs}
    (cond : (follow code n s p).1)
    (obs : visible (follow code n s p).2 = some (enter next x vs #[] [])) :
    ∃ hi log, Segment code s (enter next x vs hi log) := by
  cases e : (follow code n s p).2 with
  | none => rw [e] at obs; contradiction
  | some t =>
    rw [e] at obs
    cases t with
    | returned | trapped => simp only [visible,enter,Option.some.injEq,reduceCtorEq] at obs
    | next u =>
      obtain ⟨f,b,pc,rs,hi,fs,vs,log⟩ := u
      simp only [visible,enter,Option.some.injEq,StepOutcome.next.injEq,ExecState.mk.injEq] at obs
      obtain ⟨rfl,rfl,rfl,rfl,_,rfl,rfl,_⟩ := obs
      exact ⟨hi,log,follow_segment cond e⟩

private theorem take_call (x : UInt64) (vs hi log) (small : x.toNat < 2^63) (nz : x ≠ 0) :
    ∃ hi' log', Segment code (enter false x vs hi log) (enter true (x-1) vs hi' log') := by
  have un := untagScalar_tagScalar x small
  apply transfer (n := 12) (p := [true])
  · have cond : (follow code 12 (enter false x vs hi log) [true]).1 =
        ((untagScalar (tagScalar x) != 0) = true ∧ True) := by witness_refl
    rw [cond,un]
    exact ⟨by simp [nz],trivial⟩
  · have eq : visible (follow code 12 (enter false x vs hi log) [true]).2 =
        some (enter true (untagScalar (tagScalar x)-1) vs #[] []) := by witness_refl
    rw [un] at eq
    exact eq

private theorem take_join (x : UInt64) (vs hi log) (small : x.toNat < 2^63) :
    ∃ hi' log', Segment code (enter true x vs hi log) (enter false x vs hi' log') := by
  by_cases z : x = 0
  · subst x
    apply transfer (n := 8) (p := [])
    · rw [show (follow code 8 (enter true 0 vs hi log) []).1 = True by witness_refl]; trivial
    · witness_refl
  have ne : tagScalar x ≠ 1 := by
    intro h
    exact z ((untagScalar_tagScalar x small).symm.trans (congrArg untagScalar h))
  apply transfer (n := 7) (p := [false])
  · have cond : (follow code 7 (enter true x vs hi log) [false]).1 =
        ((evalCmp .eq false (tagScalar x) 1 != 0) = false ∧ True) := by witness_refl
    rw [cond]
    simp [evalCmp,ne]
  · witness_refl

private theorem finish_return {m : SinterModule} {n : Nat} {o : StepOutcome} {p vs x}
    (test : (follow m n o p).1)
    (eq : visible (follow m n o p).2 = some (.returned x vs [])) :
    ∃ sn, Segment m o (.returned x vs sn) := by
  cases e : (follow m n o p).2 with
  | none => rw [e] at eq; contradiction
  | some t =>
    rw [e] at eq
    cases t with
    | next | trapped => simp only [visible,Option.some.injEq,reduceCtorEq] at eq
    | returned y out sn =>
      cases eq
      exact ⟨sn,follow_segment test e⟩

private theorem stop (vs hi log) :
    ∃ log', Segment code (enter false 0 vs hi log) (.returned (tagScalar 42) vs log') := by
  apply finish_return (n := 5) (p := [])
  · rw [show (follow code 5 (enter false 0 vs hi log) []).1 = True by witness_refl]; trivial
  · witness_refl

private def env (x : UInt64) : RcEnv := {owned := [(0,.scalar x)]}

private def again : AnfExp :=
  .letVal 1 (.directCall 1 [.var 0]) (.tailCall 2 [.var 1])

private def first : AnfExp := .ifScalar (.var 0) again (.drop 0 (.ret (.scalar 42)))
private def worker : AnfExp :=
  .letVal 1 (.prim .sub64 (.var 0) (.scalar 1)) (.drop 0 (.ret (.var 1)))
private def arms := [AnfAlt.mk 0 true [] (.drop 0 (.jmp 7 [.scalar 0]))]
private def branch := AnfExp.cases 0 arms (some (.jmp 7 [.var 0]))
private def dispatch : AnfExp := .jp 7 [1] (.tailCall 0 [.var 1]) branch

private inductive Cut (vs : Arenas) : Invariant where
  | head {x : UInt64} {hi log} : x.toNat < 2^63 →
      Cut vs (.exp {} (env x) [] first []) (enter false x vs hi log)
  | done {log} : Cut vs (.done {} (.scalar 42) []) (.returned (tagScalar 42) vs log)

private abbrev Rel (vs : Arenas) := Between rc.funcs code (Cut vs)

private theorem next_head {x : UInt64} {vs hi log} (small : x.toNat < 2^63) :
    Rel vs (.exp {} (env x) [] first []) (enter false x vs hi log) := .cut (.head small)

private theorem start_decl : rc.funcs[0]? = some (unary "count" first) := by witness_refl
private theorem dec_decl : rc.funcs[1]? = some (unary "dec" worker) := by witness_refl
private theorem route_decl : rc.funcs[2]? = some (unary "route" dispatch) := by witness_refl

private def target : RcJp := ⟨7,[1],.tailCall 0 [.var 1]⟩

private theorem join_path {x : UInt64} (small : x.toNat < 2^63) (vs hi log) :
    Rel vs (.exp {} (env x) [] dispatch []) (enter true x vs hi log) := by
  obtain ⟨hi',log',seg⟩ := take_join x vs hi log small
  refine .before rfl .refl ?_
  intro q edge
  cases edge with
  | join =>
    refine .before rfl .refl ?_
    intro q edge
    cases edge with
    | project read => cases read
    | arm read pick =>
      cases read
      have z : x = 0 := by
        apply Classical.byContradiction
        intro nz
        simp [arms,findMatchingRcAlt,nz] at pick
      subst x
      cases pick
      refine .dropScalar (rest := {}) (w := 0) rfl ?_
      refine .jump (jp := target) (rest := {}) (vs := [.scalar 0]) rfl rfl .refl ?_
      exact .tail (rest := {}) start_decl rfl seg (next_head small)
    | miss =>
      refine .jump (jp := target) (rest := {}) (vs := [.scalar x]) rfl rfl .refl ?_
      exact .tail (rest := {}) start_decl rfl seg (next_head small)

private theorem call_path {x : UInt64} (nz : x ≠ 0) (small : x.toNat < 2^63) (vs hi log) :
    Rel vs (.exp {} (env x) [] again []) (enter false x vs hi log) := by
  obtain ⟨hi',log',seg⟩ := take_call x vs hi log small nz
  have nonzero : x.toNat ≠ 0 := fun h => nz (UInt64.toNat_inj.mp h)
  have lt : (x-1).toNat < 2^63 := by
    rw [UInt64.toNat_sub_of_le x 1 (by change 1 ≤ x.toNat; omega)]
    omega
  refine .call (callee := env x) (rest := {}) dec_decl rfl .refl ?_
  refine .primitive (l := x) (r := 1) rfl rfl .refl ?_
  refine .dropScalar (w := x) (rest := {owned := [(1,.scalar (x-1))]}) rfl ?_
  refine .ret (v := .scalar (x-1)) (rest := {}) rfl .refl (.resume .refl ?_)
  exact .tail (rest := {}) route_decl rfl seg (join_path lt vs hi' log')

private theorem zero_path (vs hi log) :
    Rel vs (.exp {} (env 0) [] (.drop 0 (.ret (.scalar 42))) []) (enter false 0 vs hi log) := by
  obtain ⟨sn,seg⟩ := stop vs hi log
  refine .dropScalar (rest := {}) (w := 0) rfl ?_
  exact .ret (rest := {}) rfl seg (.cut .done)

private def answer (vs : Arenas) : Post := fun v h r out =>
  v = .scalar 42 ∧ h = {} ∧ r = .answer (tagScalar 42) ∧ out = vs

private theorem diagram (vs : Arenas) : Simulation rc.funcs code (Rel vs) (answer vs) := by
  apply Between.simulation
  · intro p q o inv edge
    cases inv with
    | @head x hi log small =>
      cases edge with
      | branch read =>
        cases read
        refine ⟨_,.refl,?_⟩
        by_cases z : x = 0
        · subst x; exact zero_path vs hi log
        · rw [ite_eq_left (by simp [z] : (x != 0) = true)]
          exact call_path z small vs hi log
    | done => cases edge
  · intro h v o inv
    cases inv with
    | done => exact ⟨.answer (tagScalar 42),_,_,rfl,rfl,rfl,rfl,rfl⟩

/-- Every successful RC run, across arbitrarily many trips around the
mutual call graph. The branch may be taken on the first entry, after
one trip, or after many. The final views are the original caller views. -/
theorem lower {k : Nat} {v h} (x : UInt64) (w : World) (small : x.toNat < 2^63)
    (run : evalRcModule k rc [.scalar x] = .ok (v,h)) :
    ∃ r : Run, r.args = [tagScalar x] ∧ r.initial = w ∧ r.exec code ∧
      v = .scalar 42 ∧ h = {} ∧ r.result = .answer (tagScalar 42) ∧ r.final = w.views := by
  have init : Entry rc [.scalar x] code [tagScalar x] w (Rel w.views) := by
    intro d find _
    change rc.funcs[0]? = some d at find
    rw [start_decl] at find
    cases find
    refine ⟨{funcId := code.entryFunc,blkId := 0,pc := 0,regs := #[tagScalar x,0,0,0,0,0,0,0],
             frames := [],arenas := w.views,snaps := []},by witness_refl,?_⟩
    exact next_head (hi := #[]) (log := []) small
  obtain ⟨r,a,b,c,d,_⟩ := (diagram w.views).lower init run
  exact ⟨r,a,b,c,d⟩

private theorem trip (k : Nat) (x : UInt64) (nz : x ≠ 0) :
    evalRcModule (k+8) rc [.scalar x] =
      evalRcExp (k+4) rc.funcs {} (env (x-1)) [target] branch := by
  have start : evalRcModule (k+8) rc [.scalar x] = evalRcExp (k+7) rc.funcs {} (env x) []
      (if x != 0 then again else .drop 0 (.ret (.scalar 42))) := by witness_refl
  rw [start,ite_eq_left (by simp [nz] : (x != 0) = true)]
  witness_refl

private theorem through_join (k : Nat) (y : UInt64) :
    evalRcExp (k+4) rc.funcs {} (env y) [target] branch =
      evalRcModule (if y == 0 then k else k+1) rc [.scalar y] := by
  by_cases z : y = 0
  · subst y; witness_refl
  have miss : findMatchingRcAlt {} (.scalar y) arms = .ok none := by
    simp [findMatchingRcAlt,arms,z]
  rw [branch,evalRcExp.eq_def]
  simp only [show (env y).peekVar? 0 = some (.scalar y) from rfl, miss,
    ite_eq_right (by simp [z] : ¬(y == 0) = true)]
  witness_refl

/-- The simulation is inhabited at every input, including on the
zero-key and default paths through the join. -/
theorem terminates (x : UInt64) :
    evalRcModule (8*x.toNat+3) rc [.scalar x] = .ok (.scalar 42,{}) := by
  induction hx : x.toNat generalizing x with
  | zero =>
    have : x = 0 := UInt64.toNat_inj.mp hx
    subst x
    rfl
  | succ n ih =>
    have pos : x ≠ 0 := by
      intro eq; subst x; simp at hx
    have pred : (x-1).toNat = n := by
      rw [UInt64.toNat_sub_of_le x 1 (by change 1 ≤ x.toNat; omega), hx,
          show (1 : UInt64).toNat = 1 from rfl, Nat.add_sub_cancel]
    rw [show 8*(n+1)+3 = 8*n+3+8 by omega,trip _ x pos,through_join]
    have run := ih (x-1) pred
    split
    · exact run
    · have more := evalRcModule_extends rc [.scalar (x-1)] (Nat.le_succ (8*n+3))
      rw [run] at more
      exact (more.resolve_left (by simp)).symm

theorem executes (x : UInt64) (w : World) (small : x.toNat < 2^63) :
    ∃ r : Run, r.args = [tagScalar x] ∧ r.initial = w ∧ r.exec code ∧
      r.result = .answer (tagScalar 42) ∧ r.final = w.views := by
  obtain ⟨r,a,b,c,_,_,d⟩ := lower x w small (terminates x)
  exact ⟨r,a,b,c,d⟩

end Count
end Sinter.Assurance.Lowering
