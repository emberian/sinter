-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto
import tests.observations.Difference

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
namespace Propagation
open Sinter.Core.Observation.Difference

-- No abduce_observation command and no offer on free.
def free (s : State) (i j n : Nat) := resume (push (push s i) j) n
def closed (n : Nat) := free (seed 11) 3 4 n + 5
def openCase (s : State) (n : Nat) := free s 3 4 n + 5
def bad (n : Nat) := free (5,2,3) 0 0 n
def both (s : State) (n : Nat) := (closed n, openCase s n)
def outer (k n : Nat) := openCase (seed k) n
def unrelated (n : Nat) := n+1
def shadow (_s : State) (n : Nat) := closed n + free (seed 42) n n n + unrelated n

def directCase (n : Nat) := resume (seed 11) n
def cuts (n : Nat) := (directCase n, closed n)
def guarded (s : State) (n : Nat) :=
  if s.2.1 = pairs s.2.2 then free s 3 4 n else free s 0 0 n
noncomputable def inherited (s : State) (n : Nat) :=
  resume s n + Classical.choice (show Nonempty Nat from ⟨1⟩)
noncomputable def cannotExport (n : Nat) := inherited (seed 5) n

open Lean Meta Elab Command Sinter.Elab.ObservationAuto Sinter.Elab.ObservationLibrary

run_cmd liftTermElabM do
  let before ← getEnv
  let st ← optimize ``closed `Propagation.stopped {wakeups := 0}
  unless st.selected == ``closed && st.cuts.isEmpty &&
      st.trials.any (fun t => t.source == ``free && t.needs.size == 1) do
    throwError "disabled propagation did not retain the original"
  let closedPlan ← optimize ``closed `Propagation.fast
  unless closedPlan.cuts.map Prod.fst == #[``closed] &&
      closedPlan.trials.any (fun t => t.source == ``closed &&
        t.suppliedBy == some ``free && t.candidate.isSome) do
    throwError "no caller discharge"
  let siblings ← optimize ``both `Propagation.paired
  unless siblings.cuts.map Prod.fst == #[``closed] &&
      siblings.trials.any (fun t => t.source == ``openCase && t.needs.size == 1) do
    throwError "a sibling inherited another caller's seed"
  let chain ← optimize ``outer `Propagation.twice
  unless chain.cuts.map Prod.fst == #[``outer] &&
      chain.trials.any (fun t => t.source == ``outer && t.suppliedBy == some ``openCase) do
    throwError "missed second wake"
  let short ← optimize ``outer `Propagation.cutoff {wakeups := 1}
  unless short.truncated && short.cuts.isEmpty && short.selected == ``outer do
    throwError "wakeup budget did not stop"
  let zero ← optimize ``closed `Propagation.zero {attempts := 0}
  unless zero.truncated && zero.trials.isEmpty && zero.selected == ``closed do
    throwError "attempts 0 must disable every stage"
  let overlap ← optimize ``shadow `Propagation.single
  unless overlap.cuts.map Prod.fst == #[``shadow] &&
      overlap.trials.all (fun t => t.source != ``unrelated || t.suppliedBy.isNone) do
    throwError "dead or unrelated edge"
  let combined ← optimize ``cuts `Propagation.combined
  unless combined.cuts.size == 2 && combined.cuts.any (·.1 == ``closed) &&
      combined.cuts.any (·.1 == ``directCase) do
    throwError "independently selected cut lost"
  let branch ← optimize ``guarded `Propagation.selectedArm
  unless branch.cuts.map Prod.fst == #[``guarded] do throwError "guard not used"
  let illegal ← optimize ``cannotExport `Propagation.forbidden
  unless illegal.cuts.isEmpty && illegal.trials.any
      (fun t => t.reason.any (·.contains "conditional source depends on Classical.choice")) do
    throwError "relaxed the conditional proof policy"
  let env ← getEnv
  for n in [``free,``openCase,``closed,``outer,``both] do
    unless offers env n == offers before n && ((Compiler.CSimp.ext.getState env).map.find? n).isNone do
      throwError "automatic private law escaped through {n}"
  unless count env .offer == count before .offer do throwError "offer count changed"

-- No law learned above is usable by a later independent planning run.
run_cmd liftTermElabM do
  for (n,dst) in [(``openCase,`Propagation.unknown),(``bad,`Propagation.refuted)] do
    let r ← optimize n dst
    unless r.cuts.isEmpty && r.selected == n && !(← getEnv).contains dst do
      throwError "inadmissible caller specialized"
    unless r.trials.any (fun t => t.source == n && t.suppliedBy == some ``free &&
        (if n == ``bad then t.reason.any (·.contains "1 refuted") else t.needs.size == 1)) do
      throwError "lost conditional diagnostic"
  let probe ← Sinter.Elab.ObservationAbduction.inspect ``closed
  unless (probe.getObjValAs? String "status").toOption == some "no_match" do
    throwError "hidden registry mutation"

example : guarded = selectedArm := selectedArm_link
example (s : Sinter.Core.Observation.Difference.State) (n : Nat) :
    selectedArm s n = if s.2.1 = pairs s.2.2 then
      Sinter.Core.Observation.Difference.fast (push (push s 3) 4) n else free s 0 0 n := rfl
example : cuts = combined := combined_link
example : closed = fast := fast_link
example : outer = twice := twice_link
example : both = paired := paired_link
example : shadow = single := single_link
example (k n : Nat) : twice k n = Sinter.Core.Observation.Difference.fast
    (push (push (seed k) 3) 4) n + 5 := rfl
example (s : Sinter.Core.Observation.Difference.State) (n : Nat) : (paired s n).2 = openCase s n := rfl
#print axioms twice_link
end Propagation
