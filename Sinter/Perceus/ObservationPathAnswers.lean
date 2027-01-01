-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationPaths
import Sinter.Core.Observation

/-! Effectful continuation contract for the path solver. Keep the tower
    theory separate from the compiler's executable analysis. -/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationPaths.Solution
open ObservationGraph (Call)
open ObservationFlow (constraints callId)

open Sinter.Core.Observation Sinter.Core.Omni in
/-- A worker supplying the chosen subtree suffices for every derived
    question at this occurrence. Only the suffix decoder changes, even
    when the continuation performs visible effects. The worker still
    owes the subtree contract. -/
theorem single_answers (s : Solution) {id : Nat} {c : Call} {chosen path tag}
    (atSite : s.graph.calls[id]? = some c)
    (one : (s.call id).single? = some chosen)
    (req : Requires (constraints s.graph) (callId s.graph c) path tag)
    {E : EffectSig} {source : OmniTree E PureVal} {worker : OmniTree E (Option PureVal)}
    (supplies : Answers source (observe chosen false) worker) :
    ∃ suffix, path = chosen ++ suffix ∧
      Answers source (observe path tag)
        (materialize worker (fun packet => packet.bind (observe suffix tag))) := by
  obtain ⟨suffix,rfl⟩ := s.single_covers atSite one req
  exact ⟨suffix,rfl,supplies.decode _ (fun x => (observe_append chosen suffix tag x).symm)⟩

end Sinter.Perceus.ObservationPaths.Solution
