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

open Sinter.Core.Observation Sinter.Core.Omni in
/-- A shared or externally supplied demand can contain redundant paths.
    The supplied subtree serves this occurrence whenever the packet
    semantically covers it, even if none of its original spellings match. -/
theorem packet_answers (s : Solution) {id : Nat} {c : Call} {chosen path tag}
    (atSite : s.graph.calls[id]? = some c) {packet : Demand}
    (enough : (s.call id).below packet)
    (one : packet.normalize.single? = some chosen)
    (req : Requires (constraints s.graph) (callId s.graph c) path tag)
    {E : EffectSig} {source : OmniTree E PureVal} {worker : OmniTree E (Option PureVal)}
    (supplies : Answers source (observe chosen false) worker) :
    ∃ suffix, path = chosen ++ suffix ∧
      Answers source (observe path tag)
        (materialize worker (fun packet => packet.bind (observe suffix tag))) := by
  simp only [call,atSite,Option.map_some,Option.getD_some] at enough
  have ans := Demand.normalize_answers.mpr ((s.covers req).mono enough)
  obtain ⟨suffix,rfl⟩ := ans.single_covers one
  exact ⟨suffix,rfl,supplies.decode _ (fun x => (observe_append chosen suffix tag x).symm)⟩

end Sinter.Perceus.ObservationPaths.Solution
