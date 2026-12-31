/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.OpenWorldMany

/-!
# Verified rows in a larger image

The compiler assigns physical slots after selecting a runtime slice and
ordering the reachable procedures. A semantic interface at those slots
can be used in any image containing its bodies. In particular the rest
of the image need not be expressible as component definitions or stubs.
-/

set_option autoImplicit false
namespace Sinter.Cert.LogicalRelation
open Sinter.Ir Sinter.Cert.CompositionalLink

variable {C : Language} {As : List Interface} {m : SinterModule}

/-- Imports outside the selected family need a call proof in the actual
environment. Calls within the family, including callbacks, are justified
at all smaller fuels by the same induction. -/
theorem installed_calls {e : Environment}
    (checked : ∀ A ∈ As, Verified C A)
    (wire : Compatible C (As.flatMap Interface.imports) (As.flatMap Interface.exports))
    (installed : ∀ A ∈ As, Installed A.component e)
    (external : ∀ t ∈ As.flatMap Interface.imports,
      (¬ ∃ s ∈ As.flatMap Interface.exports, s.abi = t.abi) →
      ∀ k, Calls {C with machine := e} k t)
    (fuel : Nat) : ∀ s ∈ As.flatMap Interface.exports, Calls {C with machine := e} fuel s := by
  induction fuel using Nat.strongRecOn with
  | ind k ih =>
    intro s hs
    obtain ⟨A,hA,hs⟩ := List.mem_flatMap.mp hs
    refine (checked A hA).bodies e (installed A hA) k ?_ s hs
    intro j lt t ht
    have mem : t ∈ As.flatMap Interface.imports := List.mem_flatMap.mpr ⟨A,hA,ht⟩
    by_cases found : ∃ u ∈ As.flatMap Interface.exports, u.abi = t.abi
    · obtain ⟨u,hu,eq⟩ := found
      exact wire t mem u hu eq e j (ih j lt u hu)
    · exact external t mem found j

/-- Full SSA execution, heap and frame guarantees for every selected
export. Other rows need no call contract unless they supply an import. -/
theorem installed_link_sound
    (checked : ∀ A ∈ As, Verified C A)
    (wire : Compatible C (As.flatMap Interface.imports) (As.flatMap Interface.exports))
    (installed : ∀ A ∈ As, Installed A.component (closedEnv m))
    (resolved : ∀ t ∈ As.flatMap Interface.imports, ∃ s ∈ As.flatMap Interface.exports,
      s.abi = t.abi) :
    ∀ s ∈ As.flatMap Interface.exports, Linked {C with machine := closedEnv m} m s := by
  intro s hs
  obtain ⟨A,hA,ha⟩ := List.mem_flatMap.mp hs
  exact .of_calls (C := C) ((checked A hA).abi s ha)
    (fun k => installed_calls checked wire installed
      (fun t ht missing => False.elim (missing (resolved t ht))) k s hs)

/-- Compare all bytes, types and layout of each named procedure, and
look up every import among definitions at its complete external ABI.
This check is independent of the semantic substitution proof. -/
def checkInstalled (m : SinterModule) (cs : List OpenComponent) : Bool :=
  let out := cs.flatMap OpenComponent.exports
  cs.all fun c => matchesRows m c && c.imports.all out.contains

theorem checkInstalled_iff {cs : List OpenComponent} :
    checkInstalled m cs = true ↔ ∀ c ∈ cs,
      (∀ d ∈ c.defs, m.funcs[d.1.slot.toNat]? = some d.2 ∧ hasABI d.1 d.2 = true) ∧
      (∀ t ∈ c.imports, t ∈ cs.flatMap OpenComponent.exports) := by
  simp only [checkInstalled, List.all_eq_true, Bool.and_eq_true, matchesRows_iff,
    List.contains_iff_mem]

theorem checkInstalled_evidence
    (checked : ∀ A ∈ As, Verified C A)
    (rows : checkInstalled m (As.map Interface.component) = true) :
    (∀ A ∈ As, Installed A.component (closedEnv m)) ∧
    (∀ t ∈ As.flatMap Interface.imports, ∃ s ∈ As.flatMap Interface.exports, s.abi = t.abi) := by
  have evidence := checkInstalled_iff.mp rows
  constructor
  · intro A hA d hd
    exact ⟨((evidence A.component (List.mem_map_of_mem hA)).1 d hd).1, rfl⟩
  · intro t ht
    obtain ⟨A,hA,ht⟩ := List.mem_flatMap.mp ht
    have abi : t.abi ∈ A.component.imports := by
      rw [← (checked A hA).inputs]
      exact List.mem_map_of_mem ht
    have out := (evidence A.component (List.mem_map_of_mem hA)).2 t.abi abi
    obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp out
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hc
    rw [← (checked B hB).outputs] at h
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp h
    exact ⟨s,List.mem_flatMap.mpr ⟨B,hB,hs⟩,eq⟩

theorem checkInstalled_sound
    (checked : ∀ A ∈ As, Verified C A)
    (wire : Compatible C (As.flatMap Interface.imports) (As.flatMap Interface.exports))
    (rows : checkInstalled m (As.map Interface.component) = true) :
    ∀ s ∈ As.flatMap Interface.exports, Linked {C with machine := closedEnv m} m s := by
  obtain ⟨installed,resolved⟩ := checkInstalled_evidence checked rows
  exact installed_link_sound checked wire installed resolved

end Sinter.Cert.LogicalRelation
