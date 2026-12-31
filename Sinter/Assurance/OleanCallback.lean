/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OpenProjection
import Sinter.Assurance.OpenCallback

/-! Use a projected function twice in the very environment that contains
the optimized export. The dispatcher is specialized for the closed identity
worker. The export is read from a real compiled package. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Project.Open
open Sinter.Ir Sinter.Cert CompositionalLink LogicalRelation OpenArrow OpenCallback
open LogicalRelation.Example (identityCode papVal papBlock papWorld noRoots)
open Sinter.Frontend.CicErasureSim (CicVal)
variable {src : Source} {entry : Frontend.KName} {m : SinterModule}

def Export.callbackSpec (x : Export src entry) := boundary x.pkg.metaData 1 x.fn higher

theorem Export.callback {x : Export src entry}
    (row : m.funcs[0]? = some identityCode) (root : m.entryFunc = 1)
    (ready : Linked (atModule m) m x.callbackSpec) (z : UInt64) :
    ∃ u us vs v a b k n last snaps,
      evalModule 2 m [128] papWorld.views = some (.returned u us snaps) ∧
      evalModule k {m with entryFunc := 0} [u,128] us = some (.returned v vs a) ∧
      evalModule n {m with entryFunc := 0} [v,z] vs = some (.returned z last b) := by
  have answer : x.callbackSpec.source 2 [papVal] = some papVal := rfl
  obtain ⟨g,need,_,obs,run⟩ := OpenArrow.linked ready rfl answer (.reference reference) (liveWord z) 0
  have loc : papWorld.At 128 (shared 0) := by simp [World.At,papWorld,shared,papBlock]
  have valid : noRoots.Valid papWorld := ⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩
  have args : Enter (ValRel (atModule m) (need+2)) x.callbackSpec.params
      [papVal] [128] noRoots papWorld := by
    refine ⟨heap,valid,.cons (identityAt row loc wordFn _) .nil,?_,fun _ => Nat.zero_le _⟩
    simp only [callbackSpec,boundary,charge,List.zip_cons_cons,List.zip_nil_left,List.foldr_cons,
      List.foldr_nil,OpenCallback.free heap loc,↓reduceIte]
    rfl
  have rest : OpenArrow.Inputs (atModule m) noRoots papWorld higher
      [papVal,.scalar z] [128,z] .word64 := by
    refine .cons ?_ (.word .nil z)
    intro U path
    have atU := path.summary.2.2.2.2.frame _ _ loc (.shared loc (i := 0) rfl)
    exact ⟨OpenCallback.free path.summary.2.2.1 atU _,identityAt row atU .word64⟩
  obtain ⟨u,U,snaps,V,y,ev,_,ds,res⟩ := run args rest
  have eq : g = .scalar z := by
    cases obs with
    | reference h => cases h; rfl
  have same := Perceus.PureVal.scalar.inj (eq.symm.trans ((word_iff ..).mp res.value))
  subst y
  rw [show x.callbackSpec.abi.slot = m.entryFunc from root.symm] at ev
  cases ds with
  | cons h tail =>
    cases tail with
    | cons f done =>
      cases done
      obtain ⟨k,a,second⟩ := h.closed (m := m) rfl
      obtain ⟨n,b,third⟩ := f.closed (m := m) rfl
      exact ⟨u,U.views,_,_,a,b,k,n,_,snaps,ev,second,third⟩

/-- No step bounds, heap assumptions or dispatcher hypotheses escape
the checked link. The first application receives a function, the second
a raw word. Each receives the heap returned by its predecessor. -/
def CallbackRun (m : SinterModule) :=
  ∀ z : UInt64, ∃ u us vs v a b k n last snaps,
    evalModule 2 m [128] papWorld.views = some (.returned u us snaps) ∧
    evalModule k {m with entryFunc := 0} [u,128] us = some (.returned v vs a) ∧
    evalModule n {m with entryFunc := 0} [v,z] vs = some (.returned z last b)

theorem Export.substitution (x : Export src entry) {c : OpenComponent}
    (join : linkComponents (x.relocated higher).component (provider .word64).component = .ok c)
    (close : closeComponent c = .ok m) : checkModuleWf m = true ∧ CallbackRun m := by
  obtain ⟨eq,_,_,_,_⟩ := link_sound join
  subst c
  have row := (body_at (seal_sound close).2.2 projectABI identityCode (.tail _ (.head _))).1
  have left : Verified lang (x.relocated higher) := Open.verified lang higher _ 1 _ x.checked
  have wire : Resolved (x.relocated higher) (provider .word64) := by
    intro s hs
    cases hs
  obtain ⟨wf,root,_,exports⟩ :=
    open_world_link_sound left (projectVerified lang .word64) wire join close
  exact ⟨wf,Export.callback (x := x) row root (exports _ (.head _))⟩

def Export.withDispatcher (x : Export src entry) :
    Option {m // checkModuleWf m = true ∧ CallbackRun m} :=
  match hj : linkComponents (x.relocated higher).component (provider .word64).component with
  | .error _ => none
  | .ok c =>
    match hc : closeComponent c with
    | .error _ => none
    | .ok m => some ⟨m,x.substitution hj hc⟩

end Sinter.Assurance.Project.Open
