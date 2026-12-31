/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OpenCalls

/-! Stable-slot extensions of a module. An independent client can install
additional functions and foreign handlers. We transfer successful traces
including their heap transitions, caller frames, and observation logs. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.OpenArrow
open Sinter.Ir Sinter.Cert Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink

def Extends (m : SinterModule) (e : Environment) :=
  ∀ i : UInt16, ∀ h : i.toNat < m.funcs.size,
    e.code.funcs[i.toNat]? = some m.funcs[i.toNat] ∧ e.handlers i = none

variable {m : SinterModule} {e : Environment} {s : ExecState} {out : StepOutcome}
  {W U : World} {F : Frame} {k : Nat}

theorem Extends.refl (m : SinterModule) : Extends m (closedEnv m) :=
  fun i h => ⟨getElem?_pos m.funcs i.toNat h,rfl⟩

theorem Extends.append (m : SinterModule) (fs : Array SinterFunc) :
    Extends m (closedEnv {m with funcs := m.funcs ++ fs}) := by
  intro i h
  refine ⟨?_,rfl⟩
  have size : i.toNat < (m.funcs ++ fs).size := by rw [Array.size_append]; omega
  simp only [closedEnv,getElem?_pos (m.funcs ++ fs) i.toNat size,Array.getElem_append_left h]

theorem Extends.lookup (extendsCode : Extends m e) {i : UInt16} {f : SinterFunc}
    (h : m.funcs[i.toNat]? = some f) : e.code.funcs[i.toNat]? = some f := by
  obtain ⟨lt,rfl⟩ := getElem?_eq_some_iff.mp h
  exact (extendsCode i lt).1

theorem Extends.start (extendsCode : Extends m e) {i xs hi vs}
    (h : LogicalRelation.start (closedEnv m) i xs hi vs = some s) :
    LogicalRelation.start e i xs hi vs = some s := by
  unfold LogicalRelation.start at h ⊢
  cases row : m.funcs[i.toNat]? with
  | none => simp [closedEnv,row] at h
  | some f =>
    simp only [closedEnv,row] at h
    rw [extendsCode.lookup row]
    exact h

theorem Extends.tick (extendsCode : Extends m e) (st : (closedEnv m).tick s = some out) :
    e.tick s = some out ∧ current e s = current (closedEnv m) s := by
  change stepState m s = some out at st
  unfold stepState stepWith at st
  by_cases hf : s.funcId.toNat < m.funcs.size
  · obtain ⟨row,plain⟩ := extendsCode s.funcId hf
    obtain ⟨hf',eq⟩ := getElem?_eq_some_iff.mp row
    refine ⟨?_,by simp only [current,closedEnv,row,getElem?_pos m.funcs s.funcId.toNat hf]⟩
    unfold Environment.tick
    rw [plain]
    change stepState e.code s = some out
    unfold stepState stepWith
    by_cases hb : s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size
    · simp only [hf,hf',eq,hb,↓reduceDIte] at st ⊢
      cases slot : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat with
      | none => rw [slot] at st; contradiction
      | some op =>
        rw [slot] at st
        cases op <;> try exact st
        case call _ _ _ id _ _ _ | tailCall id _ _ _ =>
          by_cases hc : id.toNat < m.funcs.size
          · obtain ⟨hc',fk⟩ := getElem?_eq_some_iff.mp (extendsCode id hc).1
            simp only [hc,hc',fk,↓reduceDIte] at st ⊢
            exact st
          · simp [hc] at st
    · simp [hf,hb] at st
  · simp [hf] at st

theorem Extends.trace (extendsCode : Extends m e) {result}
    (run : Trace (closedEnv m) F k s W U result) : Trace e F k s W U result := by
  induction run with
  | timeout views ok valid => exact .timeout views ok valid
  | ret views ok valid h => exact .ret views ok valid (extendsCode.tick h).1
  | next views h allowed sync step _ ih =>
    obtain ⟨next,same⟩ := extendsCode.tick h
    exact .next views next (by rw [Allowed,same]; exact allowed)
      (by rw [Handshake,same]; exact sync) step ih

end Sinter.Assurance.OpenArrow
