/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeEdges
import Sinter.Assurance.Arm64Source

/-! Exercise the public ARM execution contract at its mapped address.
    The count wrapper tail-transfers to the recursive procedure, which
    calls once and then resumes to add one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Assurance.Native.Example
open Sinter.Ir Sinter.Cert Sinter.Backend

private def text := Examples.code Examples.count

private def start : ArmState :=
  let prog := (List.range (text.size / 4)).map fun i =>
    (BitVec.ofNat 64 (aBase + 4*i), (Slab.baReadU32LE text (4*i)).toBitVec)
  let s := write_pc (BitVec.ofNat 64 aBase) <| write_gpr 64 1 1 <|
    write_gpr 64 31 armStackTop <| write_gpr 64 30 0x100 <|
      set_program ArmState.default prog
  { s with mem := fun a => if aBase ≤ a.toNat then (text[a.toNat - aBase]?.getD 0).toBitVec else 0 }

private theorem entry : AEntry aBase text text 0 [1] #[] start := by
  have size : text.size = 108 := by decide +kernel
  refine ⟨?_,?_,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,?_⟩
  · intro i b h
    have lt := (getElem?_eq_some_iff.mp h).1
    with_unfolding_all change (if aBase ≤ (BitVec.ofNat 64 (aBase+i)).toNat then
      (text[(BitVec.ofNat 64 (aBase+i)).toNat - aBase]?.getD 0).toBitVec else 0) = _
    have lim : aBase + 108 < 2^64 := by decide
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,h]
    rfl
  · have all : ∀ i : Fin 27, fetch_inst (BitVec.ofNat 64 (aBase + 4*i.val)) start =
        some (Slab.baReadU32LE text (4*i.val)).toBitVec := by decide +kernel
    exact fun i hi => all ⟨i,by omega⟩
  · intro i v h; simp at h
  · intro i v h; simp at h
  · rintro (_|i) a h
    · cases h; decide +kernel
    · simp at h

/-- Each item describes an instruction's complete memory effect. -/
private inductive Effect where
  | same
  | save (reg : BitVec 5) (addr : Address)

private def Effect.check (s : ArmState) : Effect → Prop
  | .same => (stepi s).mem = s.mem
  | .save r a => (stepi s).mem = s.mem.write_bytes 8 a (G s r) ∧
      arm.sp s ≤ a ∧ a.toNat + 8 ≤ armStackTop.toNat

private def Checks (s : ArmState) : List Effect → Prop
  | [] => read_err s = .None
  | e :: es => read_err s = .None ∧ e.check s ∧ Checks (stepi s) es

private theorem path {s : ArmState} {es : List Effect} (h : Checks s es) :
    Path arm #[] armStackTop s (_root_.run es.length s) := by
  induction es generalizing s with
  | nil => exact .stop h
  | cons e es ih =>
    obtain ⟨ok,action,tail⟩ := h
    rw [List.length_cons,Nat.add_comm,run_plus]
    refine .cons ok (t := stepi s) rfl ?_ (ih tail)
    cases e with
    | same => exact A.unchanged action
    | save r a => exact A.store action.1 action.2.1 action.2.2

private def trace : List Effect := [
  .same, .save 19 131024, .same, .same, .same, .same, .same,
  .same, .save 30 131016, .save 19 131024, .same, .same, .same, .same, .same,
  .same, .save 30 130952, .save 19 130960, .same, .same,
  .same, .same, .same, .same, .same,
  .same, .same, .same, .same, .same, .same, .same]

-- Share kernel reduction of the concrete step prefixes. Ordinary elaboration
-- repeatedly expands the decoder before it reaches the memory projection.
open Lean Meta Elab Tactic in
local elab "step_refl" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← getMainTarget).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

private theorem checked : Checks start trace := by
  simp only [trace,Checks,Effect.check]
  repeat' first | step_refl | apply And.intro | decide +kernel

private theorem returned : AExit start (_root_.run trace.length start) (.returned 1 #[] []) := by
  let t := _root_.run trace.length start
  have out : read_gpr 64 0 t = 1 ∧ read_pc t = read_gpr 64 30 start ∧
      read_gpr 64 31 t = read_gpr 64 31 start ∧
      (∀ i : Fin 11, G t (BitVec.ofNat 5 (19+i.val)) = G start (BitVec.ofNat 5 (19+i.val))) ∧
      (∀ i : Fin 8, read_sfp 64 (BitVec.ofNat 5 (8+i.val)) t =
        read_sfp 64 (BitVec.ofNat 5 (8+i.val)) start) := by
    unfold t
    decide +kernel
  obtain ⟨v,pc,sp,gpr,vec⟩ := out
  exact ⟨v,pc,sp,gpr,vec,fun i v h => by simp at h⟩

theorem count_execution :
    checkModuleWf Examples.count = true ∧
    evalModule 8 Examples.count [1] #[] = some (.returned 1 #[] []) ∧
    ∃ code w, Arm64.emitModuleArm64 Examples.count = some (code,w) ∧
      AExecution aBase code code w.funcs[Examples.count.entryFunc.toNat]!.entryOff
        [1] #[] (.returned 1 #[] []) := by
  obtain ⟨w,em,offset,_⟩ := Examples.count_emitted
  refine ⟨by decide +kernel,Examples.count_eval 1 #[],_,w,em,?_⟩
  rw [show Examples.count.entryFunc.toNat = 0 from rfl,offset]
  refine AExecution.of_path entry ?_ returned
  rw [show arm.sp start = armStackTop by decide +kernel]
  exact path checked

end Sinter.Assurance.Native.Example
