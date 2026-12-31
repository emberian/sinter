/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Link
import Sinter.Assurance.Arm64Source
import Sinter.Assurance.OleanCallback

/-! Execute the caller produced by the open-component linker, with the
actual optimized projection in the provider slot. The linked source
contract supplies the reply and execution for every input word. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Cert Sinter.Backend Native.ArmLoader
namespace Project.Open
open LogicalRelation

variable {src : Source} {entry : Frontend.KName}

structure ArmClient (x : Export src entry) where
  ir : SinterModule
  code : ByteArray
  witness : Arm64.Arm64ModWitness
  checked : checkModuleWf ir = true
  root : ir.entryFunc = 0
  linked : Linked (OpenCallback.atModule ir) ir (x.clientSpec .word64)
  emitted : Arm64.emitModuleArm64 ir = some (code,witness)
  valid : validateLink ir code witness = true

def Export.armClient (x : Export src entry) : Option (ArmClient x) := do
  let ⟨m,h⟩ ← x.linkedClient .word64
  match emitted : Arm64.emitModuleArm64 m with
  | none => none
  | some (code,w) =>
    if ok : validateLink m code w = true then
      let proof := h OpenCallback.lang
      return ⟨m,code,w,proof.1,proof.2.1,proof.2.2,emitted,ok⟩
    else none

/-- The observation of a raw word determines the machine result, even
when the bit pattern is an address of a live heap object. -/
theorem ArmClient.run {x : Export src entry} (c : ArmClient x) (v : UInt64)
    {W : World} (heap : HeapOK W) {origin img reserve}
    (map : AMapping c.code (offset c.witness c.ir.entryFunc) origin img)
    (place : ∃ table sp, Placement.arm64 origin img c.code [v] W.views reserve table sp)
    (room : 64 ≤ reserve) :
    ∃ U sn s, HeapOK U ∧ Preserves ⟨W.owners,empty,0⟩ W U ∧
      evalModule 3 c.ir [v] W.views = some (.returned v U.views sn) ∧
      Placement.arm64 origin img c.code [v] W.views reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img c.code (offset c.witness c.ir.entryFunc) [v] W.views
        (.returned v U.views sn) s := by
  let F : Frame := ⟨W.owners,empty,0⟩
  have args : Enter (ValRel (OpenCallback.atModule c.ir) (0+3))
      (x.clientSpec .word64).params [.scalar v] [v] F W := by
    refine ⟨heap,⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩,
      .cons ((word_iff ..).mpr rfl) .nil,?_,fun _ => Nat.zero_le _⟩
    funext a
    simp [F,plus,charge,ticket,Ty.raw,empty,Export.clientSpec,boundary]
  obtain ⟨_,U,out,_,_,ev,answer,safe,protectedRoots,_⟩ := c.linked.execution 3 0 _ _ _ _ args
  rw [show (x.clientSpec .word64).abi.slot = c.ir.entryFunc from c.root.symm] at ev
  change Answer _ .word64 _ _ _ (some (.scalar v)) out at answer
  cases out with
  | none => contradiction
  | some o =>
    cases o with
    | next | trapped => contradiction
    | returned y ar sn =>
      obtain ⟨mem,_,tt⟩ := answer
      subst ar
      have eq := observe_word tt
      subst y
      obtain ⟨s,p,run⟩ := validateLink_sound c.emitted c.valid map heap.spatial place room ev
      exact ⟨U,sn,s,safe,protectedRoots,ev,p,run⟩

open Lowering.Boxed in
/-- Discharge the placement and separation conditions on the formatted
heap. The image and text intervals coincide for a raw invocation. -/
theorem ArmClient.raw {x : Export src entry} (c : ArmClient x) (v : UInt64)
    (size : c.code.size ≤ 2^30) :
    ∃ U sn s, HeapOK U ∧ Preserves ⟨world.owners,empty,0⟩ world U ∧
      evalModule 3 c.ir [v] world.views = some (.returned v U.views sn) ∧
      Placement.arm64 aBase c.code c.code [v] world.views 4096 (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom aBase c.code c.code (offset c.witness c.ir.entryFunc) [v] world.views
        (.returned v U.views sn) s := by
  let b := {x.pkg.files with aCode := c.code}
  have fits : Identity.fits b :=
    ⟨x.pkg.room.1,x.pkg.room.2.1,x.pkg.room.2.2.1,size⟩
  obtain ⟨table,sp,align,room,sep⟩ := (Identity.ready fits 0).2
  apply c.run v world_ok.1 .raw _ (by decide)
  exact ⟨table,sp,align,room,sep.code,sep.code,sep.descriptors,sep.window,
    sep.codeTable,sep.codeStack,sep.codeTable,sep.codeStack,sep.tableStack⟩

end Project.Open

namespace Native.ArmLoader
open LogicalRelation

/-- An observed tail transfer and a plain relay jump backwards through
the image. Both use exactly the same stack window. -/
def backwards : SinterModule :=
  { funcs := #[
      SinterFunc.ofSlots "project" 1 .i64 #[.i64,.tok] #[⟨0,2,0,1,1⟩]
        #[.observePt 100 1,.ret .i64 0 1] #[0],
      forwardBody "relay" 0,
      SinterFunc.ofSlots "client" 1 .i64 #[.i64,.tok] #[⟨0,2,0,1,1⟩]
        #[.observePt 100 1,.tailCall 1 1 1 1] #[0,0]],entryFunc := 2 }

def certified (m : SinterModule) : Bool :=
  checkModuleWf m && (Arm64.emitModuleArm64 m).any fun (code,w) => validateLink m code w

theorem certified_iff {m : SinterModule} :
    certified m = true ↔ checkModuleWf m = true ∧
    ∃ code w, Arm64.emitModuleArm64 m = some (code,w) ∧ validateLink m code w = true := by
  simp only [certified,Bool.and_eq_true,Option.any_eq_true,Prod.exists]

theorem tail_checked : certified backwards = true ∧ certified Examples.loop = true := by
  decide +kernel

theorem certified_link {m : SinterModule} {code w}
    (cert : certified m = true) (em : Arm64.emitModuleArm64 m = some (code,w)) :
    validateLink m code w = true := by
  obtain ⟨_,_,emit,valid⟩ := (certified_iff.mp cert).2
  rw [em] at emit
  cases emit
  exact valid

def history (x : UInt64) : List ObserveSnap :=
  [⟨100,2,0,0,#[x,0]⟩,⟨100,0,0,0,#[x,0]⟩]

theorem backwards_execution (x : UInt64) {code w origin img vs reserve}
    (em : Arm64.emitModuleArm64 backwards = some (code,w))
    (map : AMapping code (offset w backwards.entryFunc) origin img)
    (iso : Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code [x] vs reserve table sp)
    (room : 64 ≤ reserve) :
    evalModule 5 backwards [x] vs = some (.returned x vs (history x)) ∧
    ∃ s, Placement.arm64 origin img code [x] vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code (offset w backwards.entryFunc) [x] vs
        (.returned x vs (history x)) s := by
  have ev : evalModule 5 backwards [x] vs = some (.returned x vs (history x)) := by witness_refl
  exact ⟨ev,validateLink_sound em (certified_link tail_checked.1 em) map iso place room ev⟩

/-- Retain the original wrapper, its stack effects and the observation
of every iteration of the callee. -/
theorem forwarded_loop (x : UInt64) {code w origin img vs reserve}
    (em : Arm64.emitModuleArm64 Examples.loop = some (code,w))
    (map : AMapping code (offset w Examples.loop.entryFunc) origin img)
    (iso : Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code [x] vs reserve table sp)
    (room : 64 ≤ reserve) :
    ∃ sn, evalModule (4*x.toNat+5) Examples.loop [x] vs = some (.returned 0 vs sn) ∧
    ∃ s, Placement.arm64 origin img code [x] vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code (offset w Examples.loop.entryFunc) [x] vs
        (.returned 0 vs sn) s := by
  obtain ⟨sn,ev⟩ := Examples.loop_eval x vs
  exact ⟨sn,ev,validateLink_sound em (certified_link tail_checked.2 em) map iso place room ev⟩

/-- Change, in order, the saved register, restored register, branch
displacement and the first instruction of the callee. -/
theorem link_mutations :
    ((Arm64.emitModuleArm64 Examples.loop).any fun (code,w) =>
      [4,16,24,28].all fun i => !validateLink Examples.loop (code.set! i (code[i]! ^^^ 1)) w)
      = true := by decide +kernel

end Native.ArmLoader
end Sinter.Assurance
