-- SPDX-License-Identifier: AGPL-3.0-only
import LeanSpv.Verify.ViewLiteral
import LeanSpv.Emit.Kernel

/-! Rebuild the two binaries before elaboration (see check-atomic.sh).
Only the input words are quoted. Parsing, validation and lifting are checked
by the kernel. The separate AtomicAllocation proof covers variable requests
in the Vulkan model under the stated event correspondence. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Sinter.Ui.AtomicShaders
open LeanSpv LeanSpv.Core LeanSpv.Simt LeanSpv.Verify LeanSpv.Lift

local elab "spirv_words " path:str : term => do
  let bytes ← IO.FS.readBinFile path.getString
  unless bytes.size % 4 == 0 do throwError "partial SPIR-V word"
  let n := bytes.size / 4
  let mut lines := #[]
  for i in [:((n + 13) / 14)] do
    let mut line := 0
    for j in [:14] do
      let mut word := 0
      for b in [:4] do
        let k := 4 * (14*i+j) + b
        if h : k < bytes.size then word := word + (bytes[k]'h).toNat * 256^b
      line := line * 2^32 + word
    lines := lines.push line
  return Lean.mkApp2 (Lean.mkConst ``ofLines) (Lean.toExpr n) (Lean.toExpr lines.toList)

def rmws (e : Entry) : List (RmwOp × Access) :=
  e.prog.blocks.flatMap fun b => b.body.filterMap fun
    | .atomicRmw _ _ op _ a => some (op,a)
    | _ => none

def abi (alloc : Bool) (k : LiftedKernel) : Bool :=
  decide (k.localSize = (64,1,1)) &&
  decide (k.buffers.length = 4) &&
  k.buffers.any (fun b => decide (b.sc = .pushConstant)) &&
  [0,1,2].all (fun i => k.buffers.any fun b =>
    decide (b.sc = .storageBuffer ∧ b.set = 0 ∧ b.binding = i ∧ b.cell = .u32)) &&
  decide (rmws k.entry = if alloc then
    [(.iAdd, { atomic := true, scope := .device, sem := .none })] else [])

theorem opcode :
    Emit.EmitM.rmwCode .iAdd = Grammar.Opcode.OpAtomicIAdd ∧
    (∀ old inc : UInt32, RmwOp.iAdd.eval old.toBitVec inc.toBitVec = (old+inc).toBitVec) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- An enabled allocator instruction returns the pre-increment word
and emits a single four-byte RMW in either SIMT memory mode. -/
theorem counter_step (mode : MemMode) (rv : Oracle) (th : Thread) (mem out : Mem)
    (r p x : Core.Id) (old inc : BitVec 32)
    (hp : th.getS p = .ok (.ptr ⟨.storageBuffer,2,0,.u32⟩))
    (hx : th.getS x = .ok (.u32 inc))
    (hr : loadCell mode rv th mem ⟨.storageBuffer,2,0,.u32⟩ = .ok (old.setWidth 64))
    (hw : storeCell th mem ⟨.storageBuffer,2,0,.u32⟩ ((old+inc).setWidth 64) =
      .ok (th.priv,out)) :
    let acc : Access := { atomic := true, scope := .device, sem := .none }
    execInstr mode rv th mem (.atomicRmw r p .iAdd x acc) =
      .ok (th.def_ r (.scalar (.u32 old)), out,
        [(.rmw ⟨.storageBuffer,2,0⟩ 4 ⟨old.setWidth 64⟩ ⟨(old+inc).setWidth 64⟩,acc)]) := by
  simp only [execInstr, hp, hx, Scalar.asPtr, Scalar.toCell, Res.ok_bind, ↓reduceIte, hr,
    ElemTy.bits, RmwOp.eval, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.setWidth_eq, Scalar.ofCell]
  erw [hw] <;> rfl

#leanspv_verify_axioms counter_step

private theorem verified {words : Array UInt32} {v : Binary.ModuleView} {a : Bool}
    (h : ViewOf words v) (hc : Checked v) (hl : liftsTo (abi a) v = true) :
    ∃ k : LiftedKernel, CompilesTo words k.entry ∧ abi a k = true := by
  obtain ⟨k, hk, ok⟩ := liftsTo_ok hl
  obtain ⟨m, hm⟩ := compile_of_view h hc hk
  exact ⟨k,⟨_,compile_ok hm,rfl⟩,ok⟩

namespace CountAlloc
def words : Array UInt32 := spirv_words "shaders/sinter_tile_bin_count_alloc.spv"
embed_view view words

theorem checked : Checked view where
  ids := by decide +kernel
  blocks := by decide +kernel
  caps := by decide +kernel
  entries := by decide +kernel
  structured := by decide +kernel
  typed := by decide +kernel
  interface := by decide +kernel

theorem binary : ∃ k : LiftedKernel, CompilesTo words k.entry ∧ abi true k = true :=
  verified view_eq checked (by decide +kernel)

#leanspv_verify_axioms binary
end CountAlloc

namespace Fine
def words : Array UInt32 := spirv_words "shaders/sinter_tile_fine_raster.spv"
embed_view view words

theorem checked : Checked view where
  ids := by decide +kernel
  blocks := by decide +kernel
  caps := by decide +kernel
  entries := by decide +kernel
  structured := by decide +kernel
  typed := by decide +kernel
  interface := by decide +kernel

theorem binary : ∃ k : LiftedKernel, CompilesTo words k.entry ∧ abi false k = true :=
  verified view_eq checked (by decide +kernel)

#leanspv_verify_axioms binary
end Fine
end Sinter.Ui.AtomicShaders
