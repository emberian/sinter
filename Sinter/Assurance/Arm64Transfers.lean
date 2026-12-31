/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ModuleEntry

/-! Execute complete body encodings, including the address calculation.
    The whole-image proofs for both readers are in Arm64Entry. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Assurance.Examples
open Sinter.Ir Sinter.Backend Sinter.Cert

private def homes : AllocPlan := ⟨3,0,0,0,#[.physGpr 1,.erased,.physGpr 2],[]⟩

private def execute (e : Encoding) (s : ArmState) :=
  let code : ByteArray := ⟨e.view.toArray⟩
  run (e.length / 4) (set_program s (Scalar.armImage code))

/-- The exact zero-offset X16 load. X2 selects a nonzero offset and X16
    must survive. Fetch both words out of the emitted byte array. -/
theorem indexed_heap_word :
    let load := SinterSlot.sliceLoad .w64 true 2 0 0 1 0
    (Arm64.heapBodySlot? sampleValidFunc homes #[] 0 load).any (fun e =>
      let s := write_gpr 64 16 0x8000 <| write_gpr 64 2 8 <|
        write_mem_bytes 8 0x8008 0x8877665544332211 ArmState.default
      let t := execute e s
      decide (e.length = 8 ∧ read_err t = .None ∧ read_pc t = 8 ∧
        read_gpr 64 3 t = 0x8877665544332211 ∧ read_gpr 64 16 t = 0x8000)) = true := by
  dsimp only
  decide +kernel

/-- The retain fast paths branch over the update to the result move.
    Starting from a spill forces X13 to keep the original argument while
    X15 addresses the header. Check the full header, including its tag. -/
private def retain (arg before after : BitVec 64) (steps : Nat) : Bool :=
  let p : AllocPlan := ⟨2,0,1,0,#[.spill 0,.physGpr 1],[]⟩
  let e := Arm64.retainWord p 0 1
  let s := write_gpr 64 16 0x8000 <| write_gpr 64 29 0x4000 <|
    write_mem_bytes 8 0x4040 arg <| write_mem_bytes 8 0x8080 before ArmState.default
  let t := run steps (set_program s (Scalar.armImage ⟨e.view.toArray⟩))
  decide (read_err t = .None ∧ read_pc t = BitVec.ofNat 64 e.length ∧
    read_gpr 64 2 t = arg ∧ read_mem_bytes 8 0x8080 t = after)

theorem retain_paths :
    retain 129 4 4 4 && retain 64 4 4 6 && retain 128 0 0 9 &&
      retain 128 0xab00000000000004 0xab00000000000005 13 = true := by
  decide +kernel

/-- Masked index 17 wraps to byte one. Each narrow signed load sees a
    negative value, and stores are checked with guard bytes on both sides. -/
private def access (w : MemWidth) (zext store : Bool) : Bool :=
  let val : UInt64 := 0x87654321feddccbb
  let v : ArenaView := ⟨0x8000,15,16,⟨(0x55 :: List.replicate 31 0x81).toArray⟩⟩
  let slot := if store then SinterSlot.sliceStore w 3 0 0 2 1 0
    else .sliceLoad w zext 2 0 0 1 0
  (Arm64.emitBodySlot? sampleValidFunc homes #[] 0 slot).any fun e =>
    let s := write_gpr 64 19 0x4000 <| write_gpr 64 2 17 <| write_gpr 64 3 val.toBitVec <|
      write_mem_bytes 8 0x4000 0x8000 <| write_mem_bytes 8 0x4008 15 <|
      write_mem_bytes 8 0x8000 0x8181818181818155 <|
      write_mem_bytes 8 0x8008 0x8181818181818181 ArmState.default
    let t := execute e s
    let after := if store then v.writeMasked w 17 0 val else v
    decide (read_err t = .None ∧ read_pc t = BitVec.ofNat 64 e.length ∧
      read_gpr 64 3 t = (if store then val else v.readMasked w zext 17 0).toBitVec ∧
      read_mem_bytes 8 0x8000 t = (Slab.baReadU64LE after.bytes 0).toBitVec ∧
      read_mem_bytes 8 0x8008 t = (Slab.baReadU64LE after.bytes 8).toBitVec)

theorem masked_widths :
    [MemWidth.w8,.w16,.w32,.w64].all (fun w =>
      access w true false && access w false false && access w false true) = true := by
  decide +kernel

/-- A Q transfer uses the SIMD register bank. Check both halves. -/
theorem vector_transfer :
    let p : AllocPlan := ⟨2,1,0,0,#[.physGpr 1,.erased,.physSimd 0],[]⟩
    let load := Arm64.emitBodySlot? sampleValidFunc p #[] 0 (.sliceLoad .w128 true 2 0 0 1 0)
    let store := Arm64.emitBodySlot? sampleValidFunc p #[] 0 (.sliceStore .w128 3 0 0 2 1 0)
    load.any (fun l => store.any fun st =>
      let v := 0xffeeddccbbaa99887766554433221100#128
      let s := write_gpr 64 19 0x4000 <| write_mem_bytes 8 0x4000 0x8000 <|
        write_mem_bytes 8 0x4008 31 <| write_mem_bytes 16 0x8000 v ArmState.default
      let u := execute l s
      let t := execute st (write_pc 0 (write_gpr 64 2 16 u))
      decide (read_err u = .None ∧ read_sfp 128 0 u = v ∧
        read_err t = .None ∧ read_mem_bytes 16 0x8010 t = v)) = true := by
  dsimp only
  decide +kernel

private def comparison (cc : CmpCond) (is32 : Bool) (x y : UInt64) : Bool :=
  let sl := SinterSlot.cmp cc is32 0 0 2
  (Arm64.emitBodySlot? sampleValidFunc homes #[] 0 sl).any fun e =>
    let s := write_gpr 64 2 x.toBitVec <| write_gpr 64 3 y.toBitVec ArmState.default
    let t := execute e s
    decide (e.length = 12 ∧ read_err t = .None ∧ read_pc t = 12 ∧
      read_gpr 64 2 t = (evalCmp cc is32 x y).toBitVec ∧ read_gpr 64 3 t = y.toBitVec)

/-- Destination aliases the left input. Equal, signed and unsigned cases
    exercise every condition at both widths, including truncation. -/
theorem all_comparisons :
    [CmpCond.eq,.ne,.ult,.ule,.ugt,.uge,.slt,.sle,.sgt,.sge].all (fun cc =>
      [true,false].all fun w =>
        comparison cc w 7 7 && comparison cc w 0xffffffffffffffff 1 &&
        comparison cc w 0 0x100000000) = true := by
  decide +kernel

end Sinter.Assurance.Examples
