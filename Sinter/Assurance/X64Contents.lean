/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Arena

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Arena
open Sinter.Ir.Slab

/-- Byte equality also covers unaligned and partially overlapping accesses
    and the guard tail after the last masked offset. -/
structure Contents (mem : ZellicX86.Memory) (v : ArenaView) : Prop where
  wf : v.wf = true
  bound : v.basePtr.toNat + v.bytes.size ≤ 2^64
  get : ∀ i, i < v.bytes.size →
    mem.readByte (Addr.add v.basePtr.toBitVec i) = (v.bytes.get! i).toBitVec

private theorem byteAt (b : ByteArray) (off i : Nat) (limit : off + 8 ≤ b.size)
    (small : i < 8) :
    ((baReadU64LE b off).toBitVec >>> (8*i)).setWidth 8 = (b.get! (off+i)).toBitVec := by
  simp only [baReadU64LE,baReadU32LE,limit,show off+4 ≤ b.size by omega,↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,UInt8.toBitVec_toUInt32,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,hj,decide_true,Bool.true_and]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := omega) [BitVec.getLsbD_or,BitVec.getLsbD_setWidth,Nat.add_assoc,
      Nat.sub_sub,decide_eq_true,decide_eq_false,hj]

variable {mem : ZellicX86.Memory} {v : ArenaView} {s : State}

theorem Contents.read (c : Contents mem v) (x : UInt64) (d : UInt32) (z : Bool) :
    word mem (maskedAddress v x d) = (v.readMasked .w64 z x d).toBitVec := by
  have fits : v.maskedOff x d + 8 ≤ v.bytes.size := v.maskedOff_in_bounds c.wf x d .w64
  suffices readBytes mem (maskedAddress v x d) 8 =
      toBytesLE (baReadU64LE v.bytes (v.maskedOff x d)).toBitVec 8 by
    rw [word,this]
    exact Scalar.packedX_eq _
  apply List.ext_getElem
  · simp [readBytes,byteAddrs,toBytesLE]
  intro i hi hj
  have lt : i < 8 := by simpa [toBytesLE] using hj
  simp only [readBytes,byteAddrs,toBytesLE,List.getElem_map,List.getElem_range,
    maskedAddress,addr_add_add]
  rw [c.get _ (by omega),byteAt _ _ _ fits lt]

theorem Contents.write (c : Contents s.proc.mm.mem v) (x : UInt64) (d : UInt32) (y : UInt64)
    (priv : Private s.proc.mm.mem) (perm : Access8 s (maskedAddress v x d) .write) :
    Contents (writeBytes s.proc.mm.mem (maskedAddress v x d) (toBytesLE y.toBitVec 8))
      (v.writeMasked .w64 x d y) := by
  let off := v.maskedOff x d
  have fits : off + 8 ≤ v.bytes.size := v.maskedOff_in_bounds c.wf x d .w64
  have lim := c.bound
  have size : (v.writeMasked .w64 x d y).bytes.size = v.bytes.size := baWriteU64LE_size ..
  refine ⟨v.writeMasked_preserves_wf c.wf ..,by rw [size]; exact lim,?_⟩
  intro i hi
  rw [size] at hi
  change (writeBytes _ (Addr.add v.basePtr.toBitVec off) _).readByte (Addr.add v.basePtr.toBitVec i) =
    ((baWriteU64LE v.bytes off y).get! i).toBitVec
  by_cases outside : i < off ∨ off + 8 ≤ i
  · rw [baWriteU64LE_get!_out _ _ _ _ outside,untouched priv,c.get i hi]
    intro j hj eq
    simp only [toBytesLE,List.length_map,List.length_range] at hj
    rw [addr_add_add] at eq
    have clash := congrArg BitVec.toNat eq
    simp only [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat,UInt64.toNat_toBitVec] at clash
    omega
  · obtain ⟨j,lt,rfl⟩ : ∃ j, j < 8 ∧ i = off+j := ⟨i-off,by omega,by omega⟩
    have page : (s.proc.mm.mem.map (pageOf ((Addr.add v.basePtr.toBitVec off).add j))).isSome := by
      have acc := (perm j lt).2
      rw [priv.check] at acc
      change (s.proc.mm.mem.map (pageOf ((maskedAddress v x d).add j))).isSome = true
      cases hm : s.proc.mm.mem.map (pageOf ((maskedAddress v x d).add j)) with
      | some => rfl
      | none => rw [hm] at acc; contradiction
    rw [← addr_add_add,written priv _ _ j (by simpa [toBytesLE] using lt) (by
      simp only [toBytesLE,List.length_map,List.length_range,Addr.add,BitVec.toNat_add,
        BitVec.toNat_ofNat,UInt64.toNat_toBitVec]
      omega) page]
    simp only [toBytesLE,List.getElem_map,List.getElem_range]
    rw [← byteAt _ _ _ (by rw [baWriteU64LE_size]; exact fits) lt,
      baReadU64LE_write_self _ _ _ fits]

end Arena
end Sinter.Assurance
