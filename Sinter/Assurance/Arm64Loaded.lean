/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeLoad
import Sinter.Assurance.NativeFrame

/-! Construct the AArch64 entry at its mapped PC, for the caller's own
table and stack placement. The instruction map and the byte memory have
different interfaces in Arm.Exec. Both are filled here. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Sinter.Assurance.Native.ArmLoader
open Sinter.Ir Sinter.Cert

def program (code : ByteArray) : Program :=
  (List.range ((code.size+3)/4)).map fun i =>
    (BitVec.ofNat 64 (aBase+4*i),(Slab.baReadU32LE code (4*i)).toBitVec)

theorem fetch {code : ByteArray} {s : ArmState} (prog : s.program = program code)
    (room : aBase + code.size ≤ 2^64) (i : Nat) (inside : 4*i < code.size) :
    fetch_inst (BitVec.ofNat 64 (aBase+4*i)) s =
      some (Slab.baReadU32LE code (4*i)).toBitVec := by
  unfold fetch_inst
  rw [prog,program,List.range_eq_range']
  suffices ∀ (start len : Nat), start ≤ i → i < start + len →
      Map.find? ((List.range' start len).map fun j =>
        (BitVec.ofNat 64 (aBase+4*j),(Slab.baReadU32LE code (4*j)).toBitVec))
        (BitVec.ofNat 64 (aBase+4*i)) = some (Slab.baReadU32LE code (4*i)).toBitVec from
    this 0 _ (Nat.zero_le _) (by omega)
  intro start len
  induction len generalizing start with
  | zero => intros; omega
  | succ len ih =>
    intro lo hi
    rw [List.range'_succ,List.map_cons]
    unfold Map.find?
    by_cases eq : start = i
    · subst start; simp
    have ne : BitVec.ofNat 64 (aBase+4*start) ≠ BitVec.ofNat 64 (aBase+4*i) := by
      rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ite_eq_right ne]
    exact ih (start+1) (by omega) (by omega)

private theorem pack (s : ArmState) (a v : Address)
    (h : ∀ i < 8, s.mem (a + BitVec.ofNat 64 i) = (v >>> (8*i)).setWidth 8) :
    read_mem_bytes 8 a s = v := by
  change s.mem.read_bytes 8 a = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Memory.getLsbD_read_bytes (by decide)]
  rw [h _ (by omega)]
  simp [hi,BitVec.getLsbD_ushiftRight,
    show i % 8 < 8 by omega,show 8*(i/8) + i%8 = i by omega]

theorem loadWord {B : Buffer} {s : ArmState} (mem : s.mem = B.read) :
    B.WordLoad (fun a => read_mem_bytes 8 a s) := by
  intro base words j fit data
  apply pack
  intro i hi
  rw [mem,Buffer.read,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  repeat' rw [Nat.mod_eq_of_lt (by omega)]
  rw [data i hi,Buffer.lane,show (8*j+i)/8 = j by omega,show (8*j+i)%8 = i by omega]

structure Layout where
  origin : Nat
  img : ByteArray
  code : ByteArray
  entry : Nat
  args : AbiWords
  vs : Arenas
  reserve : Nat
  table : Address
  sp : Address

namespace Layout
variable (L : Layout)

def Placed := Placement.arm64 L.origin L.img L.code L.args L.vs L.reserve L.table L.sp

def buffer : Buffer := ⟨L.origin,L.img,L.vs,L.reserve,L.table,L.sp,L.args.length - 7,
  fun j => (L.args[j+7]?.getD 0).toBitVec⟩

private def gprs (r : BitVec 5) : Address :=
  if r = 0 then L.table else if r = 31 then L.sp else if r = 30 then 0x100
  else if r.toNat ≤ 7 then (L.args[r.toNat-1]?.getD 0).toBitVec else 0

def state : ArmState :=
  ⟨L.gprs,fun _ => 0,BitVec.ofNat 64 (aBase+L.entry),PState.zero,L.buffer.read,program L.code,.None⟩

theorem ok : read_err L.state = .None := by with_unfolding_all rfl

theorem loaded (placed : L.Placed) (iso : LogicalRelation.Isolated L.vs)
    (pc : aBase + L.entry < 2^64) :
    Placement.arm64 L.origin L.img L.code L.args L.vs L.reserve
      (read_gpr 64 0 L.state) (read_gpr 64 31 L.state) ∧
    AEntry L.origin L.img L.code L.entry L.args L.vs L.state := by
  have h : L.buffer.Placed := ⟨placed.2.1,_,placed.2.2⟩
  have word := loadWord (B := L.buffer) (s := L.state) rfl
  have reg (r) : read_gpr 64 r L.state = L.gprs r := by with_unfolding_all rfl
  have pos : read_pc L.state = BitVec.ofNat 64 (aBase + L.entry) := by with_unfolding_all rfl
  have bytes : ARead L.state = L.buffer.read := by with_unfolding_all rfl
  rw [reg,reg]
  refine ⟨placed,?_,fetch rfl placed.2.2.code.1,?_,?_,?_,?_,?_,?_⟩
  · rw [bytes]; exact L.buffer.image h
  · rw [pos,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pc]
  · rw [pos,reg,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pc]
    have : 256 < aBase := by decide
    change aBase + L.entry ≠ 256
    omega
  · rw [bytes]; exact L.buffer.contents h iso
  · rw [reg]; exact L.buffer.tableAt word h
  · rw [reg]; exact placed.1
  · intro i a atI
    rw [reg,reg]
    split
    next lt =>
      have idx : (BitVec.ofNat 5 (i+1)).toNat = i+1 := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      unfold gprs
      simp only [← BitVec.toNat_inj,idx]
      simp [show i+1 ≠ 31 by omega,show i+1 ≠ 30 by omega,show i+1 ≤ 7 by omega,atI]
    next late =>
      have lt := (List.getElem?_eq_some_iff.mp atI).choose
      have w := L.buffer.stackWord word h (i-7) (by change i-7 < L.args.length - 7; omega)
      change read_mem_bytes 8 (L.sp + BitVec.ofNat 64 (8*(i-7))) L.state =
        (L.args[i-7+7]?.getD 0).toBitVec at w
      rw [show i-7+7 = i by omega,atI] at w
      exact w

end Layout
end Sinter.Assurance.Native.ArmLoader
