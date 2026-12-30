/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86Bytes

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Sinter.Cert.Cfg.X
open Sinter.Ir Sinter.Backend Compositional ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

open ZellicX86.Decode

def displacement (i : UInt16) := Int32.ofInt (X64.spillDisp i)
def address (bp : Addr) (i : UInt16) := bp + (displacement i).toBitVec.signExtend 64
def word (mem : ZellicX86.Memory) (a : Addr) := ofBytesLE 64 (readBytes mem a 8)

def Access8 (s : State) (ea : Addr) (acc : Access) :=
  ∀ i, i < 8 → (ea.add i).canonical prof.feat.la57 = true ∧
    s.proc.mm.mem.check prof.feat s.cpu.pkru acc (ea.add i) = none

private theorem checkedBytes (s : State) (acc : Access) (addrs : List Addr)
    (valid : ∀ a ∈ addrs, a.canonical prof.feat.la57 = true ∧
      s.proc.mm.mem.check prof.feat s.cpu.pkru acc a = none) :
    addrs.any (fun a => !a.canonical prof.feat.la57) = false ∧
    faultingPages prof.feat s.cpu.pkru s.proc.mm.mem acc addrs = [] := by
  induction addrs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨can,perm⟩ := valid a (by simp)
    obtain ⟨all,faults⟩ := ih fun b hb => valid b (List.mem_cons_of_mem _ hb)
    simp [faultingPages,perm,can,all,faults]

theorem access (s : State) (ea : Addr) (acc : Access) (stack : Bool)
    (ac : s.cpu.rflags.ac = false) (perm : Access8 s ea acc) :
    checkAccess prof.feat s ⟨ea,stack⟩ acc 8 = Pure.pure none := by
  obtain ⟨can,safe⟩ := checkedBytes s acc (byteAddrs ea 8) (by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact perm i (List.mem_range.mp hi))
  simp [checkAccess,checkBytes,ac,can,safe]

variable {s : State}

theorem load (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (d : Reg) (i : UInt16) (perm : Access8 s (address s.cpu.gpr.rbp i) .read)
    (h : BytesAt prof.feat s s.cpu.rip (mov64rm d rbp (displacement i))) :
    Update s (mov64rm d rbp (displacement i)) d (word s.proc.mm.mem (address s.cpu.gpr.rbp i)) := by
  refine decodeStep tf h (fun f => decode_mov64rm _ f d rbp (displacement i)) ?_
  dsimp only [exec,Sem.mov,readOp,memRef,effOffset,Prog.read]
  trjitt_x86_req
  have ea : s.cpu.gpr.get rbp + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 (displacement i).toUInt32.toNat) =
      address s.cpu.gpr.rbp i := by
    simp [decode_sext32_64_toNat]
    rfl
  rw [ea,show (64 / 8 : Nat) = 8 from rfl]
  rw [access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [setWidth_64_self,word]

theorem store (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (r : Reg) (i : UInt16) (perm : Access8 s (address s.cpu.gpr.rbp i) .write)
    (h : BytesAt prof.feat s s.cpu.rip (mov64mr rbp (displacement i) r)) :
    One s fun t => t.cpu.rip = s.cpu.rip.add (mov64mr rbp (displacement i) r).length ∧
      t.cpu.gpr = s.cpu.gpr ∧ t.cpu.rflags.tf = false ∧ t.cpu.rflags.ac = false ∧
      t.cpu.pkru = s.cpu.pkru ∧ t.thread = s.thread ∧
      t.proc.mm.mem = writeBytes s.proc.mm.mem (address s.cpu.gpr.rbp i)
        (toBytesLE (s.cpu.gpr.get r) 8) := by
  refine decodeStep tf h (fun f => decode_mov64mr _ f rbp (displacement i) r) ?_
  dsimp only [exec,Sem.mov,readOp,writeOp,memRef,effOffset,Prog.write]
  trjitt_x86_req
  have ea : s.cpu.gpr.get rbp + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 (displacement i).toUInt32.toNat) =
      address s.cpu.gpr.rbp i := by
    simp [decode_sext32_64_toNat]
    rfl
  rw [ea,show (64 / 8 : Nat) = 8 from rfl]
  rw [access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,tf,ac,rfl,rfl,?_⟩
  simp [State.withMem,setWidth_64_self]

theorem readWritten {ea : Addr} (h : Access8 s ea .write)
    (noAlias : Private s.proc.mm.mem) (bound : ea.toNat + 8 ≤ 2^64)
    (v : BitVec 64) : word (writeBytes s.proc.mm.mem ea (toBytesLE v 8)) ea = v := by
  suffices readBytes (writeBytes s.proc.mm.mem ea (toBytesLE v 8)) ea 8 = toBytesLE v 8 by
    rw [word,this]
    exact Scalar.packedX_eq v
  apply List.ext_getElem
  · simp [readBytes,byteAddrs,ZellicX86.toBytesLE]
  intro i hi hi'
  have lt : i < 8 := by simpa [ZellicX86.toBytesLE] using hi'
  simp only [readBytes,byteAddrs,List.getElem_map,List.getElem_range]
  apply written noAlias _ _ _ hi' (by simpa [ZellicX86.toBytesLE] using bound)
  have check := (h i lt).2
  rw [noAlias.check] at check
  cases eq : s.proc.mm.mem.map (pageOf (ea.add i))
  · rw [eq] at check; contradiction
  · rfl

def Apart (a b : Addr) := ∀ i, i < 8 → ∀ j, j < 8 → b.add i ≠ a.add j

theorem address_eq (bp : Addr) (i : UInt16) :
    address bp i = bp + BitVec.ofInt 64 (X64.spillDisp i) := by
  have lim : i.toNat < 65536 := i.toBitVec.isLt
  unfold address displacement
  rw [Int32.toBitVec_ofInt]
  change bp + BitVec.ofInt 64 (BitVec.ofInt 32 (X64.spillDisp i)).toInt = _
  rw [BitVec.toInt_ofInt_eq_self (by decide : 0 < 32) (by unfold X64.spillDisp; omega)
    (by unfold X64.spillDisp; omega)]

theorem spill_disjoint (bp : Addr) (i j : UInt16) (ne : i ≠ j) :
    Apart (address bp i) (address bp j) := by
  intro a ha b hb h
  rw [address_eq,address_eq,Addr.add,Addr.add,BitVec.add_assoc,BitVec.add_assoc] at h
  have eq := congrArg BitVec.toNat h
  have li : i.toNat < 65536 := i.toBitVec.isLt
  have lj : j.toNat < 65536 := j.toBitVec.isLt
  apply ne
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change i.toNat = j.toNat
  simp only [BitVec.toNat_add,BitVec.toNat_ofInt,BitVec.toNat_ofNat,X64.spillDisp] at eq
  omega

theorem readOther {a b : Addr} {mem : ZellicX86.Memory} (ha : Private mem) (hne : Apart a b)
    (v : BitVec 64) : word (writeBytes mem a (toBytesLE v 8)) b = word mem b := by
  unfold word readBytes byteAddrs
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact untouched ha _ _ _ fun j hj =>
    hne i (List.mem_range.mp hi) j (by simpa [ZellicX86.toBytesLE] using hj)

/-- A write to RBP minus the backend displacement preserves every masked
    arena word. Conversely, an arena write preserves the saved spill. -/
theorem spill_arena_isolation {bp : Addr} {slot : UInt16} {v : Sinter.Ir.ArenaView}
    (h : Isolated (address bp slot) v) {mem : ZellicX86.Memory} (priv : Private mem)
    (x : UInt64) (disp : UInt32) (val : BitVec 64) :
    let a := maskedAddress v x disp
    let b := address bp slot
    word (writeBytes mem b (toBytesLE val 8)) a = word mem a ∧
      word (writeBytes mem a (toBytesLE val 8)) b = word mem b := by
  obtain ⟨bound,sep⟩ := h.masked x disp .w64
  change (maskedAddress v x disp).toNat + 8 ≤ 2^64 at bound
  change _ ∨ (maskedAddress v x disp).toNat + 8 ≤ _ at sep
  have stack := h.stack
  have disj : Apart (address bp slot) (maskedAddress v x disp) := by
    intro i hi j hj eq
    have num := congrArg BitVec.toNat eq
    simp only [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat] at num
    omega
  exact ⟨readOther priv disj _,readOther priv (fun i hi j hj => (disj j hj i hi).symm) _⟩

#trjitt_verify_axioms spill_arena_isolation
#trjitt_verify_axioms load
#trjitt_verify_axioms store
#trjitt_verify_axioms spill_disjoint
end Sinter.Cert.Cfg.X
