/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeEdges
import Sinter.Assurance.NativeLoad

/-! Build the SysV entry state from the actual placement. Only the file
is copied. In the ELF case the image certificate supplies its text bytes.
Each page has a distinct private backing, even for unaligned descriptors
and for stack words that cross a page boundary. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Native.Loader
open Sinter.Ir Sinter.Cert Sinter.Object.Elf64Exe ZellicX86 Cfg.X

structure Layout where
  origin : Nat
  img : ByteArray
  code : ByteArray
  entry : Nat
  args : AbiWords
  vs : Arenas
  reserve : Nat
  table : Addr
  sp : Addr

namespace Layout
variable (L : Layout)

def file : Placement.Span := ⟨L.origin,L.img.size⟩
def descriptors : Placement.Span := ⟨L.table.toNat,32*L.vs.size⟩
def stack : Placement.Span :=
  ⟨L.sp.toNat - L.reserve,L.reserve + 8 * (1 + (L.args.length - 5))⟩

def Placed := Placement.x64 L.origin L.img L.code L.args L.vs L.reserve L.table L.sp

theorem separated (h : L.Placed) : Placement.Separated L.vs L.file ⟨xBase,L.code.size⟩
    L.descriptors L.stack := h.2.2

private def incoming (j : Nat) : Addr :=
  if j = 0 then 0x100 else (L.args[j+4]?.getD 0).toBitVec

private def buffer : Buffer :=
  ⟨L.origin,L.img,L.vs,L.reserve,L.table,L.sp,1 + (L.args.length - 5),L.incoming⟩

private theorem placedBuffer (h : L.Placed) : L.buffer.Placed := ⟨h.2.1,_,L.separated h⟩

def byte (a : Nat) : Byte := L.buffer.byte a

private def intersects (p : PageNum) (s : Placement.Span) : Bool :=
  decide (4096 * p.toNat < s.start + s.bytes ∧ s.start < 4096 * (p.toNat+1))

private def page (p : PageNum) : Mapping :=
  let rights : Prot := ⟨true,intersects p L.stack || L.vs.any (fun v => intersects p (Buffer.viewSpan v)),
    intersects p ⟨xBase,L.code.size⟩⟩
  {prot := rights, backing := p.toNat, pkey := 0, special := false, origin := none,
   area := p.toNat, maxProt := rights, growsDown := false}

def memory : ZellicX86.Memory :=
  { (Scalar.x64Entry ByteArray.empty 0 0).proc.mm.mem with
    map := fun p => some (L.page p)
    backings := fun p => .priv fun off => L.byte (4096*p+off.toNat)
    fresh := 2^52
    cover := [(0,2^52)]
    covers := fun p _ => by simp [inRuns,p.isLt] }

private def arg (i : Nat) := (L.args[i]?.getD 0).toBitVec

def state : State :=
  let s := Scalar.x64Entry ByteArray.empty 0 0
  { s with
    cpu := { s.cpu with rip := BitVec.ofNat 64 (xBase + L.entry)
                        gpr := { s.cpu.gpr with
                          rsp := L.sp, rdi := L.table, rsi := L.arg 0, rdx := L.arg 1,
                          rcx := L.arg 2, r8 := L.arg 3, r9 := L.arg 4 } }
    proc := { s.proc with mm := {s.proc.mm with mem := L.memory} } }

theorem privatePages : Private L.memory := by
  constructor
  · intro p e he
    cases he
    exact ⟨_,rfl⟩
  · intro p q e f he hf eq
    cases he
    cases hf
    exact BitVec.toNat_inj.mp eq

private theorem pageIndex (a : Addr) : (pageOf a).toNat = a.toNat / 4096 := by
  have bound := a.isLt
  rw [pageOf,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]

theorem read (a : Addr) : L.memory.readByte a = L.byte a.toNat := by
  change L.byte (4096*(pageOf a).toNat + (pageOffset a).toNat) = _
  rw [pageIndex,pageOffset,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  congr 1
  omega

private theorem mapped {s : Placement.Span} {a : Addr}
    (lo : s.start ≤ a.toNat) (hi : a.toNat < s.start + s.bytes) :
    intersects (pageOf a) s = true := by
  rw [intersects,pageIndex,decide_eq_true_eq]
  omega

theorem fetch {a : Addr} (lo : xBase ≤ a.toNat) (hi : a.toNat < xBase + L.code.size) :
    L.memory.check profile.feat 0 .fetch a = none := by
  have h := mapped (s := ⟨xBase,L.code.size⟩) lo hi
  change (if !(intersects (pageOf a) ⟨xBase,L.code.size⟩ || (false && _)) then _ else _) = _
  simp [h]

theorem writable {a : Addr} (lo : L.stack.start ≤ a.toNat)
    (hi : a.toNat < L.stack.start + L.stack.bytes) :
    L.memory.check profile.feat 0 .write a = none := by
  have h := mapped lo hi
  change (if !(intersects (pageOf a) L.stack || L.vs.any (fun v => intersects (pageOf a) (Buffer.viewSpan v)))
    then some AccessFault.protection else none) = none
  simp [h]

theorem readable (a : Addr) : L.memory.check profile.feat 0 .read a = none := rfl

private theorem readEq : XRead L.state = L.buffer.read := funext L.read

theorem image (h : L.Placed) : ImageAt (XRead L.state) L.origin L.img :=
  L.readEq.symm ▸ L.buffer.image (L.placedBuffer h)

private theorem extract_byte {b : ByteArray} {i start stop : Nat} {v : UInt8}
    (got : (b.extract start stop)[i]? = some v) : b[start+i]? = some v := by
  obtain ⟨lt,rfl⟩ := getElem?_eq_some_iff.mp got
  rw [ByteArray.getElem_extract]
  exact getElem?_eq_some_iff.mpr ⟨by rw [ByteArray.size_extract] at lt; omega,rfl⟩

theorem text (h : L.Placed) (m : XMapping L.code L.entry L.origin L.img) :
    ImageAt (XRead L.state) xBase L.code := by
  suffices ∀ {code entry origin img}, XMapping code entry origin img →
      ImageAt (XRead L.state) origin img → ImageAt (XRead L.state) xBase code from
    this m (L.image h)
  intro code entry origin img mapped' file'
  cases mapped' with
  | raw => exact file'
  | static _ emitted =>
    obtain ⟨⟨start,pad,_,header,extent,bytes⟩,_,_⟩ := writeStandaloneElf64Exe_sound _ _ _ emitted
    intro i b hi
    have byteAt (a : ByteArray) (k : Nat) : a[k]? = a.data[k]? := by
      rw [getElem?_def,getElem?_def]; rfl
    have got : img.data.toList[codeOff+i]? = some b := by
      rw [bytes,List.getElem?_append_right]
      · simp only [List.length_append,List.length_replicate,header,extent,Nat.add_sub_cancel_left]
        simpa only [Array.getElem?_toList,← byteAt] using hi
      · simp only [List.length_append,List.length_replicate,header,extent]; omega
    have byte : img[codeOff+i]? = some b := by simpa only [Array.getElem?_toList,← byteAt] using got
    simpa only [xBase,Nat.add_assoc] using file' _ _ byte
  | file _ emitted =>
    have launch := (writeWithSymbols_certified emitted).1
    have payload := (checkLaunch_sound _ _ _ launch).2.2.1
    intro i b hi
    rw [← payload] at hi
    have got := extract_byte (extract_byte hi)
    simpa only [Nat.zero_add,xBase,Nat.add_assoc] using file' _ _ got
  | debug _ emitted =>
    have payload := (writeWithDebug_certified emitted).1
    intro i b hi
    rw [← payload] at hi
    simpa only [xBase,Nat.add_assoc] using file' _ _ (extract_byte hi)

theorem contents (h : L.Placed) (iso : LogicalRelation.Isolated L.vs) :
    Contents (XRead L.state) L.vs :=
  L.readEq.symm ▸ L.buffer.contents (L.placedBuffer h) iso

private theorem loadWord : L.buffer.WordLoad (word L.memory) := by
  intro base words j fit data
  change ∀ i < 8, L.byte (base.toNat + 8*j + i) = Buffer.lane words (8*j + i) at data
  suffices readBytes L.memory (base + BitVec.ofNat 64 (8*j)) 8 = toBytesLE (words j) 8 by
    rw [word,this]
    exact Scalar.packedX_eq _
  apply List.ext_getElem
  · simp [readBytes,byteAddrs,ZellicX86.toBytesLE]
  intro i hi hi'
  have lt : i < 8 := by simpa [ZellicX86.toBytesLE] using hi'
  simp only [readBytes,byteAddrs,ZellicX86.toBytesLE,List.getElem_map,List.getElem_range,read]
  have atByte : (Addr.add (base + BitVec.ofNat 64 (8*j)) i).toNat = base.toNat + 8*j + i := by
    simp only [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat]
    repeat' rw [Nat.mod_eq_of_lt (by omega)]
  rw [atByte,data i lt,Buffer.lane,show (8*j+i) / 8 = j by omega,
    show (8*j+i) % 8 = i by omega]

theorem tableAt (h : L.Placed) : TableAt (word L.memory) L.table L.vs :=
  L.buffer.tableAt L.loadWord (L.placedBuffer h)

private theorem stackWord (h : L.Placed) (j : Nat) (hj : j ≤ L.args.length - 5) :
    word L.memory (L.sp + BitVec.ofNat 64 (8*j)) = L.incoming j :=
  L.buffer.stackWord L.loadWord (L.placedBuffer h) j (by change j < 1 + (L.args.length - 5); omega)

theorem returnWord (h : L.Placed) : word L.memory L.sp = 0x100 := by
  simpa [incoming] using L.stackWord h 0 (Nat.zero_le _)

private theorem arguments (h : L.Placed) :
    ∀ i a, L.args[i]? = some a →
      ([L.arg 0,L.arg 1,L.arg 2,L.arg 3,L.arg 4][i]?.getD
        (word L.memory (L.sp + BitVec.ofNat 64 (8*(i-4))))) = a.toBitVec := by
  intro i a atI
  by_cases early : i < 5
  · match i with
    | 0 | 1 | 2 | 3 | 4 => simp [arg,atI]
  have lt := (List.getElem?_eq_some_iff.mp atI).choose
  rw [List.getElem?_eq_none (by simp; omega),Option.getD_none,stackWord _ h _ (by omega),
    incoming,ite_eq_right (by omega),show i-4+4 = i by omega,atI]
  rfl

/-- Both the placement and the ABI are witnessed by this same state.
There is no fuel, machine trace or argument-count assumption. -/
theorem loaded (h : L.Placed) (m : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (pc : xBase + L.entry < 2^64) :
    Placement.x64 L.origin L.img L.code L.args L.vs L.reserve L.state.cpu.gpr.rdi L.state.cpu.gpr.rsp ∧
    XEntry L.origin L.img L.code L.entry L.args L.vs L.state :=
  ⟨h,L.image h,L.text h m,Nat.mod_eq_of_lt pc,L.contents h iso,L.tableAt h,h.1,L.arguments h⟩

end Layout
end Sinter.Assurance.Native.Loader
