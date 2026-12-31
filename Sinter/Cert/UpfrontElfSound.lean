/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Tactic.Basic
import Sinter.Object.Elf64Exe

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

-- Hand concrete header reductions straight to the kernel.
local elab "bytes_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

namespace Sinter.Object.Elf64Host
open Sinter.Backend

private theorem phdr_words (k flags : UInt32) (off addr file mem align : UInt64) :
    phdrBytes k flags off addr file mem align =
      u32Bytes k ++ u32Bytes flags ++ u64Bytes off ++ u64Bytes addr ++ u64Bytes addr ++
      u64Bytes file ++ u64Bytes mem ++ u64Bytes align := by
  simp only [phdrBytes, phdr, CodeBuf.pushU64LE, CodeBuf.pushU32LE, CodeBuf.push4,
    ByteArray.data_push, Array.toList_push, List.append_assoc]
  bytes_rfl

private theorem field_drop (xs : List UInt8) (i k : Nat) :
    field (rdByteList xs) i k = field (rdByteList (xs.drop i)) 0 k := by
  induction k generalizing xs i with
  | zero => rfl
  | succ k ih =>
    rw [field, field, ih xs (i+1), ih (xs.drop i) (0+1), List.drop_drop]
    simp [rdByteList]

private theorem field_take (xs : List UInt8) (off n : Nat) :
    field (rdByteList xs) off n = field (rdByteList ((xs.drop off).take n)) 0 n := by
  rw [field_drop]
  generalize xs.drop off = ys
  induction n generalizing ys with
  | zero => rfl
  | succ n ih =>
    rw [field, field, field_drop ys, field_drop (ys.take _)]
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.drop_zero]
      rw [← ih]
      rfl

private theorem field_const {xs : List UInt8} {off k n : Nat} (bs : List UInt8)
    (h : (xs.drop off).take k = bs)
    (v : field (rdByteList bs) 0 k = n) : field (rdByteList xs) off k = n := by
  rw [field_take, h, v]

private theorem read64 (n : Nat) (h : n < 2^64) (tail : List UInt8) :
    field (rdByteList (u64Bytes n.toUInt64 ++ tail)) 0 8 = n := by
  let x := n.toUInt64
  let lo := x.toUInt32
  let hi := (x >>> 32).toUInt32
  change lo.toUInt8.toNat + 256 * ((lo >>> 8).toUInt8.toNat + 256 *
    ((lo >>> 16).toUInt8.toNat + 256 * ((lo >>> 24).toUInt8.toNat + 256 *
    (hi.toUInt8.toNat + 256 * ((hi >>> 8).toUInt8.toNat + 256 *
    ((hi >>> 16).toUInt8.toNat + 256 * ((hi >>> 24).toUInt8.toNat + 256 * 0))))))) = n
  simp [lo, hi, x, UInt32.toNat_toUInt8, UInt64.toNat_toUInt32, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h]
  omega

end Sinter.Object.Elf64Host

namespace Sinter.Object.Elf64Exe
open Sinter.Object.Elf64Host

private theorem extract_eq (img : ByteArray) (pre xs rest : List UInt8) (i j : Nat)
    (bytes : img.data.toList = pre ++ xs ++ rest)
    (start : pre.length = i) (len : j = i + xs.length) :
    img.extract i j = ByteArray.mk ⟨xs⟩ := by
  apply ByteArray.ext
  apply Array.ext'
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, bytes,
    List.append_assoc, List.drop_left' start, len, Nat.add_sub_cancel_left, List.take_left]

private theorem sizes (img : ByteArray) (n : Nat) (tail : List UInt8)
    (hsize : n < 2^64) (bytes : img.data.toList = exeHeader n ++ tail) :
    field (rdByte img) 96 8 = n ∧ field (rdByte img) 104 8 = n := by
  simp only [exeHeader, phdr_words, List.append_assoc] at bytes
  unfold rdByte
  rw [bytes]
  exact ⟨field_const (u64Bytes n.toUInt64 ++ []) (by bytes_rfl) (read64 n hsize []),
    field_const (u64Bytes n.toUInt64 ++ []) (by bytes_rfl) (read64 n hsize [])⟩

private theorem fixedFields (n : Nat) (tail : List UInt8) :
    let rd := rdByteList (exeHeader n ++ tail)
    hasMagic rd = true ∧
    field rd 4 3 = 0x010102 ∧
    field rd 20 4 = 1 ∧
    field rd 16 2 = 2 ∧
    field rd 18 2 = 62 ∧
    field rd 52 2 = 64 ∧
    field rd 32 8 = 64 ∧
    field rd 54 2 = 56 ∧
    field rd 56 2 = 2 ∧
    field rd 64 4 = 1 ∧
    field rd 68 4 = 5 ∧
    field rd 72 8 = 0 ∧
    field rd 80 8 = base ∧
    field rd 112 8 = 4096 ∧
    field rd 120 4 = stackType ∧
    field rd 124 4 = 6 ∧
    field rd 152 8 = 0 ∧
    field rd 160 8 = 0 ∧
    field rd 24 8 = base + startOff := by
  simp only [exeHeader, phdr_words, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · bytes_rfl
  · exact field_const [2, 1, 1] (by bytes_rfl) (by decide +kernel)
  · exact field_const [1, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [2, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [62, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [64, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [64, 0, 0, 0, 0, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [56, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [2, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [1, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [5, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [0, 0, 0, 0, 0, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [0, 0, 64, 0, 0, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [0, 16, 0, 0, 0, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [81, 229, 116, 100] (by bytes_rfl) (by decide +kernel)
  · exact field_const [6, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [0, 0, 0, 0, 0, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [0, 0, 0, 0, 0, 0, 0, 0] (by bytes_rfl) (by decide +kernel)
  · exact field_const (u64Bytes (base + startOff).toUInt64) (by bytes_rfl) (by decide +kernel)

private theorem header_ok (img : ByteArray) (n : Nat) (tail : List UInt8)
    (pos : codeOff < n) (limit : base + n ≤ 2^32) (len : img.size = n)
    (bytes : img.data.toList = exeHeader n ++ tail) : checkStandaloneElf64Exe img = true := by
  have ⟨file,mem⟩ := sizes img n tail (by omega) bytes
  have ent : base + startOff < base + n := by
    unfold startOff
    unfold codeOff at pos
    omega
  obtain ⟨magic, f4, f20, f16, f18, f52, f32, f54, f56, f64, f68, f72, f80, f112, f120, f124, f152, f160, f24⟩ := fixedFields n tail
  have rd : rdByte img = rdByteList (exeHeader n ++ tail) := congrArg rdByteList bytes
  simp only [checkStandaloneElf64Exe, file, mem, len]
  simp only [rd, magic,
    f4, f20, f16, f18, f52, f32, f54, f56, f64, f68, f72, f80, f112, f120, f124, f152, f160, f24]
  simp [ent,pos,limit]

theorem writeStandaloneElf64Exe_certified (cfg : Launch) (code img : ByteArray)
    (w : writeStandaloneElf64Exe cfg code = some img) :
    checkLaunch cfg code img = true := by
  obtain ⟨⟨start,pad,hs,hlen,plen,bytes⟩, len, _⟩ := writeStandaloneElf64Exe_sound cfg code img w
  have guards : cfg.arity ≤ 5 ∧ cfg.targets.all (· < code.size) = true ∧
      base + codeOff + code.size ≤ 2^32 := by
    simp only [writeStandaloneElf64Exe, bind, Option.bind_eq_some_iff] at w
    obtain ⟨u,h,_⟩ := w
    simp [guard, and_assoc] at h
    simpa using h
  have pos : cfg.entry < code.size :=
    of_decide_eq_true (List.all_eq_true.mp guards.2.1 _ (by simp [Launch.targets]))
  have limit := guards.2.2
  have hdr := header_ok img (codeOff + code.size) (start ++ List.replicate pad 0 ++ code.data.toList)
    (by omega) (by omega) len (by simpa only [List.append_assoc] using bytes)
  have payload : img.extract codeOff img.size = code := by
    have same := bytes.trans (List.append_nil _).symm
    refine extract_eq img _ code.data.toList [] _ _ same ?_ ?_
    · rw [List.length_append, List.length_replicate, List.length_append, hlen, plen]
    · rw [Array.length_toList]; exact len
  have stub : img.extract startOff (startOff + start.length) = ByteArray.mk ⟨start⟩ :=
    extract_eq _ _ _ (List.replicate pad 0 ++ code.data.toList) _ _
      (by rw [← List.append_assoc]; exact bytes) hlen rfl
  unfold checkLaunch
  rw [hdr, decide_eq_true guards.1, guards.2.1, payload, hs, len]
  simp [stub]

end Sinter.Object.Elf64Exe

namespace Sinter.Object.Elf64Host
open Sinter.Backend

private theorem align_le (a n : Nat) : n ≤ alignUp a n := by
  simp only [alignUp]
  split <;> omega

private theorem push32_size (b : CodeBuf) (x : UInt32) :
    (b.pushU32LE x).size = b.size + 4 := by
  simp [CodeBuf.pushU32LE, CodeBuf.push4, CodeBuf.size, Nat.add_assoc]

private theorem push64_size (b : CodeBuf) (x : UInt64) :
    (b.pushU64LE x).size = b.size + 8 := by
  rw [CodeBuf.pushU64LE, push32_size, push32_size, Nat.add_assoc]

private theorem chain_size (xs : List Nat) (b : CodeBuf) (f : Nat → UInt32) :
    (xs.foldl (fun acc i => acc.pushU32LE (f i)) b).size = b.size + 4 * xs.length := by
  induction xs generalizing b with
  | nil => simp
  | cons i xs ih => rw [List.foldl_cons, ih, push32_size, List.length_cons]; omega

private theorem symbols_size (xs : List ElfExport) (init : CodeBuf × CodeBuf)
    (f : CodeBuf × CodeBuf → ElfExport → CodeBuf × CodeBuf)
    (h : ∀ s e, (f s e).1.size = s.1.size + 24 ∧
      (f s e).2.size = s.2.size + e.name.utf8ByteSize + 1) :
    let r := xs.foldl f init
    (r.1.put r.2.bytes).bytes.size =
      init.1.size + 24 * xs.length + xs.foldl (fun n e => n + e.name.utf8ByteSize + 1) init.2.size := by
  induction xs generalizing init with
  | nil => simp [CodeBuf.put, CodeBuf.size]
  | cons e xs ih =>
    simp only [List.foldl_cons, ih, (h init e).1, (h init e).2, List.length_cons]
    omega

private theorem tables_size (xs : List ElfExport) (t s : Nat)
    (hs : 352 + 16 + 4 * xs.length ≤ s) :
    352 + (tables xs xs.length t s).size =
      s + 24 * (xs.length+1) + xs.foldl (fun n e => n + e.name.utf8ByteSize + 1) 1 := by
  simp [tables]
  rw [symbols_size]
  · rw [CodeBuf.padTo]
    have zeros (b : CodeBuf) (n : Nat) : (b.zeros n).size = b.size + n := by
      simp only [CodeBuf.zeros, CodeBuf.put, CodeBuf.size, ByteArray.size_append]
      exact congrArg (b.bytes.size + ·) Array.size_replicate
    have empty (n : Nat) : (CodeBuf.empty n).size = 0 := rfl
    simp only [zeros, chain_size, List.length_range', push32_size, CodeBuf.push_size, empty, Nat.zero_add]
    omega
  · intro b e
    have str : e.name.toByteArray.size = e.name.utf8ByteSize := rfl
    simp [CodeBuf.size, CodeBuf.pushU64LE, CodeBuf.pushU32LE, CodeBuf.push4,
      CodeBuf.pushU16LE, CodeBuf.push2, CodeBuf.put, CodeBuf.push8, str, Nat.add_assoc]

private theorem phdr_append (b : CodeBuf) (k f : UInt32) (o a x y z : UInt64) :
    (phdr b k f o a x y z).bytes.data.toList =
      b.bytes.data.toList ++ phdrBytes k f o a x y z := by
  simp only [phdr, CodeBuf.pushU64LE, CodeBuf.pushU32LE, CodeBuf.push4, ByteArray.data_push,
    Array.toList_push, List.append_assoc]
  bytes_rfl

private theorem word_append (b : CodeBuf) (x : UInt64) :
    (b.pushU64LE x).bytes.data.toList = b.bytes.data.toList ++ u64Bytes x := by
  simp only [CodeBuf.pushU64LE, CodeBuf.pushU32LE, CodeBuf.push4, ByteArray.data_push,
    Array.toList_push, List.append_assoc]
  rfl

private theorem phdr_size (b : CodeBuf) (k f : UInt32) (o a x y z : UInt64) :
    (phdr b k f o a x y z).size = b.size + 56 := by
  simp only [phdr, push64_size, push32_size, Nat.add_assoc]

private theorem segment_size (r t sz d : Nat) :
    (segments r t sz d).bytes.data.toList.length = 288 := by
  change (segments r t sz d).size = 288
  simp only [segments, push64_size, phdr_size]
  rfl

private theorem so_fields (r t sz d c : Nat) (e : UInt64) (tail : List UInt8) (bound : d < 2^64) :
    let rd := rdByteList ((soHeader c e).bytes.data.toList ++
      (segments r t sz d).bytes.data.toList ++ tail)
    hasMagic rd = true ∧ field rd 16 2 = 3 ∧ field rd 18 2 = 62 ∧
      field rd 54 2 = 56 ∧ field rd 56 2 = 5 ∧ field rd 32 8 = 64 ∧
      field rd 64 4 = 1 ∧ field rd 120 4 = 1 ∧ field rd 176 4 = 1 ∧
      field rd 232 4 = 2 ∧ field rd 264 8 = 96 ∧ field rd 240 8 = d := by
  have head : (soHeader c e).bytes.data.toList = buildEhdrList e := rfl
  simp only [head, header_bytes, segments, word_append, phdr_append, phdr_words, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · bytes_rfl
  · exact field_const [3,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [62,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [56,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [5,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [64,0,0,0,0,0,0,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [1,0,0,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [1,0,0,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [1,0,0,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [2,0,0,0] (by bytes_rfl) (by decide +kernel)
  · exact field_const [96,0,0,0,0,0,0,0] (by bytes_rfl) (by decide +kernel)
  · refine field_const (u64Bytes d.toUInt64 ++ []) ?_ (read64 d bound [])
    bytes_rfl

private theorem so_ok (img : ByteArray) (r t sz d c : Nat) (e : UInt64) (body : List UInt8)
    (s u z : Nat) (bound : d < 2^64) (length : 352 + body.length = d)
    (bytes : img.data.toList = (soHeader c e).bytes.data.toList ++
      (segments r t sz d).bytes.data.toList ++ body ++ (dynamic s u z).bytes.data.toList) :
    checkStandaloneHostElf64 img = true := by
  let rd := rdByte img
  have view : rd = rdByteList ((soHeader c e).bytes.data.toList ++
      (segments r t sz d).bytes.data.toList ++ (body ++ (dynamic s u z).bytes.data.toList)) :=
    congrArg rdByteList (bytes.trans (List.append_assoc _ _ _))
  have facts := so_fields r t sz d c e (body ++ (dynamic s u z).bytes.data.toList) bound
  dsimp only at facts
  rw [← view] at facts
  obtain ⟨magic,ty,mach,ents,count,base,p0,p1,p2,p3,size,off⟩ := facts
  have dyn : img.data.toList.drop d = (dynamic s u z).bytes.data.toList := by
    rw [bytes, List.drop_left']
    rw [List.length_append, List.length_append, segment_size]
    exact length
  have tag (i : Nat) :
      field rd (d + i) 8 = field (rdByteList (dynamic s u z).bytes.data.toList) i 8 := by
    unfold rd rdByte
    rw [field_drop, ← List.drop_drop, dyn, ← field_drop]
  have find : ([64,120,176,232,288] : List Nat).find? (fun q => field rd q 4 == 2) = some 232 := by
    simp [List.find?,p0,p1,p2,p3]
  unfold checkStandaloneHostElf64
  rw [← rdByte_direct]
  unfold rd at magic ty mach ents count base find size off tag
  simp only [magic,ty,mach,ents,count,base]
  have offs : (List.range 5).map (fun i => 64 + 56 * i) = [64,120,176,232,288] := rfl
  simp only [offs, find, Nat.reduceAdd, size, off, tag, dynamic, word_append, List.append_assoc]
  bytes_rfl

/-- The dependency audit inspects no symbol names. The sole bound needed
    by this predicate is representability of the dynamic table's offset. -/
theorem writeHostElf64So_certified (xs : List ElfExport) (text rodata : ByteArray)
    (bound : (writeHostElf64So xs text rodata).size < 2^64) :
    checkStandaloneHostElf64 (writeHostElf64So xs text rodata) = true := by
  let code := if text.size == 0 then ((CodeBuf.empty 1).push8 0xC3).bytes else text
  let z := xs.foldl (fun k e => k + e.name.utf8ByteSize + 1) 1
  let s := alignUp 8 (352 + 16 + 4 * xs.length)
  let u := s + 24 * (xs.length + 1)
  let ro := alignUp 16 (u + z)
  let r := ro + rodata.size
  let t := alignUp 4096 r
  let d := alignUp 4096 (t + code.size)
  let e := (t + (xs.head?.map (·.codeOff)).getD 0).toUInt64
  let img := writeHostElf64So xs text rodata
  let body := (tables xs xs.length t s).data.toList ++ List.replicate (ro - (u+z)) 0 ++
    rodata.data.toList ++ List.replicate (t-r) 0 ++ code.data.toList ++ List.replicate (d-(t+code.size)) 0
  have bytes : img.data.toList = (soHeader (d+96) e).bytes.data.toList ++
      (segments r t code.size d).bytes.data.toList ++ body ++ (dynamic s u z).bytes.data.toList := by
    simp only [img, writeHostElf64So, CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append,
      Array.toList_replicate, body, List.append_assoc]
    rfl
  have length : 352 + body.length = d := by
    have table : 352 + (tables xs xs.length t s).size = u + z :=
      tables_size xs t s (align_le _ _)
    have hro : u + z ≤ ro := align_le _ _
    have ht : r ≤ t := align_le _ _
    have hd : t + code.size ≤ d := align_le _ _
    have len (b : ByteArray) : b.data.toList.length = b.size := Array.length_toList
    simp only [body, List.length_append, List.length_replicate, len]
    unfold r at *
    omega
  have fits : d < 2^64 := by
    have size : img.data.toList.length < 2^64 := by rw [Array.length_toList]; exact bound
    have head : (soHeader (d+96) e).bytes.data.toList.length = 64 := rfl
    simp only [bytes, List.length_append, head, segment_size] at size
    omega
  exact so_ok img r t code.size d (d+96) e body s u z fits length bytes

end Sinter.Object.Elf64Host
