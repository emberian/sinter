/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Tactic.Basic
import Sinter.Object.MachO64Host
import Sinter.Object.Elf64Host

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Object.MachO64Host
open Sinter.Backend
open Sinter.Object.Elf64Host (u32Bytes u64Bytes)

local elab "bytes_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

private theorem combine (a b k : Nat) (h : a < 2^k) :
    a ||| (b * 2^k) = a + b * 2^k := by
  rw [Nat.or_comm, Nat.add_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h]

private theorem word32 {bs : List UInt8} {off : Nat} (v : UInt32)
    (bytes : (bs.drop off).take 4 = u32Bytes v) : rdU32List bs off = v := by
  have h := List.take_append_drop 4 (bs.drop off)
  rw [bytes] at h
  unfold rdU32List
  rw [← h]
  change v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt32 <<< 16) ||| ((v >>> 24).toUInt8.toUInt32 <<< 24) = v
  apply UInt32.toNat_inj.mp
  have hv := v.toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
    UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (8 : UInt32).toNat % 32 = 8 from rfl,
    show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : (v.toNat / 2^8 % 2^8) * 2^8 < 2^32),
    Nat.mod_eq_of_lt (by omega : (v.toNat / 2^16 % 2^8) * 2^16 < 2^32),
    Nat.mod_eq_of_lt (by omega : (v.toNat / 2^24 % 2^8) * 2^24 < 2^32),
    combine _ _ 8 (by omega), combine _ _ 16 (by omega), combine _ _ 24 (by omega)]
  omega

private theorem word64 {bs : List UInt8} {off : Nat} (v : UInt64)
    (lo : (bs.drop off).take 4 = u32Bytes v.toUInt32)
    (hi : (bs.drop (off+4)).take 4 = u32Bytes (v >>> 32).toUInt32) :
    rdU64List bs off = v := by
  rw [rdU64List, word32 _ lo, word32 _ hi]
  apply UInt64.toNat_inj.mp
  have hv := v.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (32 : UInt64).toNat % 64 = 32 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : (v.toNat / 2^32 % 2^32) * 2^32 < 2^64),
    combine _ _ 32 (by omega)]
  omega

private theorem align_size (k x : Nat) : x ≤ alignUp k x ∧ alignUp k x ≤ x+k := by
  simp only [alignUp]
  split <;> omega

private theorem page (x : Nat) (h : x > 0) :
    0 < alignUp arm64PageSize x ∧ alignUp arm64PageSize x % arm64PageSize = 0 := by
  simp only [alignUp, arm64PageSize, beq_iff_eq]
  split <;> omega

private theorem push32 (b : CodeBuf) (x : UInt32) :
    (b.pushU32LE x).size = b.size + 4 := by
  simp [CodeBuf.pushU32LE, CodeBuf.push4, CodeBuf.size, Nat.add_assoc]

private theorem push64 (b : CodeBuf) (x : UInt64) :
    (b.pushU64LE x).size = b.size + 8 := by
  rw [CodeBuf.pushU64LE, push32, push32, Nat.add_assoc]

private theorem put (b : CodeBuf) (x : ByteArray) : (b.put x).size = b.size + x.size :=
  ByteArray.size_append

private theorem zeros (b : CodeBuf) (n : Nat) : (b.zeros n).size = b.size + n := by
  rw [CodeBuf.zeros, put]
  exact congrArg (b.size + ·) Array.size_replicate

private theorem fixed (b : CodeBuf) (x : String) : (fixed16 b x).size = b.size + 16 := by
  simp only [fixed16, zeros, put, ByteArray.size_extract]
  omega

private theorem lead_size (name : String) (a b t l : Nat) :
    (segmentCommands name a b t l).size = 224 + alignUp 8 (25 + name.utf8ByteSize) := by
  have h := (align_size 8 (25 + name.utf8ByteSize)).1
  have empty (n : Nat) : (CodeBuf.empty n).size = 0 := rfl
  have len : name.toUTF8.size = name.utf8ByteSize := rfl
  simp only [segmentCommands, push32, push64, fixed, zeros, put, empty, len]
  omega

private theorem link_size (b : CodeBuf) (n t u z : Nat) :
    (linkCommands b n t u z).size = b.size + 168 := by
  unfold linkCommands
  change CodeBuf.size _ = _
  simp only [push32, fixed, zeros, Nat.add_assoc]

private theorem append32 (b : CodeBuf) (x : UInt32) :
    (b.pushU32LE x).bytes.data.toList = b.bytes.data.toList ++ u32Bytes x := by
  simp only [CodeBuf.pushU32LE, CodeBuf.push4, ByteArray.data_push, Array.toList_push, List.append_assoc]
  rfl

private theorem append64 (b : CodeBuf) (x : UInt64) :
    (b.pushU64LE x).bytes.data.toList = b.bytes.data.toList ++ u64Bytes x := by
  simp only [CodeBuf.pushU64LE, append32, List.append_assoc]
  rfl

private theorem link_append (b : CodeBuf) (n t u z : Nat) :
    (linkCommands b n t u z).data.toList =
      b.bytes.data.toList ++ (linkCommands (CodeBuf.empty 0) n t u z).data.toList := by
  simp only [linkCommands, fixed16, CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append,
    append32, List.append_assoc]
  rfl

private theorem lead_fields (name : String) (a b t l c m : Nat) (tail : List UInt8) :
    let bs := (dylibHeader c m).bytes.data.toList ++
      (segmentCommands name a b t l).bytes.data.toList ++ tail
    let r := rdU32List bs
    r 0 = MH_MAGIC_64 ∧ r 4 = CPU_TYPE_ARM64 ∧ r 12 = MH_DYLIB ∧
    r 16 = 8 ∧ r 20 = m.toUInt32 ∧
    r 32 = LC_SEGMENT_64 ∧ r 36 = 152 ∧ rdU64List bs 64 = t.toUInt64 ∧
    r 184 = LC_SEGMENT_64 ∧ r 188 = 72 ∧
    rdU64List bs 216 = (alignUp arm64PageSize (max 1 l)).toUInt64 ∧
    r 256 = LC_ID_DYLIB ∧ r 260 = (alignUp 8 (25 + name.utf8ByteSize)).toUInt32 := by
  simp only [dylibHeader, segmentCommands, fixed16, CodeBuf.zeros, CodeBuf.put,
    ByteArray.toList_data_append, append32, append64, List.append_assoc]
  repeat' first | apply And.intro | exact word32 _ (by bytes_rfl) |
    exact word64 _ (by bytes_rfl) (by bytes_rfl)

private theorem link_fields (n t u z : Nat) (tail : List UInt8) :
    let r := rdU32List ((linkCommands (CodeBuf.empty 0) n t u z).data.toList ++ tail)
    r 0 = LC_UUID ∧ r 4 = 24 ∧ r 24 = LC_DYLD_EXPORTS_TRIE ∧ r 28 = 16 ∧
    r 40 = LC_SYMTAB ∧ r 44 = 24 ∧ r 52 = n.toUInt32 ∧
    r 64 = LC_DYSYMTAB ∧ r 68 = 80 ∧ r 144 = LC_BUILD_VERSION ∧ r 148 = 24 := by
  simp only [linkCommands, fixed16, CodeBuf.zeros, CodeBuf.put,
    ByteArray.toList_data_append, append32, List.append_assoc]
  repeat' first | apply And.intro | exact word32 _ (by bytes_rfl)

private theorem scan (r : Nat → UInt32) (q : Nat → UInt64) (total d n : Nat)
    (low : 8 ≤ d) (bound : 256 + d + 168 ≤ total)
    (h : r 32 = LC_SEGMENT_64 ∧ r 36 = 152 ∧
      0 < (q 64).toNat ∧ (q 64).toNat % arm64PageSize = 0 ∧
      r 184 = LC_SEGMENT_64 ∧ r 188 = 72 ∧
      0 < (q 216).toNat ∧ (q 216).toNat % arm64PageSize = 0 ∧
      r 256 = LC_ID_DYLIB ∧ (r 260).toNat = d)
    (k : let p := 256 + d
         r p = LC_UUID ∧ r (p+4) = 24 ∧ r (p+24) = LC_DYLD_EXPORTS_TRIE ∧ r (p+28) = 16 ∧
         r (p+40) = LC_SYMTAB ∧ r (p+44) = 24 ∧ (r (p+52)).toNat = n ∧
         r (p+64) = LC_DYSYMTAB ∧ r (p+68) = 80 ∧
         r (p+144) = LC_BUILD_VERSION ∧ r (p+148) = 24) :
    ∃ a, scanLoadCmdsWith r q total 8 32 ⟨8,false,false,0,true,0,0,0,0⟩ = some a ∧
      a.hasUuid = true ∧ a.hasExportsTrie = true ∧ a.numLoadedDylibs = 0 ∧
      a.textAligned16K = true ∧ a.numSyms = n := by
  obtain ⟨s0,s1,t0,t1,l0,l1,v0,v1,i0,i1⟩ := h
  obtain ⟨a,b,c,e,f,g,j,k,l,m,o⟩ := k
  have fits (x : Nat) (hx : x ≤ total) : (x > total) = False := eq_false (by omega)
  simp only [Nat.add_assoc] at a b c e f g j k l m o
  simp (config := { maxSteps := 60000 }) (disch := omega) [scanLoadCmdsWith, s0,s1,t0,t1,l0,l1,v0,v1,i0,i1,
    a,b,c,e,f,g,j,k,l,m,o, Nat.add_assoc, fits, Nat.not_lt.mpr low,
    LC_SEGMENT_64, LC_LOAD_DYLIB, LC_UUID, LC_DYLD_EXPORTS_TRIE, LC_SYMTAB, LC_DYSYMTAB,
    LC_BUILD_VERSION, LC_ID_DYLIB]

private theorem narrow (n : Nat) (h : n < 2^32) : n.toUInt32.toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem wide (n : Nat) (h : n < 2^64) : n.toUInt64.toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem check_commands (img : ByteArray) (name : String)
    (n a b t l u z : Nat) (tail : List UInt8)
    (count : 0 < n ∧ n < 2^32)
    (text : 0 < t ∧ t % arm64PageSize = 0)
    (fits : img.size < 2^32) (len : img.size = t + l)
    (bytes : let cmds := commands name n a b t l u z
      img.data.toList = (dylibHeader (t+l) cmds.size).bytes.data.toList ++
        cmds.data.toList ++ tail) :
    checkStandaloneMachO64 img = true := by
  let d := alignUp 8 (25 + name.utf8ByteSize)
  let lead := segmentCommands name a b t l
  let m := (commands name n a b t l u z).size
  let front := (dylibHeader (t+l) m).bytes.data.toList
  let back := (linkCommands (CodeBuf.empty 0) n t u z).data.toList
  have leadlen : lead.bytes.data.toList.length = 224 + d := lead_size name a b t l
  have frontlen : front.length = 32 := rfl
  have backlen : back.length = 168 := link_size (CodeBuf.empty 0) n t u z
  have cmdslen : m = 224 + d + 168 := by
    unfold m commands
    rw [link_size, lead_size]
  have bs : img.data.toList = front ++ lead.bytes.data.toList ++ (back ++ tail) := by
    change img.data.toList = front ++ (linkCommands lead n t u z).data.toList ++ tail at bytes
    rw [bytes, link_append, ← List.append_assoc, List.append_assoc _ _ tail]
  have size : img.data.toList.length = img.size := Array.length_toList
  have total : 256 + d + 168 ≤ img.data.toList.length := by
    rw [bs, List.length_append, List.length_append, List.length_append, frontlen, leadlen, backlen]
    omega
  have low : 8 ≤ d := by
    have h : 25 + name.utf8ByteSize ≤ d := (align_size _ _).1
    omega
  have pre := lead_fields name a b t l (t+l) m (back ++ tail)
  dsimp only at pre
  rw [← bs] at pre
  obtain ⟨magic,cpu,kind,num,sz,s0,s1,vmt,l0,l1,vml,i0,i1⟩ := pre
  have endBytes : rdU32List (back ++ tail) =
      fun i => rdU32List img.data.toList (256 + d + i) := by
    funext i
    unfold rdU32List
    rw [bs, ← List.drop_drop, List.drop_left' (by rw [List.length_append,frontlen,leadlen]; omega :
      (front ++ lead.bytes.data.toList).length = 256 + d)]
  have post := link_fields n t u z tail
  dsimp only at post
  rw [endBytes] at post
  dsimp only [Nat.add_zero] at post
  obtain ⟨uuid,us,trie,ts,sym,ss,ns,dys,ds,build,bsize⟩ := post
  have vm := (align_size arm64PageSize (max 1 l)).2
  have limit : alignUp arm64PageSize (max 1 l) < 2^64 := by
    unfold arm64PageSize at *
    omega
  have vmPage := page (max 1 l) (by omega)
  obtain ⟨p,hp,hu,he,hl,ha,hn⟩ := scan (rdU32List img.data.toList) (rdU64List img.data.toList)
    img.data.toList.length d n low total
    ⟨s0,s1,by rw [vmt,wide _ (by omega)]; exact text.1,
      by rw [vmt,wide _ (by omega)]; exact text.2,l0,l1,
      by rw [vml,wide _ limit]; exact vmPage.1,
      by rw [vml,wide _ limit]; exact vmPage.2,i0,by rw [i1,narrow _ (by omega)]⟩
    ⟨uuid,us,trie,ts,sym,ss,by rw [ns,narrow _ count.2],dys,ds,build,bsize⟩
  have large : ¬img.data.toList.length < 32 := by omega
  have fitsCommands : ¬32 + m > img.data.toList.length := by omega
  have parsed : parseMachO64Dylib img = some p := by
    simp only [parseMachO64Dylib, large, ↓reduceIte, magic,cpu,kind,num,sz,
      narrow m (by omega), fitsCommands, beq_self_eq_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true]
    exact hp
  simp [checkStandaloneMachO64, parsed,hu,he,hl,ha,hn,count.1]

/-- The scanner checks the two segment alignments, command bounds,
    mandatory UUID and export trie, dependency count and symbol count. -/
theorem writeHostMachO64Dylib_certified (name : String) (xs : List MachOExport) (text : ByteArray)
    (count : 0 < xs.length ∧ xs.length < 2^32)
    (fits : (writeHostMachO64Dylib name xs text).size < 2^32) :
    checkStandaloneMachO64 (writeHostMachO64Dylib name xs text) = true := by
  let code := if text.size == 0 then ((CodeBuf.empty 4).pushU32LE 0xD65F03C0).bytes else text
  let d := alignUp 8 (25 + name.utf8ByteSize)
  let a := max defaultCodeStart (32 + 392 + d)
  let t := alignUp arm64PageSize (a + code.size)
  let link := linkEdit a xs
  let l := link.1.size
  let cmds := commands name xs.length a code.size t l link.2.1 link.2.2
  let tail := List.replicate (a - (32 + cmds.size)) (0 : UInt8) ++ code.data.toList ++
    List.replicate (t - (a + code.size)) 0 ++ link.1.data.toList
  let img := writeHostMachO64Dylib name xs text
  have bytes : img.data.toList = (dylibHeader (t+l) cmds.size).bytes.data.toList ++
      cmds.data.toList ++ tail := by
    simp only [img, writeHostMachO64Dylib, CodeBuf.zeros, CodeBuf.put,
      ByteArray.toList_data_append, Array.toList_replicate, tail, List.append_assoc]
    rfl
  have cmdslen : cmds.size = 224 + d + 168 := by
    unfold cmds commands
    rw [link_size, lead_size]
  have start : 32 + cmds.size ≤ a := by unfold a; omega
  have len : img.size = t + l := by
    have head : (dylibHeader (t+l) cmds.size).bytes.data.toList.length = 32 := rfl
    have endText : a + code.size ≤ t := (align_size _ _).1
    have length (x : ByteArray) : x.data.toList.length = x.size := Array.length_toList
    rw [← length img, bytes, List.length_append, List.length_append, head, length]
    simp only [tail, List.length_append, List.length_replicate, length]
    unfold l
    omega
  exact check_commands img name xs.length a code.size t l link.2.1 link.2.2 tail count
    (page _ (by omega)) fits len bytes

end Sinter.Object.MachO64Host
