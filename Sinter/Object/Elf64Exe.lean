/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Host
import ZellicX86.Spec.Decode.Decode
import Sinter.Object.LinuxPort

/-! Freestanding Linux x86-64 executables. One file-backed RX mapping and
    an explicit non-executable stack. Position-independent certified code
    starts on the second page. The loader needs no relocations. -/
set_option autoImplicit false
namespace Sinter.Object.Elf64Exe

open ZellicX86 Sinter.Object.Elf64Host

def base : Nat := 0x400000
def startOff : Nat := 64 + 2 * 56
def codeOff : Nat := 4096
def stackType : Nat := 0x6474e551

inductive Output where
  | scalar | pair | bytes | io (unit : Bool)
  deriving DecidableEq, Repr, Inhabited

def Output.isIO : Output → Bool
  | .io _ => true
  | _ => false

structure ProcessLayout where
  port : Nat
  arrayAlloc : Nat
  arrayPrepare : Nat
  alloc : Nat
  deriving Repr

/-- Offsets are relative to the same checked x86 text, never symbol names
    supplied by the command line. -/
structure Launch where
  arity : Nat
  output : Output
  entry : Nat
  drop : Nat
  drain : Nat
  add : Nat
  mul : Nat
  process : Option ProcessLayout := none
  deriving Repr

def Launch.targets (c : Launch) : List Nat :=
  [c.entry,c.drop,c.drain] ++ match c.process with
  | none => [c.add,c.mul]
  | some p => [p.port,p.arrayAlloc,p.arrayPrepare,p.alloc]

private def header (size : Nat) : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
  u16Bytes 2 ++ u16Bytes 62 ++ u32Bytes 1 ++ u64Bytes (base + startOff).toUInt64 ++
  u64Bytes 64 ++ u64Bytes 0 ++ u32Bytes 0 ++ u16Bytes 64 ++ u16Bytes 56 ++
  u16Bytes 2 ++ List.replicate 6 0 ++
  phdrBytes 1 5 0 base.toUInt64 size.toUInt64 size.toUInt64 4096 ++
  phdrBytes stackType.toUInt32 6 0 0 0 0 16

/-- Only this two-record layout is admitted. In particular no third record
    can request an interpreter or dynamic relocation. -/
def checkStandaloneElf64Exe (img : ByteArray) : Bool :=
  let rd := rdByte img
  let h := ElfHeader.read rd
  let p := Phdr.read rd 64
  let s := Phdr.read rd 120
  elfMagic rd && leNat rd 4 3 == 0x010102 && leNat rd 20 4 == 1 &&
  h.type == ET_EXEC && h.machine == EM_X86_64 && leNat rd 52 2 == 64 &&
  h.phoff == 64 && h.phentsize == phdrSize && h.phnum == 2 &&
  p.type == PT_LOAD && p.flags == 5 && p.offset == 0 && p.vaddr == base &&
  p.filesz == img.size && p.memsz == p.filesz && leNat rd 112 8 == 4096 &&
  s.type == stackType && s.flags == 6 && s.filesz == 0 && s.memsz == 0 &&
  h.entry == base + startOff && decide (h.entry < p.vaddr + p.filesz) &&
  decide (codeOff < img.size) && decide (base + img.size ≤ 2^32)

theorem checkStandaloneElf64Exe_sound (img : ByteArray)
    (ok : checkStandaloneElf64Exe img = true) :
    let rd := rdByte img
    let h := ElfHeader.read rd
    let p := Phdr.read rd h.phoff
    elfMagic rd = true ∧ h.type = ET_EXEC ∧ h.machine = EM_X86_64 ∧
    h.phentsize = 56 ∧ h.phnum = 2 ∧ h.phoff = 64 ∧
    (readPhdrs rd h.phoff h.phnum).map Phdr.type = [PT_LOAD, stackType] ∧
    p.flags = 5 ∧ p.offset = 0 ∧ p.filesz = img.size ∧ p.memsz = img.size ∧
    p.vaddr + startOff = h.entry ∧ h.entry < p.vaddr + p.filesz ∧
    p.offset + (h.entry - p.vaddr) < img.size := by
  simp only [checkStandaloneElf64Exe, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    and_assoc] at ok
  obtain ⟨mg, _, _, ty, arch, _, off, sz, cnt, load, rx, zero, addr, fs, ms, _,
    stack, _, _, _, entry, bound, _, _⟩ := ok
  dsimp only
  rw [off, cnt]
  refine ⟨mg, ty, arch, sz, rfl, rfl, ?_, rx, zero, fs, ms.trans fs, ?_, bound, ?_⟩
  · rw [← load, ← stack]; rfl
  · rw [addr, entry]
  · omega

#trjitt_verify_axioms checkStandaloneElf64Exe_sound

/-! Small local assembler. All branch displacements refer to the byte
    after the embedded rel32. Calls into the checked text use a fixed
    zero-extended 32-bit address, independently of the stub length. -/
private inductive Label where
  | arg | digit | parsed | invalid | fail | done | decimal | more
  | write | retry | copy | flush | released
  | slowDigit | advance | boxed | quotient | column | sendDigits
  deriving DecidableEq

private inductive Part where
  | bytes (bs : List UInt8)
  | mark (l : Label)
  | branch (op : List UInt8) (l : Label)

private def width : Part → Nat
  | .bytes bs => bs.length
  | .mark _ => 0
  | .branch op _ => op.length + 4

private def link (parts : List Part) : Option (List UInt8) := do
  let mut labels := []
  let mut pc := 0
  for part in parts do
    if let .mark l := part then
      if (labels.lookup l).isSome then return ← none
      labels := (l,pc) :: labels
    pc := pc + width part
  guard (startOff + pc ≤ codeOff)
  let mut chunks := []
  let mut pos := 0
  for part in parts do
    match part with
    | .mark _ => pure ()
    | .bytes bs => chunks := bs :: chunks
    | .branch op l =>
      let dst ← labels.lookup l
      let next := pos + op.length + 4
      chunks := (op ++ u32Bytes (dst.toUInt32 - next.toUInt32)) :: chunks
    pos := pos + width part
  return chunks.reverse.flatten

private def callText (off : Nat) : Part :=
  .bytes ([0xb8] ++ u32Bytes (base + codeOff + off).toUInt32 ++ [0xff,0xd0])

-- mmap(NULL, capacity, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)
-- The kernel zeroes fresh anonymous pages, including the control block.
-- Linux x86-64 syscall errors lie in [-4095, -1], i.e. unsigned rax > -4096 (0xfffffffffffff000).
private def arena (disp : UInt8) (capacity : UInt32) : List Part :=
  [.bytes ([0x31,0xff,0xbe] ++ u32Bytes capacity ++
    [0xba,3,0,0,0, 0x41,0xba,0x22,0,0,0, 0x49,0xc7,0xc0,0xff,0xff,0xff,0xff,
     0x45,0x31,0xc9, 0xb8,9,0,0,0, 0x0f,0x05, 0x48,0x3d,0x00,0xf0,0xff,0xff]),
   .branch [0x0f,0x87] .fail,
   .bytes [0x48,0x89,0x44,0x24,disp,            -- base
           0x48,0x89,0x74,0x24,disp+16,        -- size
           0x48,0xff,0xce, 0x48,0x89,0x74,0x24,disp+8, -- mask
           0x48,0x89,0x7c,0x24,disp+24]]       -- reserved = 0

-- r12 = original stack, r13 = argument index, r14 = cursor, r15 = Nat.
-- Keep the accumulator tagged. The slow edge transfers it to the same
-- consuming multiply/add procedures as a compiled Lean expression.
private def parseArgs (cfg : Launch) : List Part :=
  if cfg.arity == 0 then [] else
  [.bytes [0x45,0x31,0xed], .mark .arg,
   .bytes [0x4f,0x8b,0x74,0xec,0x10, 0x41,0xbf,1,0,0,0, 0x41,0x80,0x3e,0],
   .branch [0x0f,0x84] .invalid,
   .mark .digit, .bytes [0x41,0x0f,0xb6,0x16, 0x85,0xd2],
   .branch [0x0f,0x84] .parsed,
   .bytes [0x83,0xea,48, 0x83,0xfa,9], .branch [0x0f,0x87] .invalid,
   .bytes [0x41,0xf6,0xc7,1], .branch [0x0f,0x84] .slowDigit,
   .bytes ([0x48,0xb8] ++ u64Bytes (2*((2^62-10)/10)+1 : Nat).toUInt64 ++
     [0x49,0x39,0xc7]), .branch [0x0f,0x87] .slowDigit,
   .bytes [0x4d,0x6b,0xff,10, 0x4d,0x8d,0x7c,0x57,0xf7], .branch [0xe9] .advance,
   .mark .slowDigit,
   .bytes [0x48,0x89,0xe7, 0x4c,0x89,0xfe, 0xba,21,0,0,0], callText cfg.mul,
   .bytes [0x48,0x89,0xe7, 0x48,0x89,0xc6, 0x41,0x0f,0xb6,0x16,
           0x8d,0x54,0x12,0xa1], callText cfg.add, .bytes [0x49,0x89,0xc7],
   .mark .advance, .bytes [0x49,0xff,0xc6], .branch [0xe9] .digit,
   .mark .parsed, .bytes [0x4e,0x89,0x7c,0xec,64, 0x49,0xff,0xc5, 0x49,0x83,0xfd,cfg.arity.toUInt8],
   .branch [0x0f,0x82] .arg]

-- The result lives in r12 across helpers. Check object extent before
-- reading the two fields or the array size and capacity.
private def objectBase : List Part :=
  [.bytes [0x49,0x81,0xfc,128,0,0,0], .branch [0x0f,0x82] .fail,
   .bytes [0x41,0xf6,0xc4,7], .branch [0x0f,0x85] .fail,
   .bytes ([0x49,0x81,0xfc] ++ u32Bytes (0x4000000-24)), .branch [0x0f,0x87] .fail,
   .bytes [0x4c,0x8b,0x2c,0x24, 0x4d,0x01,0xe5]] -- r13 = heap + offset

private def separator (byte : UInt8) : List Part :=
  [.bytes [0x48,0x8d,0x74,0x24,120, 0xc6,0x06,byte, 0xba,1,0,0,0], .branch [0xe8] .write]

private def printNumbers (pair : Bool) : List Part :=
  [.bytes [0x48,0x8b,0x1c,0x24]] ++ -- rbx = heap base
  (if pair then objectBase ++
    [.bytes [0x49,0x8b,0x45,8], .branch [0xe8] .decimal] ++ separator 32 ++
    [.bytes [0x49,0x8b,0x45,16]]
   else [.bytes [0x4c,0x89,0xe0]]) ++
  [.branch [0xe8] .decimal] ++ separator 10

-- Array UInt8 / ByteArray stores one tagged word per element. Pack into
-- a 4096-byte scratch buffer without changing the RC-visible array.
private def printBytes : List Part :=
  objectBase ++
  [.bytes [0x4d,0x8b,0x75,8, 0x4d,0x3b,0x75,16], .branch [0x0f,0x87] .fail,
   .bytes ([0xb8] ++ u32Bytes (0x4000000-24) ++ [0x4c,0x29,0xe0,0x48,0xc1,0xe8,3,
           0x49,0x39,0xc6]), .branch [0x0f,0x87] .fail,
   .bytes [0x49,0x83,0xc5,24, 0x31,0xd2, 0x4d,0x85,0xf6], .branch [0x0f,0x84] .released,
   .mark .copy, .bytes [0x49,0x8b,0x45,0, 0x48,0xd1,0xe8], .branch [0x0f,0x83] .fail,
   .bytes [0x88,0x84,0x14,128,0,0,0, 0x49,0x83,0xc5,8, 0xff,0xc2, 0x49,0xff,0xce],
   .branch [0x0f,0x84] .flush, .bytes [0x81,0xfa,0,16,0,0], .branch [0x0f,0x82] .copy,
   .mark .flush, .bytes [0x48,0x8d,0xb4,0x24,128,0,0,0], .branch [0xe8] .write,
   .bytes [0x4d,0x85,0xf6], .branch [0x0f,0x85] .copy, .mark .released]

private def helpers : List Part :=
  [-- Tail-call write with one unsigned decimal. The call pushes eight
   -- bytes, leaving 24 free bytes below rsp+128 for a small result.
   .mark .decimal, .bytes [0xa8,1], .branch [0x0f,0x84] .boxed,
   .bytes [0x48,0xd1,0xe8, 0x48,0x8d,0xb4,0x24,128,0,0,0, 0x49,0x89,0xf0,
           0xb9,10,0,0,0], .mark .more,
   .bytes [0x31,0xd2, 0x48,0xf7,0xf1, 0x80,0xc2,48, 0x48,0xff,0xce,
           0x88,0x16, 0x48,0x85,0xc0], .branch [0x0f,0x85] .more, .branch [0xe9] .sendDigits,
   -- Validate offset, tag, scan count and extent before copying the limbs.
   .mark .boxed, .bytes [0x48,0x3d,128,0,0,0], .branch [0x0f,0x82] .fail,
   .bytes [0xa8,7], .branch [0x0f,0x85] .fail,
   .bytes ([0xba] ++ u32Bytes (0x4000000-24) ++ [0x48,0x29,0xc2]), .branch [0x0f,0x82] .fail,
   .bytes [0x48,0xc1,0xea,3, 0x4c,0x8d,0x34,0x03, 0x41,0x81,0x7e,4,0xfb,0xff,0,0],
   .branch [0x0f,0x85] .fail,
   .bytes [0x4d,0x8b,0x7e,8, 0x4d,0x85,0xff], .branch [0x0f,0x84] .fail,
   .bytes [0x4d,0x3b,0x7e,16], .branch [0x0f,0x87] .fail,
   .bytes [0x49,0x39,0xd7], .branch [0x0f,0x87] .fail,
   -- mmap 8 bytes of scratch and at most 20 decimal digits per limb.
   -- r14 = source, r15 = limb count. Keep aliases and pair fields intact.
   .bytes [0x31,0xff, 0x49,0x6b,0xf7,28, 0xba,3,0,0,0, 0x41,0xba,0x22,0,0,0,
           0x49,0xc7,0xc0,0xff,0xff,0xff,0xff, 0x45,0x31,0xc9, 0xb8,9,0,0,0,
           0x0f,0x05, 0x48,0x3d,0x00,0xf0,0xff,0xff], .branch [0x0f,0x87] .fail,
   .bytes [0x4c,0x8d,0x04,0x30, 0x49,0x89,0xc1, 0x48,0x89,0xc7, 0x49,0x8d,0x76,24,
           0x4c,0x89,0xf9, 0xf3,0x48,0xa5, 0x4c,0x89,0xc6, 0xb9,10,0,0,0],
   -- r9 = copy, r8 = decimal end, rsi = next digit, r15 = live words.
   .mark .quotient, .bytes [0x4d,0x89,0xfa, 0x31,0xd2],
   .mark .column, .bytes [0x49,0xff,0xca, 0x4b,0x8b,0x04,0xd1, 0x48,0xf7,0xf1,
                          0x4b,0x89,0x04,0xd1, 0x4d,0x85,0xd2], .branch [0x0f,0x85] .column,
   .bytes [0x80,0xc2,48, 0x48,0xff,0xce, 0x88,0x16, 0x4b,0x83,0x7c,0xf9,0xf8,0],
   .branch [0x0f,0x85] .quotient,
   .bytes [0x49,0xff,0xcf], .branch [0x0f,0x85] .quotient,
   .mark .sendDigits, .bytes [0x4c,0x89,0xc2, 0x48,0x29,0xf2],
   -- SYS_write. Retry EINTR, advance after a short write, fail on no progress.
   .mark .write, .bytes [0xbf,1,0,0,0], .mark .retry,
   .bytes [0xb8,1,0,0,0, 0x0f,0x05, 0x48,0x83,0xf8,0xfc], .branch [0x0f,0x84] .retry,
   .bytes [0x48,0x3d,0x00,0xf0,0xff,0xff], .branch [0x0f,0x87] .fail,
   .bytes [0x48,0x85,0xc0], .branch [0x0f,0x84] .fail,
   .bytes [0x48,0x39,0xd0], .branch [0x0f,0x87] .fail,
   .bytes [0x48,0x01,0xc6, 0x48,0x29,0xc2], .branch [0x0f,0x85] .retry, .bytes [0xc3],
   .mark .invalid, .bytes [0xbf,2,0,0,0], .branch [0xe9] .done,
   .mark .fail, .bytes [0xbf,1,0,0,0],
   .mark .done, .bytes [0xb8,231,0,0,0, 0x0f,0x05, 0x0f,0x0b]]

/-- Process startup passes runtime entry addresses after the two views.
    Walk argv from its last string to argv[1], leaving argv[0] out. The
    list is transferred to the entry. Its owned result stays live until
    the exit code has been extracted. -/
private def processStart (cfg : Launch) (p : ProcessLayout) (unit : Bool) : Option (List UInt8) := do
  guard (cfg.arity ≤ 1)
  let table := ([p.arrayAlloc,p.arrayPrepare,p.alloc,cfg.drop].zipIdx.map fun (off,i) =>
    Part.bytes ([0xb8] ++ u32Bytes (base + codeOff + off).toUInt32 ++
      [0x48,0x89,0x44,0x24,(64+8*i).toUInt8]))
  let args := if cfg.arity == 0 then [] else
    [Part.bytes [0x48,0x89,0xe7, 0xbe,8,0,0,0, 0x4c,0x89,0xe2],
     callText p.port, .bytes [0x48,0x89,0xc6]]
  link ([.bytes [0x49,0x89,0xe4, 0x48,0x81,0xec,128,0,0,0]] ++
    arena 0 0x20000000 ++
    [.bytes [0x48,0xc7,0x00,128,0,0,0, 0x48,0xff,0xc6, 0x48,0x89,0x70,8]] ++
    arena 32 0x1000000 ++ table ++ args ++
    [.bytes [0x48,0x89,0xe7], callText cfg.entry,
     .bytes [0x48,0x89,0xc6, 0x48,0x8b,0x14,0x24, 0x48,0x01,0xc2,
             0x41,0xbc,1,0,0,0, 0x66,0x83,0x7a,4,0],
     .branch [0x0f,0x85] .released,
     .bytes (if unit then [0x45,0x31,0xe4] else [0x4c,0x8b,0x62,8, 0x49,0xd1,0xec]),
     .mark .released, .bytes [0x48,0x89,0xe7], callText cfg.drop,
     .bytes [0x48,0x89,0xe7, 0x48,0xc7,0xc6,0xff,0xff,0xff,0xff], callText cfg.drain,
     .bytes [0x48,0x8b,0x04,0x24, 0x48,0x83,0x78,16,0], .branch [0x0f,0x85] .fail,
     .bytes [0x44,0x89,0xe7], .branch [0xe9] .done] ++ helpers)

def startBytes (cfg : Launch) : Option (List UInt8) := do
  if let .io unit := cfg.output then return ← processStart cfg (← cfg.process) unit
  guard cfg.process.isNone
  let loads : List (List UInt8) :=
    [[0x48,0x8b,0x74,0x24,64], [0x48,0x8b,0x54,0x24,72], [0x48,0x8b,0x4c,0x24,80],
     [0x4c,0x8b,0x44,0x24,88], [0x4c,0x8b,0x4c,0x24,96]]
  let output := match cfg.output with
    | .scalar => printNumbers false
    | .pair => printNumbers true
    | .bytes => printBytes
    | .io _ => []
  link ([.bytes [0x49,0x89,0xe4, 0x48,0x81,0xec,0x80,0x10,0,0,
                 0x49,0x83,0x3c,0x24,(cfg.arity+1).toUInt8], .branch [0x0f,0x85] .invalid] ++
    arena 0 0x4000000 ++
    [.bytes [0x48,0xc7,0x00,128,0,0,0, 0x48,0xff,0xc6, 0x48,0x89,0x70,8]] ++
    arena 32 0x400000 ++ parseArgs cfg ++ [.bytes [0x48,0x89,0xe7], .bytes (loads.take cfg.arity).flatten,
    callText cfg.entry, .bytes [0x49,0x89,0xc4]] ++ output ++
    [.bytes [0x48,0x89,0xe7, 0x4c,0x89,0xe6], callText cfg.drop] ++
    [.bytes [0x48,0x89,0xe7, 0x48,0xc7,0xc6,0xff,0xff,0xff,0xff], callText cfg.drain,
     .bytes [0x48,0x8b,0x04,0x24, 0x48,0x83,0x78,16,0], .branch [0x0f,0x85] .fail,
     .bytes [0x31,0xff], .branch [0xe9] .done] ++ helpers)

-- Keep kernel evaluation of the mutation witnesses linear while copying
-- the certified text as a whole in the native writer.
private def appendText (pre : List UInt8) (code : ByteArray) : ByteArray :=
  ByteArray.mk ⟨pre ++ code.data.toList⟩

private def appendTextFast (pre : List UInt8) (code : ByteArray) : ByteArray :=
  ByteArray.mk ⟨pre⟩ ++ code

@[csimp] private theorem appendText_eq : appendText = appendTextFast := by
  funext pre code
  apply ByteArray.ext
  simp [appendText, appendTextFast]

#trjitt_verify_axioms appendText_eq

/-- Reject unrepresentable addresses, missing callees and stack arguments
    before emitting any bytes. -/
def writeStandaloneElf64Exe (cfg : Launch) (code : ByteArray) : Option ByteArray := do
  guard (cfg.arity ≤ 5 && cfg.targets.all (· < code.size) &&
         base + codeOff + code.size ≤ 2^32)
  let start ← startBytes cfg
  let pre := header (codeOff + code.size) ++ start
  guard (pre.length ≤ codeOff)
  return appendText (pre ++ List.replicate (codeOff - pre.length) 0) code

open Sinter.Backend in
private theorem programHeader_length (k fl : UInt32) (off addr file mem align : UInt64) :
    (phdrBytes k fl off addr file mem align).length = 56 := by
  have word (b : CodeBuf) (x : UInt32) : (b.pushU32LE x).size = b.size + 4 := by
    simp [CodeBuf.size, CodeBuf.pushU32LE, CodeBuf.push4, Nat.add_assoc]
  have double (b : CodeBuf) (x : UInt64) : (b.pushU64LE x).size = b.size + 8 := by
    rw [CodeBuf.pushU64LE, word, word, Nat.add_assoc]
  rw [phdrBytes, Array.length_toList]
  change ((CodeBuf.empty 56).pushU32LE k |>.pushU32LE fl |>.pushU64LE off
    |>.pushU64LE addr |>.pushU64LE addr |>.pushU64LE file |>.pushU64LE mem
    |>.pushU64LE align).size = 56
  simp only [double, word]
  rfl

private theorem header_length (n : Nat) : (header n).length = startOff := by
  simp only [header, List.length_append, programHeader_length]
  decide +kernel

/-- Direct writer theorem. The complete first page, including e_entry's
    stub, is followed immediately by the supplied code. Every embedded
    runtime address is representable and within the file mapping. -/
theorem writeStandaloneElf64Exe_sound (cfg : Launch) (code img : ByteArray)
    (w : writeStandaloneElf64Exe cfg code = some img) :
    (∃ start pad, startBytes cfg = some start ∧
      (header (codeOff + code.size)).length = startOff ∧
      startOff + start.length + pad = codeOff ∧
      img.data.toList = header (codeOff + code.size) ++ start ++
        List.replicate pad 0 ++ code.data.toList) ∧
    img.size = codeOff + code.size ∧
    ∀ off ∈ cfg.targets, base + codeOff + off < base + img.size ∧
      base + codeOff + off < 2^32 := by
  have len := header_length (codeOff + code.size)
  simp only [writeStandaloneElf64Exe, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at w
  obtain ⟨u,h,start,hs,v,fits,rfl⟩ := w
  cases u
  cases v
  have unguard (p : Prop) [Decidable p] (a : (guard p : Option Unit) = some ()) : p := by
    by_cases hp : p
    · exact hp
    · simp [guard, hp] at a
  have h := unguard _ h
  have fits := unguard _ fits
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨_,bounds⟩,limit⟩ := h
  rw [List.length_append,len] at fits
  have length : (appendText (header (codeOff + code.size) ++ start ++
      List.replicate (codeOff - (header (codeOff + code.size) ++ start).length) 0) code).size =
      codeOff + code.size := by
    have measure (pre : List UInt8) : (appendText pre code).size = pre.length + code.size := by
      change (pre ++ code.data.toList).length = _
      rw [List.length_append, Array.length_toList]
      rfl
    rw [measure, List.length_append, List.length_replicate, List.length_append, len]
    omega
  refine ⟨⟨start, _, hs, len, ?_, rfl⟩, length, ?_⟩
  · rw [List.length_append,len]
    omega
  · intro off h
    have := bounds off h
    omega


/-- Replay the startup template and tie the loaded text to the bytes that
    passed the native checker. -/
def checkLaunch (cfg : Launch) (code img : ByteArray) : Bool :=
  checkStandaloneElf64Exe img && cfg.arity ≤ 5 &&
  cfg.targets.all (· < code.size) &&
  img.size == codeOff + code.size &&
  img.extract codeOff img.size == code &&
  match startBytes cfg with
  | none => false
  | some start => img.extract startOff (startOff + start.length) == ByteArray.mk ⟨start⟩

set_option maxRecDepth 8192 in
/-- The template at e_entry and the certified payload are both present
    verbatim. All embedded call targets name file-backed code. -/
theorem checkLaunch_sound (cfg : Launch) (code img : ByteArray)
    (ok : checkLaunch cfg code img = true) :
    checkStandaloneElf64Exe img = true ∧ cfg.arity ≤ 5 ∧
    img.extract codeOff img.size = code ∧
    (∀ off ∈ cfg.targets,
      base + codeOff + off < base + img.size ∧ base + codeOff + off < 2^32) ∧
    ∃ start, startBytes cfg = some start ∧
      img.extract startOff (startOff + start.length) = ByteArray.mk ⟨start⟩ := by
  simp only [checkLaunch, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at ok
  obtain ⟨hdr, arity, bounds, len, payload, tpl⟩ := ok
  refine ⟨hdr, arity, payload, ?_, ?_⟩
  · have limit : base + img.size ≤ 2^32 := by
      simp only [checkStandaloneElf64Exe, Bool.and_eq_true, decide_eq_true_eq] at hdr
      exact hdr.2
    intro off h
    simp only [List.all_eq_true, decide_eq_true_eq] at bounds
    have := bounds off h
    omega
  · cases h : startBytes cfg with
    | none => rw [h] at tpl; cases tpl
    | some start =>
      rw [h] at tpl
      exact ⟨start,rfl,beq_iff_eq.mp tpl⟩

#trjitt_verify_axioms checkLaunch_sound

-- Return the tagged value 42. Both runtime slots are no-op returns
-- in this allocation-free container witness.
private def sampleCode : ByteArray := ByteArray.mk ⟨[0xb8,85,0,0,0,0xc3]⟩
private def sampleLaunch : Launch := ⟨0,.scalar,0,5,5,5,5,none⟩
private def fixture : ByteArray :=
  (writeStandaloneElf64Exe sampleLaunch sampleCode).getD ByteArray.empty

private def mutate (i : Nat) (b : UInt8) : ByteArray :=
  ByteArray.mk ⟨fixture.data.toList.set i b⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- #tooth. Substitute PT_INTERP or PT_DYNAMIC for the load segment.
    Setting e_entry[1] to 0x20 puts it past the file-backed mapping. -/
theorem tooth_static_exe :
    checkStandaloneElf64Exe fixture = true ∧
    checkStandaloneElf64Exe (mutate 64 3) = false ∧
    checkStandaloneElf64Exe (mutate 64 2) = false ∧
    checkStandaloneElf64Exe (mutate 25 0x20) = false ∧
    writeStandaloneElf64Exe { sampleLaunch with entry := 6 } sampleCode = none :=
  by decide +kernel

#trjitt_verify_axioms tooth_static_exe

private def baseFeat : Features := {
  ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
  avx := false, avx512f := false, apx := false, pku := false, nx := true,
  la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
  avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
  fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
}

/-- Verify that every instruction in the emitted `_start` stub decodes cleanly under
    `ZellicX86.Decode.decode` and ends exactly at the stub length, and verify the Linux
    `IS_ERR_VALUE` boundary (`cmp rax, -4096; ja .fail`) accepts `0xfffffffffffff000`
    while rejecting `0xfffffffffffff001` (`-4095`) and `0xfffffffffffffff4` (`-ENOMEM`). -/
private def decodeAllStub (feat : Features) (bs : List UInt8) : Nat → Nat → Bool
  | 0, pos => pos == bs.length
  | fuel + 1, pos =>
    if pos == bs.length then true
    else
      let fetch (i : Nat) : Option Byte := (bs.drop (pos + i)).head?.map UInt8.toBitVec
      match Decode.decode feat fetch with
      | .ok inst =>
        if inst.len > 0 && pos + inst.len ≤ bs.length then
          decodeAllStub feat bs fuel (pos + inst.len)
        else false
      | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem startBytes_decodes_and_mmap_errno_exact :
    (match startBytes sampleLaunch, startBytes {sampleLaunch with arity := 2, output := .pair},
        startBytes {sampleLaunch with arity := 1, output := .bytes} with
     | some s0, some s1, some s2 =>
       decodeAllStub baseFeat s0 s0.length 0 &&
       decodeAllStub baseFeat s1 s1.length 0 &&
       decodeAllStub baseFeat s2 s2.length 0 &&
       -- Frame allocation 4224 = 0x1080 preserves 16-byte RSP alignment before `call rax`
       (4224 % 16 == 0) &&
       -- Linux mmap error check `cmp rax, -4096; ja .fail` (`48 3d 00 f0 ff ff 0f 87`)
       (match Decode.decode baseFeat (fun i => ([0x48,0x3d,0x00,0xf0,0xff,0xff].drop i).head?.map UInt8.toBitVec) with
        | .ok inst => (match inst.mn with | .cmp => inst.len == 6 | _ => false)
        | _ => false) &&
       -- Unsigned comparison `a > 0xfffffffffffff000`: accepts 0xfffffffffffff000 and 0x8000000000000000,
       -- rejects -4095 (0xfffffffffffff001) and -ENOMEM (-12)
       !((0xfffffffffffff000 : UInt64) > 0xfffffffffffff000) &&
       !((0x8000000000000000 : UInt64) > 0xfffffffffffff000) &&
       ((0xfffffffffffff001 : UInt64) > 0xfffffffffffff000) &&
       ((0xfffffffffffffff4 : UInt64) > 0xfffffffffffff000)
     | _, _, _ => false) = true := by decide +kernel

#trjitt_verify_axioms startBytes_decodes_and_mmap_errno_exact

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- #tooth. Supply an in-bounds process layout, then omit the port,
    point it just past the payload or add a second argument. -/
theorem tooth_process_launch :
    let p : ProcessLayout := ⟨0,1,2,3⟩
    let cfg := { sampleLaunch with arity := 1, output := .io false, process := some p }
    (writeStandaloneElf64Exe cfg sampleCode).isSome = true ∧
    writeStandaloneElf64Exe {cfg with process := none} sampleCode = none ∧
    writeStandaloneElf64Exe {cfg with process := some {p with port := 6}} sampleCode = none ∧
    writeStandaloneElf64Exe {cfg with arity := 2} sampleCode = none := by
  decide +kernel


end Sinter.Object.Elf64Exe
