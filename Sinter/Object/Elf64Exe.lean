/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Host
import Sinter.Object.DwarfUnwind

/-! Freestanding Linux x86-64 executables. One file-backed RX mapping and
    an explicit non-executable stack. Position-independent certified code
    starts on the second page. The loader needs no relocations. -/
set_option autoImplicit false
namespace Sinter.Object.Elf64Exe

open Sinter.Object.Elf64Host

def exeHeader (size : Nat) : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
  u16Bytes 2 ++ u16Bytes 62 ++ u32Bytes 1 ++ u64Bytes (base + startOff).toUInt64 ++
  u64Bytes 64 ++ u64Bytes 0 ++ u32Bytes 0 ++ u16Bytes 64 ++ u16Bytes 56 ++
  u16Bytes 2 ++ List.replicate 6 0 ++
  phdrBytes 1 5 0 base.toUInt64 size.toUInt64 size.toUInt64 4096 ++
  phdrBytes stackType.toUInt32 6 0 0 0 0 16 ++
  List.replicate (2 * 56) 0

/-- Only this two-record layout is admitted. In particular no third record
    can request an interpreter or dynamic relocation. -/
def checkStandaloneElf64Exe (img : ByteArray) : Bool :=
  let rd := rdByte img
  let entry := field rd 24 8
  let size := field rd 96 8
  let addr := field rd 80 8
  hasMagic rd && field rd 4 3 == 0x010102 && field rd 20 4 == 1 &&
  field rd 16 2 == 2 && field rd 18 2 == 62 && field rd 52 2 == 64 &&
  field rd 32 8 == 64 && field rd 54 2 == 56 && field rd 56 2 == 2 &&
  field rd 64 4 == 1 && field rd 68 4 == 5 && field rd 72 8 == 0 && addr == base &&
  size == img.size && field rd 104 8 == size && field rd 112 8 == 4096 &&
  field rd 120 4 == stackType && field rd 124 4 == 6 && field rd 152 8 == 0 && field rd 160 8 == 0 &&
  entry == base + startOff && decide (entry < addr + size) &&
  decide (codeOff < img.size) && decide (base + img.size ≤ 2^32)

/-- Both launch ABIs use the same symbolic encoder and relocation logic. -/
def startBytes (cfg : Launch) : Option (List UInt8) := do
  let b ← if cfg.output.isIO then NativePorts.X64Asm.start cfg else NativePorts.X64Asm.numericStart cfg
  return b.data.toList

-- Keep kernel evaluation of the mutation witnesses linear while copying
-- the certified text as a whole in the native writer.
private def appendTextList (pre : List UInt8) (code : ByteArray) : ByteArray :=
  ByteArray.mk ⟨pre ++ code.data.toList⟩

private def appendTextFast (pre : List UInt8) (code : ByteArray) : ByteArray :=
  ByteArray.mk ⟨pre⟩ ++ code

private def appendText (pre : List UInt8) (code : ByteArray) : ByteArray :=
  if code.size ≤ 256 then appendTextList pre code else appendTextFast pre code

private theorem appendText_eq : appendText = appendTextList := by
  funext pre code
  unfold appendText
  split
  · rfl
  · apply ByteArray.ext
    simp [appendTextList, appendTextFast]

/-- Reject unrepresentable addresses, missing callees and stack arguments
    before emitting any bytes. -/
def writeStandaloneElf64Exe (cfg : Launch) (code : ByteArray) : Option ByteArray := do
  guard (cfg.arity ≤ 5 && cfg.targets.all (· < code.size) &&
         base + codeOff + code.size ≤ 2^32)
  let start ← startBytes cfg
  let pre := exeHeader (codeOff + code.size) ++ start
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

private theorem header_length (n : Nat) : (exeHeader n).length = startOff := by
  simp only [exeHeader, List.length_append, programHeader_length]
  decide +kernel

/-- Direct writer theorem. The complete first page, including e_entry's
    stub, is followed immediately by the supplied code. Every embedded
    runtime address is representable and within the file mapping. -/
theorem writeStandaloneElf64Exe_sound (cfg : Launch) (code img : ByteArray)
    (w : writeStandaloneElf64Exe cfg code = some img) :
    (∃ start pad, startBytes cfg = some start ∧
      (exeHeader (codeOff + code.size)).length = startOff ∧
      startOff + start.length + pad = codeOff ∧
      img.data.toList = exeHeader (codeOff + code.size) ++ start ++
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
  have length : (appendText (exeHeader (codeOff + code.size) ++ start ++
      List.replicate (codeOff - (exeHeader (codeOff + code.size) ++ start).length) 0) code).size =
      codeOff + code.size := by
    have measure (pre : List UInt8) : (appendText pre code).size = pre.length + code.size := by
      rw [appendText_eq]
      change (pre ++ code.data.toList).length = _
      rw [List.length_append, Array.length_toList]
      rfl
    rw [measure, List.length_append, List.length_replicate, List.length_append, len]
    omega
  refine ⟨⟨start, codeOff - (exeHeader (codeOff + code.size) ++ start).length, hs, len, ?_, ?_⟩, length, ?_⟩
  · rw [List.length_append,len]
    omega
  · rw [appendText_eq]; rfl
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

/-- The ELF section directory lives outside the certified mapping.
The text section starts at the actual launch PC and includes the page gap. -/
private def buildWithSymbols (cfg : Launch) (code : ByteArray) (xs : DebugSym.Symbols) :
    Option ByteArray := do
  let img ← writeStandaloneElf64Exe cfg code
  guard (DebugSym.validRanges xs 0 code.size)
  let start ← startBytes cfg
  let names := #[("_start",0,start.length.toUInt64)] ++
    xs.map fun (name,off,len) => (name,off + (codeOff-startOff).toUInt64,len)
  DebugSym.emitElf64Symtab names img startOff (base+startOff) (img.size-startOff)

/-- Audit the final header, stub and exact text after adding the section
offsets. PT_LOAD covers the mapped prefix only. -/
def writeWithSymbols (cfg : Launch) (code : ByteArray) (xs : DebugSym.Symbols) :=
  (buildWithSymbols cfg code xs).filter fun img =>
    checkLaunch cfg code (img.extract 0 (codeOff + code.size))

theorem writeWithSymbols_certified {cfg : Launch} {code img : ByteArray} {xs : DebugSym.Symbols}
    (ok : writeWithSymbols cfg code xs = some img) :
    checkLaunch cfg code (img.extract 0 (codeOff + code.size)) = true ∧
      DebugSym.elfBounds img (xs.size+1) startOff (base+startOff) (codeOff+code.size-startOff) = true := by
  obtain ⟨raw,check⟩ := Option.filter_eq_some_iff.mp ok
  refine ⟨check,?_⟩
  simp only [buildWithSymbols, Option.bind_eq_bind, Option.bind_eq_some_iff] at raw
  obtain ⟨mapped,w,_,_,start,_,table⟩ := raw
  have size := (writeStandaloneElf64Exe_sound cfg code mapped w).2.1
  have bounds := (DebugSym.emitElf64Symtab_bounds table).1
  simpa only [size, Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Nat.add_comm 1] using bounds

open Sinter.Backend DebugSym DwarfUnwind

def gnuEhFrame : UInt32 := 0x6474e550

-- GNU strip lays the program headers immediately after the ELF header.
-- Keep all four records there, outside .text, so that rebuilding the
-- section directory cannot shift the stub out from under e_entry.
def debugPhOff := 64

private def segments (limit eh hdrLen frameEnd : Nat) : ByteArray :=
  let b := phdr (CodeBuf.empty 224) 1 5 0 base.toUInt64 limit.toUInt64 limit.toUInt64 4096
  let span := (frameEnd - eh).toUInt64
  let b := phdr b 1 4 eh.toUInt64 (base+eh).toUInt64 span span 4096
  let b := phdr b stackType.toUInt32 6 0 0 0 0 16
  (phdr b gnuEhFrame 4 eh.toUInt64 (base+eh).toUInt64 hdrLen.toUInt64 hdrLen.toUInt64 4).bytes

private def labels : ByteArray :=
  ("\x00.text\x00.symtab\x00.strtab\x00.shstrtab\x00.eh_frame_hdr\x00.eh_frame\x00" ++
    ".debug_line\x00.debug_info\x00.debug_abbrev\x00").toUTF8

/-- Keep the established two-segment, five-section contract as a
separate, replayable input to this extension. A read-only mapping
contains only the two unwind sections. Source data stays off-map. -/
private def extend (original : ByteArray) (limit eh : Nat) (t : Tables) (line : ByteArray) :
    Option ByteArray := do
  let dir := u64 original 40
  let names := u64 original (dir+256+24)
  let frame := eh + frameOff (u32 t.header 8)
  let lines := frame + t.frames.size
  let info := debugInfo (base+codeOff) (limit-codeOff)
  let unit := lines + line.size
  let abbrevOff := unit + info.size
  let sh := align 8 (abbrevOff + debugAbbrev.size)
  guard (limit ≤ names && names+labels.size ≤ eh && eh+t.header.size ≤ frame &&
    base + sh + 640 < 2^32)
  let ph := segments limit eh t.header.size lines
  let head : CodeBuf := {bytes := original.extract 0 64}
  let head := head.patchU32LE 40 sh.toUInt32
    |>.patchU32LE 56 (4 + 64*65536) |>.patchU32LE 60 (10 + 4*65536)
  let b := (CodeBuf.empty (sh+640)).put head.bytes |>.put ph
    |>.put (original.extract startOff names) |>.put labels |>.padTo eh
    |>.put t.header |>.padTo frame |>.put t.frames |>.put line
    |>.put info |>.put debugAbbrev |>.padTo sh
    |>.put (original.extract dir (dir+256))
  let b := shdr b 23 3 0 0 names labels.size 0 0 1 0
  let b := shdr b 33 1 2 (base+eh) eh t.header.size 0 0 4 0
  let b := shdr b 47 1 2 (base+frame) frame t.frames.size 0 0 8 0
  let b := shdr b 57 1 0 0 lines line.size 0 0 1 0
  let b := shdr b 69 1 0 0 unit info.size 0 0 1 0
  return (shdr b 81 1 0 0 abbrevOff debugAbbrev.size 0 0 1 0).bytes

def debugBounds (img original code : ByteArray) (eh : Nat) (t : Tables) : Bool :=
  let limit := codeOff + code.size
  let frame := eh + frameOff (u32 t.header 8)
  let stop := frame+t.frames.size
  let sh := u64 img 40
  let sym := u64 original (u64 original 40+128+24)
  let names := u64 original (u64 original 40+256+24)
  img.extract 0 40 == original.extract 0 40 && img.extract 48 56 == original.extract 48 56 &&
  sh+640 == img.size && u64 img 24 == base+startOff && u64 img 32 == debugPhOff &&
  u32 img 56 == 4 + 64*65536 && u32 img 60 == 10 + 4*65536 &&
  eh % 4096 == 0 && limit ≤ eh && stop ≤ sh &&
  img.extract debugPhOff startOff == segments limit eh t.header.size stop &&
  img.extract startOff codeOff == original.extract startOff codeOff &&
  img.extract sh (sh+256) == original.extract (u64 original 40) (u64 original 40+256) &&
  img.extract sym names == original.extract sym names &&
  u64 img (sh+320+24) == eh && u64 img (sh+320+32) == t.header.size &&
  u64 img (sh+384+24) == frame && u64 img (sh+384+32) == t.frames.size &&
  u32 img (debugPhOff+168) == gnuEhFrame.toNat &&
  u64 img (debugPhOff+176) == eh && u64 img (debugPhOff+184) == base+eh &&
  u64 img (debugPhOff+200) == t.header.size &&
  img.extract codeOff limit == code &&
  img.extract eh (eh+t.header.size) == t.header && img.extract frame stop == t.frames

def lineOff (img : ByteArray) := u64 img (u64 img 40+448+24)

private def packageDebug (original code : ByteArray) (stub : List UInt8) (ps : Array Procedure)
    (rows : Array LineRow) : Option ByteArray := do
  let eh := align 4096 (original.size + labels.size)
  let t ← DwarfUnwind.emit (base+eh) ps
  let line ← debugLine rows
  (extend original (codeOff+code.size) eh t line).filter fun img =>
    debugBounds img original code eh t &&
    img.extract startOff (startOff+stub.length) == ByteArray.mk ⟨stub⟩ &&
    lineOff img == eh + frameOff ps.size + t.frames.size &&
    u64 img (u64 img 40+448+32) == line.size &&
    img.extract (lineOff img) (lineOff img+line.size) == line

/-- Freestanding Linux CLI executables take this path. The original image must
pass the ordinary launch and symbol checks before adding the new
segments. The initial frame has no caller at process entry. -/
def writeWithDebug (cfg : Launch) (code : ByteArray) (xs : Symbols)
    (m : Ir.SinterModule) (wit : X64.X64ModWitness) (heap : Bool)
    (sources : Sources := {}) (runtime := 0) (jobs := 1) : Option ByteArray := do
  let original ← writeWithSymbols cfg code xs
  let stub ← startBytes cfg
  guard (startOff+stub.length ≤ codeOff)
  let (ps,rows) ← DwarfUnwind.layout m wit code xs heap (cfg.arity != 0)
    (base+codeOff) sources runtime jobs
  let root : Procedure := ⟨base+startOff,stub.length,⟨#[7,16]⟩⟩
  packageDebug original code stub (#[root] ++ ps) rows

theorem writeWithDebug_serial (cfg : Launch) (code : ByteArray) (xs : Symbols)
    (m : Ir.SinterModule) (wit : X64.X64ModWitness) (heap : Bool)
    (sources : Sources) (runtime jobs : Nat) :
    writeWithDebug cfg code xs m wit heap sources runtime jobs =
    writeWithDebug cfg code xs m wit heap sources runtime := by
  unfold writeWithDebug
  rw [DwarfUnwind.layout_serial m wit code xs heap (cfg.arity != 0) (base+codeOff) sources runtime jobs]

theorem writeWithDebug_certified {cfg : Launch} {code img : ByteArray} {xs : Symbols}
    {m : Ir.SinterModule} {wit : X64.X64ModWitness} {heap : Bool}
    {sources : Sources} {runtime jobs : Nat}
    (h : writeWithDebug cfg code xs m wit heap sources runtime jobs = some img) :
    img.extract codeOff (codeOff+code.size) = code ∧
    ∃ stub original eh body ps t rows line, startBytes cfg = some stub ∧
      img.extract startOff (startOff+stub.length) = ByteArray.mk ⟨stub⟩ ∧
      writeWithSymbols cfg code xs = some original ∧
      checkLaunch cfg code (original.extract 0 (codeOff+code.size)) = true ∧
      DwarfUnwind.layout m wit code xs heap (cfg.arity != 0) (base+codeOff) sources runtime =
        some (body,rows) ∧
      ps = #[⟨base+startOff,stub.length,⟨#[7,16]⟩⟩] ++ body ∧
      DwarfUnwind.emit (base+eh) ps = some t ∧ debugBounds img original code eh t = true ∧
      u32 img (debugPhOff+168) = gnuEhFrame.toNat ∧
      debugLine rows = some line ∧ img.extract (lineOff img) (lineOff img+line.size) = line ∧
      img.extract eh (eh+t.header.size) = t.header ∧
      img.extract (eh+frameOff ps.size) (eh+frameOff ps.size+t.frames.size) = t.frames := by
  rw [writeWithDebug_serial] at h
  simp only [writeWithDebug, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨orig,plain,stub,start,_,_,⟨ps,rows⟩,layoutEq,pack⟩ := h
  simp only [packageDebug, Option.bind_eq_bind, Option.bind_eq_some_iff] at pack
  obtain ⟨t,emitted,line,lines,filtered⟩ := pack
  have checked := (Option.filter_eq_some_iff.mp filtered).2
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at checked
  obtain ⟨ok,stubEq,_,_,lineEq⟩ := checked
  have fields := ok
  simp only [debugBounds, Bool.and_eq_true, beq_iff_eq] at fields
  refine ⟨fields.1.1.2,stub,orig,_,ps,_,t,rows,line,start,stubEq,plain,
    (writeWithSymbols_certified plain).1,layoutEq,rfl,emitted,ok,
    fields.1.1.1.1.1.1.2,lines,lineEq,fields.1.2,?_⟩
  rw [← (ehFrame_certified emitted).2.2.2.1]
  exact fields.2

-- Return the tagged value 42. Both runtime slots are no-op returns
-- in this allocation-free container witness.
open Sinter.Backend X64 in
private def sampleCode : ByteArray :=
  (encRet.write ((encMov64ri rax 85).write (CodeBuf.empty 6))).bytes
def sampleLaunch : Launch := ⟨0,.scalar,0,5,5,5,5,none,false⟩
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
