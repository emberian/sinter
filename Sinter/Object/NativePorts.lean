/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.DebugSym
import Sinter.Backend.X64
import Sinter.Backend.Arm64
import Sinter.Perceus.ByteLayout
import Sinter.Perceus.ReturnABI
import Sinter.Runtime.FlightLayout
import Sinter.Object.Sha256

/-! Freestanding process code. Text arguments are packed UTF-8 byte
arrays. The SysV runtime table follows the two 32-byte arena headers.
Branch displacement, range checking and patching belong to CodeBuf. -/
set_option autoImplicit false
namespace Sinter.Object.Elf64Exe

def base : Nat := 0x400000
-- Reserve the largest program header table even in the two-header image.
-- Adding unwind information must leave the launch PC and .text fixed.
def startOff : Nat := 64 + 4 * 56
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
  profileHeap : Bool := false
  deriving Repr

def Launch.targets (c : Launch) : List Nat :=
  [c.entry,c.drop,c.drain] ++ match c.process with
  | none => [c.add,c.mul]
  | some p => [p.port,p.arrayAlloc,p.arrayPrepare,p.alloc]

end Sinter.Object.Elf64Exe

namespace Sinter.Object.NativePorts
open Sinter.Backend DebugSym

/-- Native launchers use anonymous, demand-paged mappings. The work view
    needs space for one pointer per distinct minimum-sized allocation.
    A single wide parent can enqueue all its children before another pop. -/
def heapBytes : Nat := 2^30
def workBytes : Nat := heapBytes / 2

/-- Capacity for a well-formed queue of distinct shells. The heap's first
    128 reserved bytes more than cover the work view's return-area prefix. -/
theorem work_capacity (queued : Nat) (fits : 128 + 16 * queued ≤ heapBytes) :
    Perceus.ReturnABI.dropBase.toNat + 8 * queued ≤ workBytes := by
  have h : Perceus.ReturnABI.dropBase.toNat = 48 := by decide
  unfold workBytes
  omega

namespace X64Asm
open X64

inductive Label where
  | port | success | failed | done | argv | argLoop
  | argSize | argSized | argEnd | nanos | fatal | append
  | decimal | digits | digitCopy | parseNat | parseLoop | length
  | charLoop | continuation | packPath | pathLoop | badPath | pathReady
  | openPath | reap | openRetry | openEnd | closeFd | writeFile
  | writeStream | writeReady | writeAll | writeRetry | wrote | writeError
  | readError | failClose | validate | normalize | utfReset | utfLoop
  | utfLead | notE0 | notED | notF0 | utfEnd | utfDrop
  | utfReturn | utfBad | utfReplace | skipInvalid | utfRestart | discard
  | openHandle | openMode | closeHandle | getFd | fdDone | allocBytes
  | readSome | readHandle | readCount | readDirect | returnArray | lineBuffer
  | haveBuffer | peek | peekDone | isEof | getLine | startLine
  | lineLoop | stdLine | lineSpan | copySpan | spanRoom | lineDone
  | badLine | readBinary | binStat | binAlloc | binLoop | binFull
  | binDone | mkdirOne | mkdirAt | mkdirAll | nextSlash | component
  | created | removeFile | unlinkRetry | statAt | statEnd | statPath
  | follow | trueResult | statError | buildMetadata | haveType | systemTime
  | readDir | dirBatch | dirRecord | dirName | rootReady | start
  | getpid | rename | renameRetry | chmod | chmodRetry
  | getEnv | envNext | envCmp | envFound | envLen | envCopy
  | realPath | cwd | absolute | slash | part | dots | popDir
  | ordinary | copyPart | inspect | readLink | linkEnd | splice | pushLink
  | canonical
  | parsed | invalid | slowDigit | advance | flush | boxed | quotient | column | sendDigits
  | released | exit | fault | recordHeap | recordWrite | recordDone | sentinel
  deriving DecidableEq, Repr

abbrev Block := Label × List Encoding

/-- Locate labels from instruction sizes, then patch each instruction in
its own buffer. This also bounds kernel reduction of the launch witnesses:
no branch copies a growing array of all the preceding instructions. -/
private def linkBlocks (blocks : List Block) : Option (ByteArray × List (Nat × Nat)) := do
  let mut labels := []
  let mut endPC := 0
  for (l,insns) in blocks do
    guard ((labels.lookup l.ctorIdx).isNone)
    labels := (l.ctorIdx,endPC) :: labels
    for e in insns do endPC := endPC + e.length
  let mut pc := 0
  let mut chunks := []
  for (_,insns) in blocks do
    for e in insns do
      let mut b := e.write (CodeBuf.empty e.length)
      for f in b.fixups do
        let .func i := f.target | failure
        let .rel32 := f.kind | failure
        guard (f.offset + 4 ≤ e.length)
        let d ← relative32 (pc + f.offset + 4) (← labels.lookup i)
        b := b.patchU32LE f.offset (Int32.ofInt d).toUInt32
      chunks := b.bytes.data.toList :: chunks
      pc := pc + e.length
  return (ByteArray.mk ⟨chunks.reverse.flatten⟩,labels)

def assemble (blocks : List Block) : Option ByteArray :=
  (linkBlocks blocks).map Prod.fst

private def rel (l : Label) := Encoding.fix (.func l.ctorIdx) .rel32
def call (l : Label) := Encoding.one 0xe8 ++ rel l
def jmp (l : Label) := Encoding.one 0xe9 ++ rel l
def jccOp (cc : UInt8) := Encoding.two 0x0f (0x80 + cc)
def jcc (cc : UInt8) (l : Label) := jccOp cc ++ rel l
def jo := jcc 0
def jb := jcc 2
def jae := jcc 3
def je := jcc 4
def jne := jcc 5
def jbe := jcc 6
def ja := jcc 7
def js := jcc 8
def jle := jcc 14

def syscall := Encoding.two 0x0f 0x05

/- Linux x86-64 kernel ABI. Arguments in rdi/rsi/rdx/r10/r8/r9, raw result
in rax, clobbering rcx and r11. Keep these independent of the synchronous
process selector table so a reactor needs neither its frame nor its heap. -/
namespace Linux

def invoke (nr : UInt64) := encMov64ri rax nr ++ syscall
def read := invoke 0
def write := invoke 1
def close := invoke 3
def connect := invoke 42
def getsockopt := invoke 55
def epollCreate := encMov64ri rdi 0x80000 ++ invoke 291
def epollCtl := invoke 233

/-- Wait with the thread's current signal mask. The fourth argument is
the timeout in milliseconds. A kernel sigset occupies eight bytes. -/
def epollPwait := encMov64ri r8 0 ++ encMov64ri r9 8 ++ invoke 281

-- NONBLOCK | CLOEXEC. A new timer starts disarmed on CLOCK_MONOTONIC.
def fdFlags : UInt64 := 0x80800
def timerfdCreate := encMov64ri rdi 1 ++ encMov64ri rsi fdFlags ++ invoke 283
def timerfdSettime := invoke 286
def eventfd := encMov64ri rsi fdFlags ++ invoke 290
def pipe2 := encMov64ri rsi fdFlags ++ invoke 293
def socket := encGrp1Imm true 1 rsi fdFlags.toNat ++ invoke 41
def accept4 := encMov64ri r10 fdFlags ++ invoke 288

end Linux

def copyBytes := Encoding.two 0xf3 0xa4
def scanByte := Encoding.two 0xf2 0xae
def addR := encBinRr true 0x01
def subR := encBinRr true 0x29
def cmpR := encBinRr true 0x39
def testR := encBinRr true 0x85
def cmp32 := encBinRr false 0x39
def test32 := encBinRr false 0x85
def addI := encGrp1Imm true 0
def subI := encGrp1Imm true 5
def cmpI := encGrp1Imm true 7
def cmpI32 := encGrp1Imm false 7
def andI32 := encGrp1Imm false 4
def shr := encShiftImm true 5
def incR (r : PReg) := addI r 1
def decR (r : PReg) := subI r 1
def mov32 := encMov32rr
def mov := encMov64rr
def imm := encMov64ri
def load := encLoad64Disp
def store := encStore64Disp
def callReg (r : PReg) := rexOpt32 false false (r ≥ 8) ++ Encoding.two 0xff (modrm 3 2 r)
def divReg (r : PReg) := Encoding.three (rex true false false (r ≥ 8)) 0xf7 (modrm 3 6 r)
def lowBit (r : PReg) := Encoding.four (rex false false false (r ≥ 8)) 0xf6 (modrm 3 0 r) 1
def cmov (cc : UInt8) (dst src : PReg) :=
  Encoding.four (rex true (dst ≥ 8) false (src ≥ 8)) 0x0f (0x40+cc) (modrm 3 dst src)

structure Addr where
  base : PReg
  index : PReg := rsp
  scale : UInt8 := 0
  disp : Int := 0

def atReg (r : PReg) (d : Int) : Addr := {base := r, disp := d}
def indexed (r i : PReg) (d : Int) (scale : UInt8 := 0) : Addr := ⟨r,i,scale,d⟩

private def mem (wide : Bool) (op : Encoding) (field : PReg) (a : Addr) :=
  let pre := Encoding.one (rex wide (field ≥ 8) (a.index ≥ 8) (a.base ≥ 8))
  let addr := if a.index == rsp then memBaseDisp field a.base a.disp
    else if a.disp == 0 && a.scale == 0 then memBaseIdx field a.base a.index
    else Encoding.two (modrm 2 field 4) (sib a.scale a.index a.base) ++ disp32Bytes a.disp
  pre ++ op ++ addr

private def rm (op : UInt8) := mem true (Encoding.one op)
private def rm32 (op : UInt8) := mem false (Encoding.one op)
def lea := rm 0x8d
def loadAt := rm 0x8b
def storeAt := rm 0x89
def load32 := rm32 0x8b
def store32 := rm32 0x89
def loadByte := mem false (Encoding.two 0x0f 0xb6)
def loadShort := mem false (Encoding.two 0x0f 0xb7)
def storeByte := rm32 0x88
def storeZero (a : Addr) := rm 0xc7 0 a ++ u32LE 0
def storeOne (a : Addr) := rm 0xc7 0 a ++ u32LE 1
def storeChar (a : Addr) (x : UInt8) := rm32 0xc6 0 a ++ Encoding.one x
def cmpChar (a : Addr) (x : UInt8) := rm32 0x80 7 a ++ Encoding.one x
def cmpShort (a : Addr) (x : UInt8) := Encoding.one 0x66 ++ rm32 0x83 7 a ++ Encoding.one x
def cmpMem32 (a : Addr) (x : UInt8) := rm32 0x83 7 a ++ Encoding.one x
def cmpMem (a : Addr) (x : UInt8) := rm 0x83 7 a ++ Encoding.one x
def addMem := rm 0x03
def subMem := rm 0x2b
def cmpLoad := rm 0x3b
def addTo := rm 0x01
def subFrom := rm 0x29
def incMem := rm 0xff 0
def incMem32 := rm32 0xff 0
def callback (off : Int) := rm32 0xff 2 (atReg r15 off)
def tagBytes := Encoding.one 0x66 ++ rm32 0xc7 0 (indexed r14 rax 4) ++ u16LE Perceus.byteArrayTag
def billion := rm 0x69 rax (atReg rbp 0) ++ u32LE 1000000000
def timesTen := Encoding.four (rex true false false false) 0x6b (modrm 3 rax rax) 10
def limitSpan := mem true (Encoding.two 0x0f 0x47) rcx (atReg rbp 4256)

-- r12 and r13 hold borrowed arguments, r14 the heap and r15 the arena
-- table. Spill the selector outside the 4 KiB path buffer and stat record.
def prologue : List Encoding := [
  encPush rbp, encPush rbx, encPush r12, encPush r13, encPush r14, encPush r15,
  encStackAlloc 12552, mov rbp rsp, mov r15 rdi, load r14 rdi 0, mov r12 rdx, mov r13 rcx,
  store32 rsi (atReg rbp 4352)]

def selectors : List Label := [
  .writeStream, .readBinary, .writeFile, .nanos, .append, .decimal, .parseNat,
  .length, .argv, .openHandle, .readHandle, .writeStream, .getLine, .isEof,
  .readBinary, .writeFile, .mkdirOne, .mkdirAll, .removeFile, .statPath,
  .statPath, .statPath, .statPath, .readDir, .closeHandle, .getpid, .rename, .chmod,
  .getEnv, .realPath]

/-- Keep the symbolic dispatch separate from its relocations. This makes
the selector theorem independent of the size and content of the handlers. -/
def dispatchBytes (delta : Nat → UInt32) : List UInt8 :=
  (selectors.zipIdx.flatMap fun (_,i) =>
    let d := delta i
    (cmpI32 rsi i).view ++ (jccOp 4).view ++
      [d.toUInt8,(d >>> 8).toUInt8,(d >>> 16).toUInt8,(d >>> 24).toUInt8]) ++ encUd2.view

def introBytes := prologue.flatMap Encoding.view

-- Result codes are tagged success, or zero on an IO error.
private def exitBlocks : List Block := [
  (.success, [imm rax 1, jmp .done]),
  (.failed, [imm rax 0]),
  (.done, [addI rsp 12552, encPop r15, encPop r14, encPop r13, encPop r12, encPop rbx, encPop rbp,
    encRet])]

-- Walk backward from argv[argc-1] to argv[1], consing packed strings.
private def arguments : List Block := [
  (.argv, [load rbx r12 0, imm r13 1]),
  (.argLoop, [cmpI rbx 1, jbe .argEnd, loadAt rax (indexed r12 rbx 0 3), store rbp rax 0,
    imm rsi 0]),
  (.argSize, [cmpChar (indexed rax rsi 0) 0, je .argSized, incR rsi, jmp .argSize]),
  (.argSized, [call .allocBytes, store rbp rax 8, lea rdi (indexed r14 rax 0), load rcx rdi 16,
    store rdi rcx 8, load rsi rbp 0, addI rdi 24, copyBytes, mov rdi r15, imm rsi 1, imm rdx 2,
    callback 80, load rdx rbp 8, storeAt rdx (indexed r14 rax 8), storeAt r13 (indexed r14 rax 16),
    mov r13 rax, decR rbx, jmp .argLoop]),
  (.argEnd, [mov rax r13, jmp .done])]

-- CLOCK_MONOTONIC and checked conversion of tagged small naturals.
private def numbers : List Block := [
  (.nanos, [imm rax 228, imm rdi 1, mov rsi rbp, syscall, testR rax rax, js .fatal, billion,
    addMem rax (atReg rbp 8), lea rax (indexed rax rax 1), jmp .done]),
  (.fatal, [imm rdi 1, imm rax 231, syscall, encUd2]),
  (.append, [addR r12 r14, addR r13 r14, load rsi r12 8, addMem rsi (atReg r13 8),
    call .allocBytes, lea rdi (indexed r14 rax 0), load rcx rdi 16, store rdi rcx 8, addI rdi 24,
    load rcx r12 8, lea rsi (atReg r12 24), copyBytes, load rcx r13 8, lea rsi (atReg r13 24),
    copyBytes, jmp .done]),
  (.decimal, [mov rax r12, shr rax 1, imm rcx 10, imm rbx 0]),
  (.digits, [imm rdx 0, divReg rcx, addI rdx 48, storeByte rdx (indexed rbp rbx 0), incR rbx,
    testR rax rax, jne .digits, mov rsi rbx, call .allocBytes, lea rdi (indexed r14 rax 0),
    store rdi rbx 8]),
  (.digitCopy, [decR rbx, loadByte rdx (indexed rbp rbx 0), storeByte rdx (atReg rdi 24),
    incR rdi, testR rbx rbx, jne .digitCopy, jmp .done]),
  (.parseNat, [addR r12 r14, load rcx r12 8, testR rcx rcx, je .fatal, imm rax 0]),
  (.parseLoop, [loadByte rdx (atReg r12 24), subI rdx 48, cmpI32 rdx 9, ja .fatal, timesTen,
    jo .fatal, addR rax rdx, jo .fatal, incR r12, decR rcx, jne .parseLoop,
    lea rax (indexed rax rax 1), jmp .done]),
  (.length, [addR r12 r14, load rcx r12 8, imm rax 1]),
  (.charLoop, [testR rcx rcx, je .done, loadByte rdx (atReg r12 24), andI32 rdx 192,
    cmpI32 rdx 128, je .continuation, addI rax 2]),
  (.continuation, [incR r12, decR rcx, jmp .charLoop])]

-- Reject embedded NULs. On descriptor exhaustion drain pending drops once.
private def paths : List Block := [
  (.packPath, [lea r8 (indexed r12 r14 0), load rcx r8 8, cmpI rcx 4096, jae .badPath, imm rax 0]),
  (.pathLoop, [cmpR rax rcx, je .pathReady, loadByte r9 (indexed r8 rax 24), test32 r9 r9,
    je .badPath, storeByte r9 (indexed rbp rax 0), incR rax, jmp .pathLoop]),
  (.badPath, [imm rax (-1), encRet]),
  (.pathReady, [storeChar (indexed rbp rax 0) 0, encRet]),
  (.openPath, [call .packPath, testR rax rax, js .openEnd, call .openRetry, cmpI rax (-24),
    je .reap, cmpI rax (-23), jne .openEnd]),
  (.reap, [encPush rdx, mov rdi r15, imm rsi (-1), callback 96, encPop rdx]),
  (.openRetry, [imm rax 257, imm rdi (-100), mov rsi rbp, imm r10 438,
    syscall, cmpI rax (-4), je .openRetry]),
  (.openEnd, [encRet]),
  (.closeFd, [mov32 rdi rbx, imm rax 3, syscall, encRet])]

-- Reconcile handle lookahead before writing. Advance on short writes.
private def writes : List Block := [
  (.writeFile, [imm rdx 577, call .openPath, testR rax rax, js .failed, mov32 rbx rax,
    call .writeAll, mov r12 rax, call .closeFd, testR rax rax, js .failed, mov rax r12, jmp .done]),
  (.writeStream, [call .getFd, lowBit r12, jne .writeReady, loadAt r8 (indexed r14 r12 8),
    lowBit r8, jne .writeReady, addR r8 r14, loadAt rsi (indexed r14 r12 24),
    subMem rsi (atReg r8 8), je .writeReady, mov32 rdi rbx, imm rdx 1, imm rax 8, syscall,
    testR rax rax, js .failed, storeZero (atReg r8 8), storeZero (indexed r14 r12 24)]),
  (.writeReady, [call .writeAll, jmp .done]),
  (.writeAll, [addR r13 r14, load rdx r13 8, lea rsi (atReg r13 24), testR rdx rdx, je .wrote]),
  (.writeRetry, [mov32 rdi rbx, imm rax 1, syscall, cmpI rax (-4), je .writeRetry, testR rax rax,
    jle .writeError, addR rsi rax, subR rdx rax, jne .writeRetry]),
  (.wrote, [imm rax 1, encRet]),
  (.writeError, [imm rax 0, encRet])]

-- Strict text files reject malformed input. Lines and directory names replace
-- malformed subsequences with U+FFFD, allocating only on the repair path.
private def utf8 : List Block := [
  (.readError, [call .closeFd, jmp .discard]),
  (.failClose, [call .closeFd, jmp .failed]),
  (.validate, [mov rax r12, call .normalize, jmp .done]),
  (.normalize, [encPush rbx, encPush r12, encPush r13, mov r12 rax, lea r13 (indexed r14 rax 0),
    imm rbx 0, load rcx r13 8, addI r13 24, mov r9 r13]),
  (.utfReset, [imm rdx 0, imm rsi 128, imm rdi 191]),
  (.utfLoop, [testR rcx rcx, je .utfEnd, test32 rdx rdx, cmov 4 r8 r13,
    loadByte rax (atReg r13 0), incR r13, decR rcx, test32 rdx rdx, je .utfLead, cmp32 rax rsi,
    jb .utfBad, cmp32 rax rdi, ja .utfBad, imm rsi 128, imm rdi 191, decR rdx, jmp .utfLoop]),
  (.utfLead, [cmpI32 rax 128, jb .utfLoop, cmpI32 rax 194, jb .utfBad, incR rdx, cmpI32 rax 224,
    jb .utfLoop, incR rdx, cmpI32 rax 224, jne .notE0, imm rsi 160]),
  (.notE0, [cmpI32 rax 237, jne .notED, imm rdi 159]),
  (.notED, [cmpI32 rax 240, jb .utfLoop, incR rdx, cmpI32 rax 240, jne .notF0, imm rsi 144]),
  (.notF0, [cmpI32 rax 244, ja .utfBad, jne .utfLoop, imm rdi 143, jmp .utfLoop]),
  (.utfEnd, [test32 rdx rdx, jne .utfBad, mov rax r12, testR rbx rbx, je .utfReturn, mov rdi r10,
    mov rsi r9, mov rcx r13, subR rcx rsi, copyBytes, lea rax (indexed r14 rbx 24), subR rdi rax,
    store rax rdi (-16)]),
  (.utfDrop, [mov rdi r15, mov rsi r12, callback 88, mov rax rbx]),
  (.utfReturn, [encPop r13, encPop r12, encPop rbx, encRet]),
  (.utfBad, [cmpMem32 (atReg rbp 4352) 1, je .utfDrop, addR r13 rcx, testR rbx rbx,
    jne .utfReplace, store rbp r8 4280, loadAt rsi (indexed r14 r12 8),
    lea rsi (indexed rsi rsi 0 1), call .allocBytes, mov rbx rax, lea r10 (indexed r14 rax 24),
    lea r9 (indexed r14 r12 24), load r8 rbp 4280]),
  (.utfReplace, [mov rdi r10, mov rsi r9, mov rcx r8, subR rcx rsi, copyBytes,
    storeChar (atReg rdi 0) 239, storeChar (atReg rdi 1) 191, storeChar (atReg rdi 2) 189,
    lea r10 (atReg rdi 3), mov r9 r8]),
  (.skipInvalid, [incR r9, cmpR r9 r13, je .utfRestart, loadByte rax (atReg r9 0),
    andI32 rax 192, cmpI32 rax 128, je .skipInvalid]),
  (.utfRestart, [mov rcx r13, subR rcx r9, mov r13 r9, jmp .utfReset]),
  (.discard, [mov rdi r15, mov rsi r12, callback 88, jmp .failed])]

-- The scanned field owns the read-ahead buffer. Reuse it across aliases.
private def handles : List Block := [
  (.openHandle, [shr r13 1, imm rdx 0, testR r13 r13, je .openMode, imm rdx 577, cmpI r13 1,
    je .openMode, imm rdx 705, cmpI r13 2, je .openMode, imm rdx 2, cmpI r13 3, je .openMode,
    imm rdx 1089, cmpI r13 4, jne .failed]),
  (.openMode, [call .openPath, testR rax rax, js .failed, mov32 rbx rax, mov rdi r15,
    imm rsi 0xfff8, imm rdx 0x201, callback 80, storeOne (indexed r14 rax 8),
    storeAt rbx (indexed r14 rax 16), storeZero (indexed r14 rax 24), jmp .done]),
  (.closeHandle, [load32 rbx (indexed r14 r12 16), call .closeFd, jmp .success]),
  (.getFd, [mov rbx r12, shr rbx 1, jb .fdDone, load32 rbx (indexed r14 r12 16)]),
  (.fdDone, [encRet])]

-- Allocate ceil(n/8) physical words, then publish byte capacity and tag.
private def buffers : List Block := [
  (.allocBytes, [encPush rsi, addI rsi 7, shr rsi 3, mov rdi r15, callback 64, encPop rsi,
    tagBytes, storeAt rsi (indexed r14 rax 16), encRet]),
  (.readSome, [mov32 rdi rbx, imm rax 0, syscall, cmpI rax (-4), je .readSome, testR rax rax,
    encRet]),
  (.readHandle, [call .getFd, shr r13 1, cmpI r13 0x1000000, jbe .readCount, imm r13 0x1000000]),
  (.readCount, [mov rsi r13, call .allocBytes, store rbp rax 4240, lea rdi (indexed r14 rax 24),
    lowBit r12, jne .readDirect, loadAt r8 (indexed r14 r12 8), lowBit r8, jne .readDirect,
    addR r8 r14, loadAt r9 (indexed r14 r12 24), load rcx r8 8, subR rcx r9, cmpR rcx r13,
    cmov 7 rcx r13, addTo rcx (indexed r14 r12 24), subR r13 rcx, store rdi rcx (-16),
    lea rsi (indexed r8 r9 24), copyBytes]),
  (.readDirect, [load r12 rbp 4240, testR r13 r13, je .returnArray, mov rsi rdi, mov rdx r13,
    call .readSome, js .discard, addTo rax (indexed r14 r12 8)]),
  (.returnArray, [mov rax r12, jmp .done])]

-- Peek without consuming. Borrowed standard streams have no private cursor.
private def lines : List Block := [
  (.lineBuffer, [encPush rbx, loadAt r13 (indexed r14 r12 8), lowBit r13, je .haveBuffer,
    imm rsi 4096, call .allocBytes, storeAt rax (indexed r14 r12 8), mov r13 rax]),
  (.haveBuffer, [addR r13 r14, encPop rbx, encRet]),
  (.peek, [loadAt rdx (indexed r14 r12 24), load rax r13 8, lea rsi (indexed r13 rdx 24),
    subR rax rdx, jne .peekDone, lea rsi (atReg r13 24), imm rdx 4096, call .readSome, js .peekDone,
    store r13 rax 8, storeZero (indexed r14 r12 24)]),
  (.peekDone, [encRet]),
  (.isEof, [lowBit r12, jne .failed, call .getFd, call .lineBuffer, call .peek, js .failed, jne .success, imm rax 3,
    jmp .done]),
  (.getLine, [call .getFd, lowBit r12, jne .startLine, call .lineBuffer]),
  (.startLine, [imm rsi 128, call .allocBytes, store rbp rax 4240]),
  (.lineLoop, [lowBit r12, jne .stdLine, call .peek, js .badLine, je .lineDone, mov rcx rax,
    mov rdi rsi, imm rax 10, scanByte, subR rdi rsi, addTo rdi (indexed r14 r12 24), jmp .lineSpan]),
  (.stdLine, [mov rsi rbp, imm rdx 1, call .readSome, js .badLine, je .lineDone, imm rdi 1]),
  (.lineSpan, [store rbp rsi 4248, store rbp rdi 4256]),
  (.copySpan, [load rax rbp 4240, lea rdi (indexed r14 rax 0), load rdx rdi 8, load rcx rdi 16,
    subR rcx rdx, jne .spanRoom, cmpI rdx 0x1000000, jae .badLine, mov rsi rdx, addR rsi rsi,
    call .allocBytes, store rbp rax 4288, lea rdi (indexed r14 rax 24), load rsi rbp 4240,
    addR rsi r14, load rcx rsi 8, store rdi rcx (-16), addI rsi 24, copyBytes, mov rdi r15,
    load rsi rbp 4240, callback 88, load rax rbp 4288, store rbp rax 4240, jmp .copySpan]),
  (.spanRoom, [cmpLoad rcx (atReg rbp 4256), limitSpan, subFrom rcx (atReg rbp 4256),
    addTo rcx (atReg rdi 8), lea rdi (indexed rdi rdx 24), load rsi rbp 4248, copyBytes,
    store rbp rsi 4248, cmpMem (atReg rbp 4256) 0, jne .copySpan, cmpChar (atReg rsi (-1)) 10,
    jne .lineLoop]),
  (.lineDone, [load r12 rbp 4240, lea r13 (indexed r14 r12 0), jmp .validate]),
  (.badLine, [load r12 rbp 4240, jmp .discard])]

-- Use fstat as a hint. Probe at capacity before doubling for growing files.
private def files : List Block := [
  (.readBinary, [imm rdx 0, call .openPath, testR rax rax, js .failed, mov32 rbx rax]),
  (.binStat, [imm rax 5, mov32 rdi rbx, mov rsi rbp, syscall, cmpI rax (-4), je .binStat,
    testR rax rax, js .failClose, load rsi rbp 48, cmpI rsi 0x8000000, ja .failClose, cmpI rsi 4096,
    jae .binAlloc, imm rsi 4096]),
  (.binAlloc, [call .allocBytes, mov r12 rax]),
  (.binLoop, [lea r13 (indexed r14 r12 0), load rdx r13 16, load rcx r13 8, subR rdx rcx,
    je .binFull, lea rsi (indexed r13 rcx 24), call .readSome, js .readError, je .binDone,
    addTo rax (atReg r13 8), jmp .binLoop]),
  (.binFull, [mov rsi rbp, imm rdx 1, call .readSome, js .readError, je .binDone, load rsi r13 8,
    cmpI rsi 0x8000000, jae .readError, addR rsi rsi, imm rax 134217728, cmpR rsi rax,
    cmov 7 rsi rax, call .allocBytes, store rbp rax 4240, lea rdi (indexed r14 rax 24),
    load rcx r13 8, lea rsi (atReg r13 24), store rdi rcx (-16), copyBytes, loadByte rdx (atReg rbp 0),
    storeByte rdx (atReg rdi 0), incMem (indexed r14 rax 8), mov rdi r15, mov rsi r12, callback 88,
    load r12 rbp 4240, jmp .binLoop]),
  (.binDone, [call .closeFd, testR rax rax, js .discard, cmpMem32 (atReg rbp 4352) 1,
    je .validate, jmp .returnArray])]

-- Recursive mkdir accepts EEXIST only for directories.
private def directories : List Block := [
  (.mkdirOne, [call .packPath, testR rax rax, js .failed, call .mkdirAt, testR rax rax,
    js .failed, jmp .success]),
  (.mkdirAt, [imm rax 258, imm rdi (-100), mov rsi rbp, imm rdx 511, syscall,
    cmpI rax (-4), je .mkdirAt, encRet]),
  (.mkdirAll, [call .packPath, testR rax rax, jle .failed, mov rbx rbp]),
  (.nextSlash, [incR rbx, cmpChar (atReg rbx 0) 47, je .component, cmpChar (atReg rbx 0) 0,
    jne .nextSlash]),
  (.component, [loadByte r13 (atReg rbx 0), storeChar (atReg rbx 0) 0, call .mkdirAt,
    cmpI rax (-17), jne .created, imm r10 0, call .statAt, testR rax rax, js .failed,
    cmpI32 rdx 0x4000, jne .failed]),
  (.created, [testR rax rax, js .failed, test32 r13 r13, je .success, storeChar (atReg rbx 0) 47,
    jmp .nextSlash]),
  (.removeFile, [call .packPath, testR rax rax, js .failed]),
  (.unlinkRetry, [imm rax 263, imm rdi (-100), mov rsi rbp, imm rdx 0,
    syscall, cmpI rax (-4), je .unlinkRetry, testR rax rax, js .failed, jmp .success])]

-- newfstatat and the two time records of Metadata.
private def metadata : List Block := [
  (.statAt, [imm rax 262, imm rdi (-100), mov rsi rbp,
    lea rdx (atReg rbp 4096), syscall, cmpI rax (-4), je .statAt, testR rax rax, js .statEnd,
    load32 rdx (atReg rbp 4120), andI32 rdx 0xf000]),
  (.statEnd, [encRet]),
  (.statPath, [mov32 rbx rsi, call .packPath, testR rax rax, js .statError, imm r10 0,
    cmpI32 rbx 20, jne .follow, imm r10 256]),
  (.follow, [call .statAt, testR rax rax, js .statError, cmpI32 rbx 21, je .trueResult,
    cmpI32 rbx 22, jne .buildMetadata, cmpI32 rdx 0x4000, jne .success]),
  (.trueResult, [imm rax 3, jmp .done]),
  (.statError, [cmpI32 rbx 21, jae .success, jmp .failed]),
  (.buildMetadata, [imm rbx 0, cmpI32 rdx 0x4000, je .haveType, incR rbx, cmpI32 rdx 0x8000,
    je .haveType, incR rbx, cmpI32 rdx 0xa000, je .haveType, incR rbx]),
  (.haveType, [lea r13 (atReg rbp 4168), call .systemTime, mov r12 rax, addI r13 16,
    call .systemTime, mov r13 rax, mov rdi r15, imm rsi 0, imm rdx 0x302, callback 80,
    lea rdx (indexed r14 rax 0), store rdx r12 8, store rdx r13 16, load rcx rbp 4144,
    store rdx rcx 24, store rdx rbx 32, load rcx rbp 4112, store rdx rcx 40, jmp .done]),
  (.systemTime, [mov rdi r15, imm rsi 0, imm rdx 0x101, subI rsp 8, callback 80, addI rsp 8,
    load rdx r13 0, lea rdx (indexed rdx rdx 1), storeAt rdx (indexed r14 rax 8), load rdx r13 8,
    storeAt rdx (indexed r14 rax 16), encRet])]

-- Bound each name scan by d_reclen. The root is borrowed once per record.
private def entries : List Block := [
  (.readDir, [store rbp r12 4240, imm rdx 0x10000, call .openPath, testR rax rax, js .failed,
    mov32 rbx rax, mov rdi r15, imm rsi 8, callback 64, mov r12 rax]),
  (.dirBatch, [imm rax 217, mov32 rdi rbx, mov rsi rbp, imm rdx 4096, syscall, cmpI rax (-4),
    je .dirBatch, testR rax rax, js .readError, je .binDone, addR rax rbp, store rbp rax 4248,
    mov r13 rbp]),
  (.dirRecord, [cmpLoad r13 (atReg rbp 4248), je .dirBatch, lea rdx (atReg r13 20),
    cmpLoad rdx (atReg rbp 4248), ja .readError, loadShort rcx (atReg r13 16), cmpI32 rcx 20,
    jb .readError, lea rdi (atReg r13 19), addR r13 rcx, cmpLoad r13 (atReg rbp 4248),
    ja .readError, subI rcx 19, store rbp rdi 4256, imm rax 0, scanByte, jne .readError,
    load rdx rbp 4256, subR rdi rdx, decR rdi, cmpChar (atReg rdx 0) 46, jne .dirName, cmpI rdi 1,
    je .dirRecord, cmpI rdi 2, jne .dirName, cmpChar (atReg rdx 1) 46, je .dirRecord]),
  (.dirName, [mov rsi rdi, call .allocBytes, lea rdi (indexed r14 rax 0), load rcx rdi 16,
    store rdi rcx 8, addI rdi 24, load rsi rbp 4256, copyBytes, call .normalize, store rbp rax 4264,
    mov rdi r15, imm rsi 0, imm rdx 2, callback 80, load rdx rbp 4240,
    cmpMem32 (indexed r14 rdx 0) 0, je .rootReady, incMem32 (indexed r14 rdx 0), je .fatal]),
  (.rootReady, [storeAt rdx (indexed r14 rax 8), load rdx rbp 4264,
    storeAt rdx (indexed r14 rax 16), store rbp rax 4272, mov rdi r15, mov rsi r12, imm rdx 1,
    callback 72, mov r12 rax, lea rdi (indexed r14 rax 0), load rcx rdi 8, load rdx rbp 4272,
    storeAt rdx (indexed rdi rcx 24 3), incMem (atReg rdi 8), jmp .dirRecord])]

-- The second path gets its own PATH_MAX buffer above the spills. Put the
-- base back before using the common return sequence, including on error.
private def processOps : List Block := [
  (.getpid, [imm rax 39, syscall, lea rax (indexed rax rax 1), jmp .done]),
  (.rename, [call .packPath, testR rax rax, js .failed, mov r12 r13,
    addI rbp 4360, call .packPath, subI rbp 4360, testR rax rax, js .failed]),
  (.renameRetry, [mov rdi rbp, lea rsi (atReg rbp 4360), imm rax 82, syscall,
    cmpI rax (-4), je .renameRetry, testR rax rax, js .failed, jmp .success]),
  (.chmod, [call .packPath, testR rax rax, js .failed, shr r13 1, andI32 r13 4095]),
  (.chmodRetry, [mov rdi rbp, mov rsi r13, imm rax 90, syscall,
    cmpI rax (-4), je .chmodRetry, testR rax rax, js .failed, jmp .success])]

-- Slot 104 follows the five runtime callbacks. Match the entire name
-- before the first '=' and copy only the value. A zero-length value
-- still gets an owned byte array inside an Option.some constructor.
private def environment : List Block := [
  (.getEnv, [load rbx r15 104, addR r12 r14, load r13 r12 8, testR r13 r13, je .success]),
  (.envNext, [load rdx rbx 0, addI rbx 8, testR rdx rdx, je .success, imm rcx 0]),
  (.envCmp, [loadByte rax (indexed rdx rcx 0), testR rax rax, je .envNext,
    cmpI32 rax 61, je .envFound, cmpR rcx r13, jae .envNext,
    loadByte r8 (indexed r12 rcx 24), cmp32 rax r8, jne .envNext, incR rcx, jmp .envCmp]),
  (.envFound, [cmpR rcx r13, jne .envNext, lea rbx (indexed rdx rcx 1), imm rsi 0]),
  (.envLen, [cmpChar (indexed rbx rsi 0) 0, je .envCopy, incR rsi, jmp .envLen]),
  (.envCopy, [call .allocBytes, lea rdi (indexed r14 rax 0), load rcx rdi 16, store rdi rcx 8,
    addI rdi 24, mov rsi rbx, copyBytes, call .normalize, mov rbx rax, mov rdi r15,
    imm rsi 1, imm rdx 1, callback 80, storeAt rbx (indexed r14 rax 8), jmp .done])]

-- Resolve components in traversal order. rbp[0..4095] holds the absolute
-- prefix of length r13. r12 points into the pending suffix at +4360.
-- readlinkat uses a disjoint buffer at +8456 so even a growing relative
-- target can be spliced before the unconsumed suffix without overlap.
private def canonicalPath : List Block := [
  (.realPath, [addI rbp 4360, call .packPath, subI rbp 4360, testR rax rax, js .failed,
    je .failed, lea r12 (atReg rbp 4360), storeZero (atReg rbp 4240),
    cmpChar (atReg r12 0) 47, je .absolute]),
  (.cwd, [imm rax 79, mov rdi rbp, imm rsi 4096, syscall, cmpI rax (-4), je .cwd,
    testR rax rax, js .failed, cmpChar (atReg rbp 0) 47, jne .failed,
    lea r13 (atReg rax (-1)), jmp .part]),
  (.absolute, [storeChar (atReg rbp 0) 47, imm r13 1]),
  (.slash, [incR r12]),
  (.part, [cmpChar (atReg r12 0) 0, je .canonical, cmpChar (atReg r12 0) 47, je .slash,
    cmpChar (atReg r12 0) 46, jne .ordinary, cmpChar (atReg r12 1) 0, je .canonical,
    cmpChar (atReg r12 1) 47, je .slash, cmpChar (atReg r12 1) 46, jne .ordinary,
    cmpChar (atReg r12 2) 0, je .dots, cmpChar (atReg r12 2) 47, jne .ordinary]),
  (.dots, [addI r12 2]),
  (.popDir, [cmpI r13 1, jbe .part, decR r13, cmpChar (indexed rbp r13 0) 47, jne .popDir, jmp .part]),
  (.ordinary, [mov rbx r13, cmpI r13 1, je .copyPart, cmpI r13 4095, jae .failed,
    storeChar (indexed rbp r13 0) 47, incR r13]),
  (.copyPart, [loadByte rax (atReg r12 0), test32 rax rax, je .inspect,
    cmpI32 rax 47, je .inspect, cmpI r13 4095, jae .failed,
    storeByte rax (indexed rbp r13 0), incR r12, incR r13, jmp .copyPart]),
  -- Every prefix must exist, including components subsequently removed
  -- by '..'. A slash after a regular file is ENOTDIR, even at the end.
  (.inspect, [storeChar (indexed rbp r13 0) 0, imm r10 256, call .statAt,
    testR rax rax, js .failed, cmpI32 rdx 0xa000, je .readLink,
    cmpChar (atReg r12 0) 0, je .canonical, cmpI32 rdx 0x4000, jne .failed, jmp .slash]),
  (.readLink, [imm rdi (-100), mov rsi rbp, lea rdx (atReg rbp 8456), imm r10 4096,
    imm rax 267, syscall, cmpI rax (-4), je .readLink, testR rax rax, js .failed,
    je .failed, cmpI rax 4096, jae .failed, incMem (atReg rbp 4240),
    cmpMem (atReg rbp 4240) 40, ja .failed, mov r13 rbx, imm rcx 0]),
  (.linkEnd, [cmpChar (indexed r12 rcx 0) 0, je .splice, incR rcx, jmp .linkEnd]),
  (.splice, [lea rbx (indexed rax rcx 1), cmpI rbx 4096, ja .failed,
    lea rdi (indexed rbp rax 8456), mov rsi r12, incR rcx, copyBytes,
    lea r12 (atReg rbp 4360), mov rdi r12, lea rsi (atReg rbp 8456), mov rcx rbx, copyBytes]),
  (.pushLink, [cmpChar (atReg r12 0) 47, je .absolute, jmp .part]),
  (.canonical, [storeChar (indexed rbp r13 0) 0, imm r10 0, call .statAt,
    testR rax rax, js .failed, mov rsi r13, call .allocBytes, lea rdi (indexed r14 rax 0),
    store rdi r13 8, addI rdi 24, mov rsi rbp, mov rcx r13, copyBytes, call .normalize, jmp .done])]

def blocks : List Block :=
  exitBlocks ++ arguments ++ numbers ++ paths ++ writes ++ utf8 ++
    handles ++ buffers ++ lines ++ files ++ directories ++ metadata ++ entries ++ processOps ++
    environment ++ canonicalPath

/-- Resolve each forward JE from the end of its own instruction. Handler
offsets are relative to the first byte following the default UD2. -/
def linkedPort : Option (Array UInt32 × ByteArray) := do
  let (body,labels) ← linkBlocks blocks
  let mut fields := #[]
  let mut pc := 0
  let stop := (dispatchBytes (fun _ => 0)).length
  for (l,i) in selectors.zipIdx do
    let dest ← labels.lookup l.ctorIdx
    pc := pc + (cmpI32 rsi i).length + (je l).length
    let d ← relative32 pc (stop+dest)
    fields := fields.push (Int32.ofInt d).toUInt32
  return (fields,body)

def portText (p : Array UInt32 × ByteArray) : List UInt8 :=
  introBytes ++ dispatchBytes (fun i => p.1[i]!) ++ p.2.data.toList

def linuxPort := linkedPort.map portText

-- Compute the transitive closure of symbolic jumps, calls and implicit
-- fallthroughs once. Only a near JMP, RET or UD2 rules out fallthrough.
private def portEdges : Array (List Nat) := Id.run do
  let mut edges := Array.replicate Label.sentinel.ctorIdx []
  let mut next := []
  for (l,insns) in blocks.reverse do
    let mut deps := next
    if let some last := insns.getLast? then
      match last.view with
      | [0xe9,_,_,_,_] | [0xc3] | [0x0f,0x0b] => deps := []
      | _ => pure ()
    for e in insns do
      for f in (e.write (CodeBuf.empty e.length)).fixups do
        if let .func i := f.target then deps := i :: deps
    edges := edges.set! l.ctorIdx deps
    next := [l.ctorIdx]
  return edges

/-- Preserve the original selector numbers, including aliases of a
shared handler. Relink in the original block order to keep fallthroughs. -/
def slicedBlocks (mask : UInt64) : Option (List Block) := do
  guard (selectors.length ≤ 64)
  let active := selectors.zipIdx.filter fun (_,i) => mask &&& (1 <<< i.toUInt64) != 0
  let mut live := Array.replicate portEdges.size false
  let mut todo := #[]
  for (l,_) in active do
    unless live[l.ctorIdx]! do
      live := live.set! l.ctorIdx true
      todo := todo.push l.ctorIdx
  for cursor in [:portEdges.size] do
    let some i := todo[cursor]? | break
    for j in portEdges[i]! do
      unless live[j]! do
        live := live.set! j true
        todo := todo.push j
  let dispatch := active.flatMap fun (l,i) => [cmpI32 rsi i,je l]
  let body := blocks.filter fun (l,_) => live[l.ctorIdx]!
  return (.start,prologue ++ dispatch ++ [encUd2]) :: body

def slicePort (mask : UInt64) : Option (List UInt8) := do
  let text ← assemble (← slicedBlocks mask)
  return text.data.toList

/-- Expose the selected block boundaries for CFI. The caller checks that
relocating this exact sequence reproduces the linked port bytes. -/
def portBlocksFor (m : Ir.SinterModule) (port : Nat) (argv : Bool) : Option (List Block) :=
  let full := fun _ : Unit =>
    let dispatch := selectors.zipIdx.flatMap fun (l,i) => [cmpI32 rsi i,je l]
    some ((.start,prologue ++ dispatch ++ [encUd2]) :: blocks)
  match Opt.RuntimeSlice.processSelectors m port argv with
  | some mask => slicedBlocks mask <|> full ()
  | none => full ()

def linuxPortFor (m : Ir.SinterModule) (port : Nat) (argv : Bool) : Option (List UInt8) :=
  match Opt.RuntimeSlice.processSelectors m port argv with
  | some mask => slicePort mask <|> linuxPort
  | none => linuxPort

open Elf64Exe

private def mapAnon (n prot : UInt64) : List Encoding :=
  [imm rdi 0, imm rsi n, imm rdx prot, imm r10 34, imm r8 (-1), imm r9 0,
   imm rax 9, syscall, cmpI rax (-4096), ja .fault]

private def arena (off : Int) (n : UInt64) : List Encoding :=
  mapAnon n 3 ++ [store rsp rax off, store rsp rsi (off+16), decR rsi, store rsp rsi (off+8),
    store rsp rdi (off+24)]

private def initialArenas : List Encoding :=
  arena 0 heapBytes.toUInt64 ++
    [imm rsi 128, store rax rsi 0, imm rsi heapBytes.toUInt64, store rax rsi 8] ++
    arena 32 workBytes.toUInt64

private def pc (off : Nat) := imm rax (base + codeOff + off).toUInt64
private def invoke (off : Nat) := pc off ++ callReg rax

/-- Arrive only after the final drain, with the heap in rax and the
target status in rdi. CLOCK_PROCESS_CPUTIME_ID measures the child alone.
The fixed frame fits in one pipe write. Retry short writes and EINTR. -/
private def flightExit (cfg : Launch) : List Block :=
  if !cfg.profileHeap then [] else [
    (.recordHeap, [mov r12 rdi, lea rbx (atReg rax Runtime.Flight.base.toNat),
      imm rdx Runtime.Flight.magic, store rbx rdx 0,
      load rdx rax 24, store rbx rdx 160,
      imm rax 228, imm rdi 2, lea rsi (atReg rbx 8), syscall,
      mov rsi rbx, imm rdx Runtime.Flight.frameSize.toUInt64, imm rdi 2]),
    (.recordWrite, [imm rax 1, syscall, cmpI rax (-4), je .recordWrite,
      testR rax rax, jle .recordDone, addR rsi rax, subR rdx rax, jne .recordWrite]),
    (.recordDone, [mov rdi r12, jmp .exit])]

private def finish (cfg : Launch) := jmp (if cfg.profileHeap then .recordHeap else .exit)

/-- Preserve the original argc/argv while switching to a guarded stack.
Transfer the owned argument list to the entry, then drop the IO result
and drain outstanding releases before exiting. -/
def start (cfg : Launch) : Option ByteArray := do
  let some p := cfg.process | failure
  let .io unit := cfg.output | failure
  guard (cfg.arity ≤ 1)
  let stack : Nat := 128 * 1024 * 1024
  let skip : Nat := 64 * 1024
  let setup := [mov r12 rsp] ++ mapAnon (stack+skip).toUInt64 0 ++
    [lea rdi (atReg rax skip), imm rsi stack.toUInt64, imm rdx 3, imm rax 10, syscall,
     testR rax rax, jne .fault, lea rsp (atReg rdi (stack-128))] ++
    initialArenas
  -- r12 still points to the initial stack. Skip argc, argv and its
  -- terminator. The borrowed vector stays valid for the process lifetime.
  let saveEnv := [load rax r12 0, lea rax (indexed r12 rax 16 3), store rsp rax 104]
  let table := [p.arrayAlloc,p.arrayPrepare,p.alloc,cfg.drop,cfg.drain].zipIdx.flatMap fun (off,i) =>
    [pc off, store rsp rax (64+8*i)]
  let args := if cfg.arity == 0 then [] else
    [mov rdi rsp, imm rsi 8, mov rdx r12, invoke p.port, mov rsi rax]
  let run := [mov rdi rsp, invoke cfg.entry, mov rsi rax, load rdx rsp 0, addR rdx rax,
    imm r12 1, cmpShort (atReg rdx 4) 0, jne .released] ++
    (if unit then [imm r12 0] else [load r12 rdx 8, shr r12 1])
  assemble ([
    (.start,setup ++ saveEnv ++ table ++ args ++ run),
    (.released,[mov rdi rsp, invoke cfg.drop, mov rdi rsp, imm rsi (-1), invoke cfg.drain,
      load rax rsp 0, cmpMem (atReg rax 16) 0, jne .fault, mov rdi r12, finish cfg]),
    (.fault,[imm rdi 1]), (.exit,[imm rax 231, syscall, encUd2])] ++ flightExit cfg)

-- Decimal CLI arguments remain tagged throughout. The promoting slow
-- path transfers the accumulator to the ordinary consuming ABI.
private def parseArgs (cfg : Launch) : List Block :=
  if cfg.arity == 0 then [] else [
  (.argLoop, [loadAt r14 (indexed r12 r13 16 3),imm r15 1,cmpChar (atReg r14 0) 0,je .invalid]),
  (.parseLoop, [loadByte rdx (atReg r14 0),test32 rdx rdx,je .parsed,subI rdx 48,
    cmpI32 rdx 9,ja .invalid,lowBit r15,je .slowDigit,imm rax (2*((2^62-10)/10)+1 : Nat).toUInt64,
    cmpR r15 rax,ja .slowDigit,imm rax 10,encImulRr true r15 rax,
    lea r15 (indexed r15 rdx (-9) 1),jmp .advance]),
  (.slowDigit, [mov rdi rsp,mov rsi r15,imm rdx 21,invoke cfg.mul,mov rdi rsp,mov rsi rax,
    loadByte rdx (atReg r14 0),lea rdx (indexed rdx rdx (-95)),invoke cfg.add,mov r15 rax]),
  (.advance, [incR r14,jmp .parseLoop]),
  (.parsed, [storeAt r15 (indexed rsp r13 64 3),incR r13,cmpI r13 cfg.arity,jb .argLoop])]

private def checkObject (x : PReg) : List Encoding :=
  [cmpI x 128,jb .fault,mov rcx x,andI32 rcx 7,jne .fault,cmpI x (1073741824-24),ja .fault]

private def separator (byte : UInt8) : List Encoding :=
  [lea rsi (atReg rsp 120),storeChar (atReg rsi 0) byte,imm rdx 1,call .writeAll]

private def showResult : Output → List Block
  | .io _ => []
  | .scalar => [(.returnArray,[mov rax r12,call .decimal] ++ separator 10)]
  | .pair => [(.returnArray,checkObject r12 ++ [lea r13 (indexed rbx r12 0),load rax r13 8,
      call .decimal] ++ separator 32 ++ [load rax r13 16,call .decimal] ++ separator 10)]
  | .bytes => [
    (.returnArray,checkObject r12 ++ [lea r13 (indexed rbx r12 0),load r14 r13 8,
      cmpLoad r14 (atReg r13 16),ja .fault,imm rax (1073741824-24),subR rax r12,shr rax 3,
      cmpR r14 rax,ja .fault,load32 r15 (atReg r13 4),addI r13 24,imm rdx 0,
      testR r14 r14,je .released]),
    (.copySpan,[load rax r13 0,cmpI32 r15 0x0100fff8,je .spanRoom,shr rax 1,jae .fault]),
    (.spanRoom,[cmpI rax 255,ja .fault,storeByte rax (indexed rsp rdx 128),addI r13 8,
      incR rdx,decR r14,je .flush,cmpI rdx 4096,jb .copySpan]),
    (.flush,[lea rsi (atReg rsp 128),call .writeAll,testR r14 r14,jne .copySpan])]

-- Print without destroying shared limbs. The temporary mapping holds
-- one quotient word and up to twenty decimal digits per source word.
private def formatters : List Block := [
  (.decimal,[lowBit rax,je .boxed,shr rax 1,lea rsi (atReg rsp 128),mov r8 rsi,imm rcx 10]),
  (.digits,[imm rdx 0,divReg rcx,addI rdx 48,decR rsi,storeByte rdx (atReg rsi 0),
    testR rax rax,jne .digits,jmp .sendDigits]),
  (.boxed,checkObject rax ++ [imm rdx (1073741824-24),subR rdx rax,shr rdx 3,
    lea r14 (indexed rbx rax 0),load32 rcx (atReg r14 4),cmpI32 rcx 0xfffb,jne .fault,
    load r15 r14 8,testR r15 r15,je .fault,cmpLoad r15 (atReg r14 16),ja .fault,
    cmpR r15 rdx,ja .fault,imm rdi 0,imm rsi 28,encImulRr true rsi r15,imm rdx 3,
    imm r10 34,imm r8 (-1),imm r9 0,imm rax 9,syscall,cmpI rax (-4096),ja .fault,
    lea r8 (indexed rax rsi 0),mov r9 rax,mov rdi rax,lea rsi (atReg r14 24),
    mov rcx r15,encShiftImm true 4 rcx 3,copyBytes,mov rsi r8,imm rcx 10]),
  (.quotient,[mov r10 r15,imm rdx 0]),
  (.column,[decR r10,loadAt rax (indexed r9 r10 0 3),divReg rcx,storeAt rax (indexed r9 r10 0 3),
    testR r10 r10,jne .column,addI rdx 48,decR rsi,storeByte rdx (atReg rsi 0),
    cmpMem (indexed r9 r15 (-8) 3) 0,jne .quotient,decR r15,jne .quotient]),
  (.sendDigits,[mov rdx r8,subR rdx rsi]),
  (.writeAll,[imm rdi 1]),
  (.writeRetry,[imm rax 1,syscall,cmpI rax (-4),je .writeRetry,testR rax rax,jle .fault,
    cmpR rax rdx,ja .fault,addR rsi rax,subR rdx rax,jne .writeRetry,encRet]),
  (.invalid,[imm rdi 2,jmp .exit]),(.fault,[imm rdi 1]),(.exit,[imm rax 231,syscall,encUd2])]

def numericStart (cfg : Launch) : Option ByteArray := do
  guard (cfg.process.isNone && !cfg.output.isIO && cfg.arity ≤ 5)
  let loads := ([rsi,rdx,rcx,r8,r9].take cfg.arity).zipIdx.map fun (r,i) =>
    load r rsp (64+8*i)
  let init := [mov r12 rsp,encStackAlloc 4224,cmpMem (atReg r12 0) (cfg.arity+1).toUInt8,jne .invalid] ++
    initialArenas ++ [imm r13 0]
  let run := [mov rdi rsp] ++ loads ++ [invoke cfg.entry,mov r12 rax,load rbx rsp 0]
  let release := [mov rdi rsp,mov rsi r12,invoke cfg.drop,mov rdi rsp,imm rsi (-1),
    invoke cfg.drain,load rax rsp 0,cmpMem (atReg rax 16) 0,jne .fault,imm rdi 0,finish cfg]
  assemble ([(.start,init)] ++ parseArgs cfg ++ [(.argv,run)] ++ showResult cfg.output ++
    [(.released,release)] ++ formatters ++ flightExit cfg)

end X64Asm

private def shiftSymbols (xs : Symbols) (delta : Nat) : Symbols :=
  xs.map fun (name,off,len) => (name,off + delta.toUInt64,len)

namespace Darwin
open Arm64 MachO64Host Sha256

def page := arm64PageSize
def base : Nat := 2^32
def codeOff : Nat := 1024
def userOff : Nat := 384

/-- The exception-generation instruction class with the SVC selector. -/
def svc (imm : UInt16) := Encoding.word ((0xd4000001 : UInt32) ||| (imm.toUInt32 <<< 5))
def unixCall (num : UInt16) := encMovImm64 16 (0x2000000 + num.toUInt64) ++ svc 128

def calls : List (String × UInt16) :=
  [("_exit",1),("_read",3),("_write",4),("_open",5),("_close",6),("_mmap",197)]

private def word := Encoding.word

-- B.CS branches to the common failure exit on a Darwin syscall error.
private def mapArena (n : UInt64) (off : Nat) : Encoding :=
  encMovImm64 0 0 ++ encMovImm64 1 n ++ encMovImm64 2 3 ++ encMovImm64 3 0x1002 ++
    encMovImm64 4 (-1) ++ encMovImm64 5 0 ++ unixCall 197 ++
    Encoding.fix (.func 0) (.imm19 0x54000002) ++ encMovImm64 1 n ++
    word (encStr64UOff 0 xsp off) ++ word (encStr64UOff 1 xsp (off+16)) ++
    word (encAddSubImm true true 2 1 1) ++ word (encStr64UOff 2 xsp (off+8)) ++
    word (encStr64UOff xsp xsp (off+24))

/-- LC_MAIN supplies argc/argv/envp in x0/x1/x2. Call the linked procedure with
the arena table, argc, argv and envp. It returns an unboxed exit status. The six
leaf stubs immediately preceding user code use the kernel register ABI. -/
def startup (entry : Nat) : Option (ByteArray × Symbols) := do
  let setup := encMov64 20 0 ++ encMov64 21 1 ++ encMov64 22 2 ++ word (encAddSubImm true true xsp xsp 64) ++
    mapArena heapBytes.toUInt64 0 ++ encMovImm64 2 128 ++ word (encStr64UOff 2 0 0) ++
    word (encStr64UOff 1 0 8) ++ mapArena workBytes.toUInt64 32 ++
    encMov64 0 xsp ++ encMov64 1 20 ++ encMov64 2 21 ++ encMov64 3 22 ++
    Encoding.fix (.func 1) (.imm26 (encBl 0)) ++ unixCall 1 ++ word encBrk
  let fail := encMovImm64 0 1 ++ unixCall 1 ++ word encBrk
  let mut code := (setup ++ fail).write (CodeBuf.empty userOff)
  let mut names : Symbols := #[("_start",0,code.size.toUInt64)]
  let first := userOff - 16 * calls.length
  guard (code.size ≤ first)
  code := code.padTo first
  for (sym,num) in calls do
    let stub := unixCall num ++ word encRet
    guard (stub.length == 16)
    names := names.push (sym,code.size.toUInt64,stub.length.toUInt64)
    code := stub.write code
  guard (code.size == userOff)
  return ((← code.resolve #[setup.length,userOff+entry] #[]).bytes,names)

private def segment (b : CodeBuf) (name : String) (va mem off len : Nat) (prot : UInt32)
    (sectionCount : UInt32 := 0) : CodeBuf :=
  let b := b.pushU32LE LC_SEGMENT_64 |>.pushU32LE (72 + 80*sectionCount)
  fixed16 b name |>.pushU64LE va.toUInt64 |>.pushU64LE mem.toUInt64
    |>.pushU64LE off.toUInt64 |>.pushU64LE len.toUInt64
    |>.pushU32LE prot |>.pushU32LE prot |>.pushU32LE sectionCount |>.pushU32LE 0

private def section64 (b : CodeBuf) (name seg : String) (off len : Nat) (flags : UInt32) :=
  fixed16 (fixed16 b name) seg |>.pushU64LE (base+off).toUInt64 |>.pushU64LE len.toUInt64
    |>.pushU32LE off.toUInt32 |>.pushU32LE 2 |>.zeros 8 |>.pushU32LE flags |>.zeros 12

-- Mach-O mapping granularity is 16 KiB. CodeDirectory hashing is
-- independently specified by its pageSize exponent (12).
def slots (limit : Nat) := (limit + 4095) / 4096
def signatureSize (limit : Nat) := 128 + 32 * slots limit

private def be (b : CodeBuf) (x : UInt32) :=
  b.push4 (x >>> 24).toUInt8 (x >>> 16).toUInt8 (x >>> 8).toUInt8 x.toUInt8

private def sign (input : ByteArray) (textSize : Nat) : ByteArray := Id.run do
  let n := input.size
  let size := signatureSize n
  -- One CSSLOT_CODEDIRECTORY at offset 24. Its v0x20400 fixed header
  -- occupies 88 bytes, followed by a 16-byte identifier field.
  let words : List UInt32 := [
    0xfade0cc0, size.toUInt32, 1, 0, 24, 0,
    0xfade0c02, (size-24).toUInt32, 0x20400, 0x20002, 104, 88, 0,
    (slots n).toUInt32, n.toUInt32, 0x2002000c, 0, 0, 0, 0, 0, 0,
    0, 0, 0, textSize.toUInt32, 0, 1]
  let mut b := fixed16 (words.foldl be (CodeBuf.empty size)) "sinter"
  for i in [:slots n] do
    let start := 4096*i
    b := b.put (sha256Final (sha256UpdateSlice sha256Init input start (min 4096 (n-start))))
  return b.bytes

/-- Hash the actual file page, including a short final page. -/
def pageDigest (input : ByteArray) (i : Nat) :=
  sha256Final (sha256UpdateSlice sha256Init input (4096*i) (min 4096 (input.size-4096*i)))

def digestBytes (input : ByteArray) :=
  (List.range (slots input.size)).flatMap fun i => (pageDigest input i).data.toList

theorem digest_length (input : ByteArray) :
    (digestBytes input).length = 32 * slots input.size := by
  have aux (is' : List Nat) :
      (is'.flatMap fun i => (pageDigest input i).data.toList).length = 32 * is'.length := by
    induction is' with
    | nil => rfl
    | cons i is' ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      have h : (pageDigest input i).data.toList.length = 32  := by
        rw [Array.length_toList]
        change (pageDigest input i).size = 32
        rw [pageDigest,sha256Final_size]
      omega
  rw [digestBytes,aux,List.length_range]

theorem signed_bytes (input : ByteArray) (t : Nat) :
    ∃ header : List UInt8, header.length = 128 ∧
      (sign input t).data.toList = header ++ digestBytes input := by
  have loop (is' : List Nat) (b : CodeBuf) :
      (is'.foldl (fun acc i => acc.put (pageDigest input i)) b).bytes.data.toList =
        b.bytes.data.toList ++ is'.flatMap (fun i => (pageDigest input i).data.toList) := by
    induction is' generalizing b with
    | nil => simp
    | cons i is' ih =>
      rw [List.foldl_cons,ih]
      simp only [CodeBuf.put,ByteArray.data_append,Array.toList_append,List.append_assoc,
        List.flatMap_cons]
  have hdr (ws : List UInt32) (b : CodeBuf) :
      (ws.foldl be b).size = b.size + 4*ws.length := by
    induction ws generalizing b with
    | nil => simp
    | cons w ws ih =>
      rw [List.foldl_cons,ih]
      have h : (be b w).size = b.size + 4 := by
        simp [be,CodeBuf.push4,CodeBuf.size,Nat.add_assoc]
      rw [h,List.length_cons]
      omega
  unfold sign
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Id.run_pure, pure_bind, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.range_eq_range']
  erw [loop]
  rw [digestBytes,List.range_eq_range']
  refine ⟨_,?_,rfl⟩
  have sz (b : CodeBuf) : b.bytes.data.toList.length = b.size := Array.length_toList
  rw [sz]
  have h (b : CodeBuf) : (fixed16 b "sinter").size = b.size + 16 := by
    simp only [fixed16,CodeBuf.size,CodeBuf.zeros,CodeBuf.put,ByteArray.size_append]
    rfl
  rw [h,hdr]
  rfl

private def commands (text : ByteArray) (textSize symCount sigOff : Nat)
    (sym : MachSymbols) : CodeBuf := Id.run do
  let link := textSize + page
  let sigSize := signatureSize sigOff
  let len := sigOff + sigSize - link
  let b := (CodeBuf.empty codeOff).pushU32LE MH_MAGIC_64 |>.pushU32LE CPU_TYPE_ARM64
    |>.pushU32LE 0 |>.pushU32LE 2 |>.pushU32LE 13 |>.pushU32LE 776
    |>.pushU32LE 0x200085 |>.pushU32LE 0
  let b := segment b "__PAGEZERO" 0 base 0 0 0
  let b := segment b "__TEXT" base textSize 0 textSize 5 1
  let b := section64 b "__text" "__TEXT" codeOff text.size 0x80000400
  let b := segment b "__DATA" (base+textSize) page textSize page 3 1
  let b := section64 b "__data" "__DATA" textSize page 0
  let b := segment b "__LINKEDIT" (base+link) (align page len) link len 1
  -- No rebases, imports or exports. All nlist entries are local.
  let b := b.pushU32LE 0x80000022 |>.pushU32LE 48 |>.zeros 40 |>.put sym.command
  let k := symCount.toUInt32
  let b := b.pushU32LE LC_DYSYMTAB |>.pushU32LE 80 |>.pushU32LE 0 |>.pushU32LE k
    |>.pushU32LE k |>.pushU32LE 0 |>.pushU32LE k |>.zeros 52
  let b := b.pushU32LE 14 |>.pushU32LE 32 |>.pushU32LE 12
    |>.put "/usr/lib/dyld".toUTF8 |>.padTo 664
  let b := b.pushU32LE LC_LOAD_DYLIB |>.pushU32LE 56 |>.pushU32LE 24 |>.pushU32LE 2
    |>.pushU32LE 0x10000 |>.pushU32LE 0x10000 |>.put "/usr/lib/libSystem.B.dylib".toUTF8 |>.padTo 720
  let b := b.pushU32LE 0x80000028 |>.pushU32LE 24 |>.pushU64LE codeOff.toUInt64 |>.pushU64LE 0
  let b := b.pushU32LE LC_BUILD_VERSION |>.pushU32LE 24 |>.pushU32LE 1
    |>.pushU32LE 0xb0000 |>.pushU32LE 0xb0000 |>.pushU32LE 0
  let b := b.pushU32LE LC_UUID |>.pushU32LE 24 |>.put ((sha256 text).extract 0 16)
  return b.pushU32LE 29 |>.pushU32LE 16 |>.pushU32LE sigOff.toUInt32 |>.pushU32LE sigSize.toUInt32

private def build (code : ByteArray) (xs : Symbols) (entry : Nat) : Option ByteArray := do
  guard (code.size % 4 == 0 && entry % 4 == 0 && entry < code.size && code.size < 2^32)
  guard (validRanges xs 0 code.size && xs.all fun (_,off,n) => off % 4 == 0 && n % 4 == 0)
  let (start,names) ← startup entry
  let text := start ++ code
  let names := names ++ shiftSymbols xs userOff
  let textSize := align page (codeOff+text.size)
  let link := textSize+page
  let sym ← emitMachO64Symtab names link (base+codeOff) text.size
  let sigOff := align 16 (link+sym.payload.size)
  guard (sigOff + signatureSize sigOff < 2^32)
  let b := commands text textSize names.size sigOff sym
  guard (b.size == 808)
  let b := b.padTo codeOff |>.put text |>.padTo link |>.put sym.payload |>.padTo sigOff
  return b.bytes ++ sign b.bytes textSize

def alignedSegment (va off size : Nat) : Bool :=
  va % page == 0 && off % page == 0 && size % page == 0

def headerOK (b : ByteArray) : Bool :=
  u32 b 0 == 0xfeedfacf && u32 b 4 == 0x0100000c && u32 b 12 == 2 &&
  u32 b 16 == 13 && u32 b 20 == 776 && 32 + u32 b 20 ≤ codeOff && codeOff < b.size

def segmentsOK (b : ByteArray) : Bool :=
  let t := u64 b 136
  let l := t+page
  u64 b 56 == 0 && u64 b 64 == base && u64 b 88 == 0 &&
  u64 b 128 == base && u64 b 144 == 0 && u64 b 152 == t && u64 b 160 == 5 + 2^32*5 &&
  alignedSegment (u64 b 128) (u64 b 144) t &&
  u64 b 208 == base+codeOff && u32 b 224 == codeOff && codeOff + u64 b 216 ≤ t &&
  u64 b 280 == base+t && u64 b 288 == page && u64 b 296 == t && u64 b 304 == page &&
  u64 b 312 == 3 + 2^32*3 && alignedSegment (u64 b 280) (u64 b 296) (u64 b 288) &&
  u64 b 432 == base+l && u64 b 448 == l && l + u64 b 456 == b.size &&
  u64 b 456 ≤ u64 b 440 && alignedSegment (u64 b 432) l (u64 b 440)

private def cmd (b : ByteArray) (p id n : Nat) :=
  u32 b p == id && u32 b (p+4) == n

def commandsOK (b : ByteArray) : Bool :=
  cmd b 32 25 72 && cmd b 104 25 152 && cmd b 256 25 152 && cmd b 408 25 72 &&
  cmd b 480 0x80000022 48 && cmd b 528 2 24 && cmd b 552 11 80 &&
  cmd b 632 14 32 && cmd b 664 12 56 && cmd b 720 0x80000028 24 &&
  cmd b 744 50 24 && cmd b 768 27 24 && cmd b 792 29 16 &&
  u64 b 728 == codeOff && u32 b 536 == u64 b 448 &&
  u32 b 536 + 16 * u32 b 540 == u32 b 544 &&
  u32 b 544 + u32 b 548 ≤ u32 b 800

def big (b : ByteArray) (i : Nat) :=
  let x := CodeBuf.readU32LE b i
  (x >>> 24).toNat + 256*(x >>> 16).toUInt8.toNat +
    65536*(x >>> 8).toUInt8.toNat + 16777216*x.toUInt8.toNat

def signatureOK (b : ByteArray) : Bool :=
  let p := u32 b 800
  let n := u32 b 804
  p % 16 == 0 && p+n == b.size && n == signatureSize p &&
  big b p == 0xfade0cc0 && big b (p+4) == n && big b (p+8) == 1 &&
  big b (p+12) == 0 && big b (p+16) == 24 && big b (p+24) == 0xfade0c02 &&
  big b (p+28)+24 == n && big b (p+32) == 0x20400 && big b (p+36) == 0x20002 &&
  big b (p+40) == 104 && big b (p+44) == 88 && big b (p+48) == 0 &&
  big b (p+52) == slots p && big b (p+56) == p && big b (p+60) == 0x2002000c &&
  big b (p+100) == u64 b 136 && big b (p+108) == 1

def check (b : ByteArray) :=
  headerOK b && segmentsOK b && commandsOK b && signatureOK b

end Darwin

open Darwin in
def writeStandaloneMachO64Exe (code : ByteArray) (xs : Symbols) (entry := 0) : Option ByteArray :=
  (build code xs entry).filter check

theorem mach_structure {code img : ByteArray} {xs : Symbols} {entry : Nat}
    (h : writeStandaloneMachO64Exe code xs entry = some img) :
    Darwin.headerOK img = true ∧ Darwin.segmentsOK img = true ∧
    Darwin.commandsOK img = true ∧ Darwin.signatureOK img = true := by
  have w := (Option.filter_eq_some_iff.mp h).2
  simpa only [Darwin.check, Bool.and_eq_true, and_assoc] using w

theorem mach_header {code img : ByteArray} {xs : Symbols} {entry : Nat}
    (h : writeStandaloneMachO64Exe code xs entry = some img) :
    u32 img 0 = 0xfeedfacf ∧ u32 img 4 = 0x0100000c ∧ u32 img 12 = 2 ∧
    u32 img 16 = 13 ∧ u32 img 20 = 776 ∧ 32 + u32 img 20 < img.size := by
  have w := (mach_structure h).1
  simp only [Darwin.headerOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at w
  omega

theorem mach_load_commands {code img : ByteArray} {xs : Symbols} {entry : Nat}
    (h : writeStandaloneMachO64Exe code xs entry = some img) :
    u32 img 720 = 0x80000028 ∧ u64 img 728 = Darwin.codeOff ∧
    u32 img 792 = 29 ∧ u32 img 796 = 16 ∧
    u32 img 544 + u32 img 548 ≤ u32 img 800 := by
  have w := (mach_structure h).2.2.1
  simp only [Darwin.commandsOK, Darwin.cmd, Nat.reduceAdd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at w
  omega

theorem mach_data_aligned {code img : ByteArray} {xs : Symbols} {entry : Nat}
    (h : writeStandaloneMachO64Exe code xs entry = some img) :
    u64 img 280 % Darwin.page = 0 ∧ u64 img 296 % Darwin.page = 0 ∧
    u64 img 288 = Darwin.page ∧ u64 img 296 + Darwin.page ≤ img.size := by
  have w := (mach_structure h).2.1
  simp only [Darwin.segmentsOK, Darwin.alignedSegment, Bool.and_eq_true, beq_iff_eq] at w
  omega

theorem mach_signature_extent {code img : ByteArray} {xs : Symbols} {entry : Nat}
    (h : writeStandaloneMachO64Exe code xs entry = some img) :
    let p := u32 img 800
    p % 16 = 0 ∧ p + u32 img 804 = img.size ∧
    p + 128 + 32 * Darwin.big img (p+52) = img.size := by
  have w := (mach_structure h).2.2.2
  simp only [Darwin.signatureOK, Darwin.signatureSize, Bool.and_eq_true, beq_iff_eq] at w
  dsimp
  omega

open Darwin in
/-- The CodeDirectory covers the same prefix named by LC_CODE_SIGNATURE.
The list equality includes every digest byte in increasing file order. -/
theorem mach_signed {code img : ByteArray} {xs : Symbols} {entry : Nat}
    (h : writeStandaloneMachO64Exe code xs entry = some img) :
    ∃ body : ByteArray, ∃ header : List UInt8, body.size = u32 img 800 ∧
      header.length = 128 ∧ img.data.toList = body.data.toList ++ header ++ digestBytes body := by
  have extent := (mach_signature_extent h).2.1
  have fmt := (mach_structure h).2.2.2
  have size : u32 img 804 = signatureSize (u32 img 800) := by
    simp only [signatureOK,Bool.and_eq_true,beq_iff_eq] at fmt
    grind
  have finish (body : ByteArray) (t : Nat) (eq : body ++ sign body t = img) :
      ∃ b : ByteArray, ∃ header : List UInt8, b.size = u32 img 800 ∧
        header.length = 128 ∧ img.data.toList = b.data.toList ++ header ++ digestBytes b := by
    obtain ⟨header,len,rep⟩ := signed_bytes body t
    have bytes : img.data.toList = body.data.toList ++ header ++ digestBytes body := by
      rw [← eq,ByteArray.data_append,Array.toList_append,rep,List.append_assoc]
    have n := congrArg List.length bytes
    simp only [List.length_append,Array.length_toList,len,digest_length] at n
    change img.size = body.size + 128 + _ at n
    simp only [signatureSize,slots] at size n
    exact ⟨body,header,by omega,len,bytes⟩
  have raw := (Option.filter_eq_some_iff.mp h).1
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at raw
  obtain ⟨_,_,_,_,⟨_,_⟩,_,_,_,_,_,_,_,eq⟩ := raw
  exact finish _ _ eq

end Sinter.Object.NativePorts
