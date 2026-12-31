/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Stacklet
import Sinter.Runtime.Allocator
import Sinter.Object.Elf64Exe

/-! Single-owner Linux reactor. One waiter per descriptor, level-triggered
EPOLLONESHOT and a fresh ADD after every DEL. A readiness notification
only authorizes a retry. The suspended call retains its buffer, exact
length and fd on the slab. No allocation, C trampoline, worker thread or
user-space polling is required. All pointers are trusted native pointers.
The owner serializes registration, cancellation, close and dispatch. -/

set_option autoImplicit false
namespace Sinter.Object.AsyncPort
open Sinter.Backend Sinter.Backend.X64 Sinter.Runtime.Stacklet
open Sinter.Object.NativePorts.X64Asm

inductive Port where
  | read | write | accept | connect | enter | retry | connecting | blocked
  | perform | socketError | result | arm | cancel | dispatch | wait | fault
  deriving DecidableEq, Repr

private def target (p : Port) := Encoding.fix (.block 1 p.ctorIdx) .rel32
def invoke (p : Port) := Encoding.one 0xe8 ++ target p
private def go (p : Port) := Encoding.one 0xe9 ++ target p
private def br (cc : UInt8) (p : Port) := jccOp cc ++ target p
private def save := [encPush rbx, encPush r12, encPush r13, encPush r14, encPush r15]
private def restore := [encPop r15, encPop r14, encPop r13, encPop r12, encPop rbx, encRet]

/-- read/write(self,fd,buf,len), accept(self,fd,addr,addrlenPtr),
connect(self,fd,addr,addrlen). Partial successes, EOF and negative errno
are returned directly. As with raw write the caller owns SIGPIPE policy.
Timerfd and eventfd use read with an eight-byte destination. -/
private def operations : List (Port × List Encoding) := [
  (.read,[imm rax 0, go .enter]),
  (.write,[imm rax 1, go .enter]),
  (.accept,[imm rax 288, go .enter]),
  (.connect,[imm rax 42]),
  (.enter,save ++ [mov rbx rdi, mov r12 rsi, mov r13 rdx, mov r14 rcx, mov r15 rax]),
  (.retry,[mov rdi r12, mov rsi r13, mov rdx r14, imm r10 Linux.fdFlags,
    mov rax r15, syscall, cmpI r15 42, br 4 .connecting,
    cmpI rax (-4), br 4 .retry, cmpI rax (-11), br 5 .result, go .blocked]),
  (.connecting,[cmpI rax (-115), br 4 .blocked, cmpI rax (-114), br 4 .blocked,
    cmpI rax (-4), br 5 .result]),
  (.blocked,[mov rdi rbx, mov rdx r12, imm rsi 4, cmpI r15 1, br 4 .perform,
    cmpI r15 42, br 4 .perform, imm rsi 1]),
  (.perform,[SysV.invoke .suspend, cmpI r15 42, br 5 .retry]),
  -- Non-blocking connect completes through SO_ERROR, including refusal.
  (.socketError,[subI rsp 16, imm rax 4, store rsp rax 8, mov rdi r12,
    imm rsi 1, imm rdx 4, mov r10 rsp, lea r8 (atReg rsp 8), Linux.getsockopt,
    load32 rdx (atReg rsp 0), addI rsp 16, cmpI rax (-4), br 4 .socketError,
    testR rax rax, br 8 .result, subR rax rdx]),
  (.result,restore)]

/-- arm(epfd,child,ticket,index) returns the kernel result. epoll_data
contains both the 32-bit index and the generation ticket. Reject overflow
instead of truncating a ticket. The caller owns the handle until ADD
succeeds, including on EEXIST. A failed ADD can therefore be dropped. -/
private def arm : List Encoding :=
  [cmpLoad rdx (atReg rsi 0), br 5 .fault, mov rax rdx, andI32 rax 3,
   cmpI rax 2, br 5 .fault, mov rax rdx, shr rax 32, br 5 .fault,
   mov rax rcx, shr rax 32, br 5 .fault, encShiftImm true 4 rdx 32,
   addR rdx rcx, subI rsp 16, store rsp rdx 4, load rax rsi 80,
   encGrp1Imm false 1 rax 0x40000000, store32 rax (atReg rsp 0),
   load rdx rsi 88, imm rsi 1, mov r10 rsp, Linux.epollCtl, addI rsp 16, encRet]

private def del := [imm rsi 2, imm r10 0, Linux.epollCtl, testR rax rax, br 8 .fault]

/-- cancel(epfd,child,ticket). Remove interest before releasing the roots.
The descriptor itself still belongs to the application. -/
private def cancel : List Encoding :=
  [cmpLoad rdx (atReg rsi 0), br 5 .fault, mov rax rdx, andI32 rax 3,
   cmpI rax 2, br 5 .fault, mov r8 rsi, mov r9 rdx, load rdx r8 88] ++ del ++
  [mov rdi r8, mov rsi r9, Encoding.one 0xe9 ++ Encoding.fix (.block 0 Entry.drop.ctorIdx) .rel32]

/-- dispatch(epfd,parent,base,count) blocks for one live event, checks
its ticket, disarms the descriptor, and resumes with the kernel mask.
The handler receives the same triple as spawn, possibly *another* wait.
The x86-64 epoll_event is packed, with data at offset four. -/
private def waitReady (l : Layout) : List Encoding :=
  [mov rdi rbx, mov rsi rsp, imm rdx 1, imm r10 (-1), Linux.epollPwait,
   cmpI rax (-4), br 4 .wait, cmpI rax 1, br 5 .fault,
   load32 r15 (atReg rsp 4), cmpR r15 r14, br 3 .fault, imm rax l.bytes.toUInt64,
   encImulRr true r15 rax, addR r15 r13, load32 r9 (atReg rsp 8),
   cmpLoad r9 (atReg r15 0), br 5 .wait, mov rdi rbx, load rdx r15 88] ++ del ++
  [mov rdi r15, mov rsi r9, mov rdx r12, load32 rcx (atReg rsp 0),
   addI rsp 16, SysV.invoke .resume] ++ restore

/-- Link block tables zero and one with CodeBuf.resolve. Callers may
supply their own entry point before the two tables. -/
def emit (l : Layout) (start : CodeBuf) : Option (CodeBuf × Array (Array Nat)) := do
  let (buf,slots) ← Sinter.Runtime.Stacklet.emit start (← SysV.blocks l)
  let mut b := buf
  let mut offsets := #[]
  let blocks := operations ++ [
    (.arm,arm), (.cancel,cancel),
    (.dispatch,save ++ [mov rbx rdi, mov r12 rsi, mov r13 rdx, mov r14 rcx, subI rsp 16]),
    (.wait,waitReady l), (.fault,[encUd2])]
  for (p,code) in blocks do
    guard (p.ctorIdx == offsets.size)
    offsets := offsets.push b.size
    for e in code do b := e.write b
  guard (offsets.size == Port.fault.ctorIdx + 1)
  return (b,#[slots,offsets])

namespace Bench
open Sinter.Object.Elf64Exe

/-! Emit an executable with no external symbols. R15 holds the handler
and its scratch area, R14 the epoll fd, R12 the current slot and R13
its index. The benchmark body has a fixed, audited nonrecursive call
chain. Its two root slots double as descriptor and buffer storage in
the rootless I/O body. Deeper programs should use the default slab. -/

def layout : Layout := {bytes := 384, roots := 2}
def fibers : Nat := 10000
def rounds : Nat := 200000
def wakes : Nat := 1000

inductive Test where
  | run | stale | afterDrop | afterReturn | sockets
  deriving DecidableEq, BEq, Repr

private inductive Label where
  | start | ping | rearm | setup | makePipe | launch | wake | writePipe | advance
  | pump | finish | reader | yieldLoop | owned | counter | failure
  | network | pending | deliver | delivered | accepted | dial | send
  deriving DecidableEq

private abbrev Block := Label × List Encoding
private def ref (l : Label) := Encoding.fix (.block 2 l.ctorIdx) .rel32
private def jump (l : Label) := Encoding.one 0xe9 ++ ref l
private def cond (cc : UInt8) (l : Label) := jccOp cc ++ ref l
private def address (r : PReg) (t : Target) :=
  Encoding.three (rex true (r ≥ 8) false false) 0x8d (modrm 0 r 5) ++ Encoding.fix t .rel32

private def check := testR rax rax ++ cond 8 .failure
private def expect (n : Int) := cmpI rax n ++ cond 5 .failure
private def exitWith (n : UInt64) := imm rdi n ++ Linux.invoke 60 ++ encUd2

private def now : List Encoding :=
  [imm rdi 1, lea rsi (atReg r15 160), Linux.invoke 228, check,
   load rax r15 160, imm rdx 1000000000, encImulRr true rax rdx, addMem rax (atReg r15 168)]

private def spawn (entry : Label) : List Encoding :=
  [mov rdi r12, mov rsi r15, address rdx (.block 2 entry.ctorIdx),
   lea r8 (atReg r15 224), address r9 (.func 0), SysV.invoke .spawn,
   cmpR rax r12, cond 5 .failure, cmpI rcx 2, cond 5 .failure]

private def resumeWith (ticket : UInt64) :=
  [mov rdi r12, imm rsi ticket, mov rdx r15, imm rcx 37, SysV.invoke .resume]

private def view (off baseOff : Int) :=
  [lea rax (atReg r15 baseOff), store r15 rax off, imm rax 4095,
   store r15 rax (off+8), incR rax, store r15 rax (off+16)]

/-- Two owners of one object per fiber. First cancel via eventfd without
resuming, then return normally. Check the actual Perceus header, queue
depth and last-reference work item, all written by emitted drop_lazy. -/
private def preflight (t : Test) : List Encoding :=
  [imm rdi 0, imm rsi (12288 + fibers*layout.bytes).toUInt64, imm rdx 3,
   imm r10 34, imm r8 (-1), imm r9 0, Linux.invoke 9, check, mov r15 rax,
   Linux.epollCreate, check, mov r14 rax] ++
  (if t == .sockets then [jump .network] else []) ++ view 224 4096 ++ view 256 8192 ++
  [imm rax 4, store r15 rax 4352, imm rdi 0, Linux.eventfd, check, mov rbx rax,
   lea r12 (atReg r15 1024), mov rcx rbx] ++ spawn .owned ++
  [mov rdi r14, mov rsi r12, mov rdx rcx, imm rcx 0, invoke .arm, expect 0,
   mov rdi r14, mov rsi r12, imm rdx 2, invoke .cancel,
   load rax r15 4352, expect 2, load rax r12 96, expect 0] ++
  (if t == .afterDrop then resumeWith 2 ++ [jump .failure] else []) ++
  [lea r12 (atReg r15 1408), mov rcx rbx] ++ spawn .owned ++ resumeWith 2 ++
  [expect 0, cmpI rdx 37, cond 5 .failure, load rax r15 4352, expect 0,
   load rax r15 4112, expect 1,
   load rax r15 (8192 + Sinter.Perceus.ReturnABI.dropBase.toNat), expect 256,
   mov rdi rbx, Linux.close, check] ++
  (if t == .afterReturn then resumeWith 2 ++ [jump .failure] else []) ++
  [lea r12 (atReg r15 1792), imm rcx 0] ++ spawn .yieldLoop ++
  (if t == .stale then resumeWith 2 ++ [cmpI rcx 6, cond 5 .failure] ++
    resumeWith 2 ++ [jump .failure] else []) ++
  [imm r13 rounds.toUInt64] ++ now ++ [mov rbx rax, imm rcx 2]

private def beginIO : List Block := [
  (.ping,[mov rdi r12, mov rsi rcx, mov rdx r15, imm rcx 37,
    SysV.invoke .resume, decR r13, cond 5 .ping, cmpI rcx (2+4*rounds),
    cond 5 .failure] ++ now ++
    [subR rax rbx, store r15 rax 320, mov rdi r12, imm rsi (2+4*rounds).toUInt64, SysV.invoke .drop,
     imm rdi 0, Linux.eventfd, check, mov rbx rax, storeOne (atReg r15 208),
     lea r12 (atReg r15 2176), mov rcx rbx] ++ spawn .counter ++ [imm r13 wakes.toUInt64]),
  -- A single eventfd with no queue ahead. Time from just before the
  -- write through the read, next EAGAIN and return to the handler.
  (.rearm,[mov rdi r14, mov rsi r12, load rdx r12 0, imm rcx 0, invoke .arm, expect 0] ++
    now ++ [store r15 rax 384, mov rdi rbx, lea rsi (atReg r15 208), imm rdx 8,
      Linux.write, expect 8, mov rdi r14, mov rsi r15, mov rdx r12, imm rcx 1,
      invoke .dispatch, cmpR rax r12, cond 5 .failure] ++ now ++
    [subMem rax (atReg r15 384), addTo rax (atReg r15 376), decR r13, cond 5 .rearm,
     mov rdi r12, imm rsi (2+4*wakes).toUInt64, SysV.invoke .drop, mov rdi rbx,
     Linux.close, check, lea r12 (atReg r15 12288)] ++ now ++ [mov rbx rax]),
  -- Even slots wait for a disarmed timer. Odd slots wait on empty pipes.
  (.setup,[lowBit r13, cond 5 .makePipe, Linux.timerfdCreate, check,
    store r12 rax 128, jump .launch]),
  (.makePipe,[lea rdi (atReg r12 128), Linux.pipe2, check]),
  (.launch,[load32 rcx (atReg r12 128)] ++ spawn .reader ++
    [cmpMem (atReg r12 80) 1, cond 5 .failure, cmpLoad rdx (atReg r12 88), cond 5 .failure,
     mov rdi r14, mov rsi r12, mov rdx rcx, mov rcx r13, invoke .arm, expect 0,
     addI r12 layout.bytes, incR r13, cmpI r13 fibers, cond 5 .setup,
     store r15 r13 328, imm rax 1000000, store r15 rax 200,
     lea r12 (atReg r15 12288), imm r13 0] ++ now ++
    [subR rax rbx, store r15 rax 336] ++ now ++ [mov rbx rax])]

private def runIO : List Block := [
  (.wake,[lowBit r13, cond 5 .writePipe, load32 rdi (atReg r12 128), imm rsi 0,
    lea rdx (atReg r15 176), imm r10 0, Linux.timerfdSettime, check, jump .advance]),
  (.writePipe,[load32 rdi (atReg r12 132), lea rsi (atReg r15 208), imm rdx 8,
    Linux.write, expect 8, Linux.close, check]),
  (.advance,[addI r12 layout.bytes, incR r13, cmpI r13 fibers, cond 5 .wake,
    imm r13 0] ++ now ++ [store r15 rax 344]),
  -- None of these private fds has another reader. Every retry must
  -- return exactly one 64-bit word, with the expected value.
  (.pump,[mov rdi r14, mov rsi r15, lea rdx (atReg r15 12288), imm rcx fibers.toUInt64,
    invoke .dispatch, expect 0, cmpI rdx 1, cond 5 .failure, incR r13,
    cmpI r13 fibers, cond 5 .pump]),
  (.finish,now ++
    [mov rdx rax, subMem rdx (atReg r15 344), store r15 rdx 344,
     subR rax rbx, store r15 rax 352, store r15 r13 360, mov rdi r14, Linux.close,
     check, imm rdi 0, lea rsi (atReg r15 512), Linux.invoke 98, check,
     load rax r15 544, store r15 rax 368, imm rdi 1, lea rsi (atReg r15 320),
     imm rdx 64, Linux.write, expect 64, exitWith 0])]

private def bodies : Option (List Block) := do
  let live : Sinter.Ir.ObserveEntry :=
    ⟨0,0,0,0,#[(0,.gpr r10),(1,.stackSlot (-8))]⟩
  let capture ← SysV.capture layout 0 live [0,1]
  return [
    (.reader,[encPush rbx, mov rbx rdi, lea rdx (atReg rdi 136), imm rcx 8,
      invoke .read, expect 8, load32 rdi (atReg rbx 128), Linux.close, check,
      load rax rbx 136, encPop rbx, encRet]),
    (.yieldLoop,[encPush r12, mov rdi r12, imm rsi 7, imm rdx 19, SysV.invoke .suspend,
      encPop r12, expect 37, jump .yieldLoop]),
    (.owned,[encPush rbp, mov rbp rsp, imm r10 256, encPush r10, subI rsp 8,
      mov rdx rdi, capture, mov rdx rsi, imm rsi 1, SysV.invoke .suspend,
      mov rsp rbp, encPop rbp, encRet]),
    (.counter,[encPush rbx, mov rbx rsi, lea rdx (atReg rdi 136), imm rcx 8, invoke .read,
      expect 8, load rax r12 136, expect 1, mov rdi r12, mov rsi rbx, encPop rbx, jump .counter]),
    (.failure,[exitWith 70])]

/-- Separate loopback smoke test. Force a blocked eventfd writer, then
park accept before initiating a nonblocking TCP connection. Use an
ephemeral port and handle either order of the two readiness events. -/
private def network : List Block :=
  let socket := [imm rdi 2, imm rsi 1, imm rdx 0, Linux.socket, check]
  let register := [mov rdi r14, mov rsi r12, mov rdx rcx, mov rcx r13, invoke .arm, expect 0]
  let poll := [mov rdi r14, mov rsi r15, lea rdx (atReg r15 1408), imm rcx 2, invoke .dispatch,
    expect 0, testR rdx rdx, cond 8 .failure]
  [(.network,[imm rdi 0, Linux.eventfd, check, mov rbx rax, imm rax (-2), store r15 rax 736,
      mov rdi rbx, lea rsi (atReg r15 736), imm rdx 8, Linux.write, expect 8,
      lea r12 (atReg r15 1024), mov rcx rbx, imm r13 0] ++ spawn .send ++ register ++
    [mov rdi rbx, lea rsi (atReg r15 736), imm rdx 8, Linux.read, expect 8,
     mov rdi r14, mov rsi r15, mov rdx r12, imm rcx 1, invoke .dispatch,
     expect 0, cmpI rdx 8, cond 5 .failure, mov rdi rbx,
     lea rsi (atReg r15 736), imm rdx 8, Linux.read, expect 8,
     load rax r15 736, expect 1, mov rdi rbx, Linux.close, check] ++ socket ++
    [mov rbx rax, imm rax 0x0100007f00000002, store r15 rax 704,
     mov rdi rbx, lea rsi (atReg r15 704), imm rdx 16, Linux.invoke 49, check,
     imm rsi 4, Linux.invoke 50, check, imm rax 16, store r15 rax 720,
     lea rsi (atReg r15 704), lea rdx (atReg r15 720), Linux.invoke 51, check,
     lea r12 (atReg r15 1408), mov rcx rbx] ++ spawn .accepted ++ register ++
    socket ++ [store r15 rax 744, mov rcx rax, lea r12 (atReg r15 1792),
     load rax r15 704, store r12 rax 128, mov rdi r12, mov rsi r15,
     address rdx (.block 2 Label.dial.ctorIdx), SysV.invoke .spawn,
     imm r13 1, testR rax rax, cond 5 .pending, testR rdx rdx,
     cond 5 .failure, jump .deliver]),
   (.pending,register ++ [incR r13]),
   (.deliver,poll ++ [testR rdx rdx, cond 4 .delivered, store r15 rdx 752]),
   (.delivered,[decR r13, cond 5 .deliver, load rdi r15 752, testR rdi rdi,
     cond 4 .failure, Linux.close, check, load rdi r15 744, Linux.close, check,
     mov rdi rbx, Linux.close, check, mov rdi r14, Linux.close, check, exitWith 0]),
   (.accepted,[imm rdx 0, imm rcx 0, go .accept]),
   (.dial,[lea rdx (atReg rdi 128), imm rcx 16, go .connect]),
   (.send,[lea rdx (atReg rdi 128), storeOne (atReg rdx 0), imm rcx 8, go .write])]

/-- Output is eight LE64 words, namely switch loop ns (two switches per
round), simultaneous registrations, setup ns, dispatch ns, wake plus
dispatch ns, verified completions, Linux ru_maxrss in KiB, and total
eventfd round-trip ns for `wakes` iterations. Negative
tests must terminate with SIGILL. A normal failure exits with status 70. -/
def executable (t : Test := .run) : Option ByteArray := do
  let (dropCode,witness) ← emitModuleX64 {funcs := #[Sinter.Runtime.dropLazyFunc], entryFunc := 0}
  let dropEntry := (← witness.funcs[0]?).entryOff
  let mut b := CodeBuf.empty 8192
  let mut offsets := #[]
  for (label,block) in [(.start,preflight t)] ++ beginIO ++ runIO ++ (← bodies) ++
      (if t == .sockets then network else []) do
    guard (label.ctorIdx == offsets.size)
    offsets := offsets.push b.size
    for e in block do b := e.write b
  let (ports,tables) ← emit layout b
  let imageCode := ports.padTo codeOff
  let text ← (imageCode.put dropCode).resolve #[imageCode.size + dropEntry] (tables.push offsets)
  let image := ByteArray.mk ⟨exeHeader (startOff + text.size)⟩ ++ text.bytes
  guard (checkStandaloneElf64Exe image)
  return image

end Bench
end Sinter.Object.AsyncPort
