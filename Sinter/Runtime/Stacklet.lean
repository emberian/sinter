/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.NativePorts

/-! One-shot delimited stacks. The owner carves fresh, zeroed slots from
a non-moving arena. Retire the arena only after all outstanding handles
are gone. In particular never clear a retired slot for reuse. The root
handler needs a header of its own, but can keep its ordinary OS stack.

The low two bits of the aligned state word encode fresh, running, parked,
closed. Every resume advances the generation, even when the same fiber
immediately performs again. A handle is the pair (slot address, parked
word). Only the running owner may publish. Contending resume/drop callers
must claim that exact word before reading anything else in the slot. -/

set_option autoImplicit false
namespace Sinter.Runtime.Stacklet
open Sinter.Backend Sinter.Ir

structure Layout where
  bytes : Nat := 8192
  roots : Nat := 8
  deriving Repr

/-- A static stack budget is required, including the body, its calls and
any ABI red zone. This primitive does not grow or copy active frames. -/
def Layout.fits (l : Layout) (header budget : Nat) : Bool :=
  l.bytes % 16 == 0 && header + 8*l.roots + budget ≤ l.bytes && l.bytes ≤ 32768

def Layout.slot (l : Layout) (base i : Nat) := base + l.bytes * i

def tagBase : Nat := 4
def running (generation : Nat) := tagBase * generation + 1
def parked (generation : Nat) := running generation + 1
def closed (generation : Nat) := parked generation + 1
def resumeDelta := tagBase - 1

structure Handle where
  slot : Nat
  ticket : Nat
  deriving DecidableEq, Repr

/-- Abstract semantics of one successful compare/exchange, including the
guard against a wrapping add. Failure denotes the trap path. -/
def claim (slot word : Nat) (h : Handle) (resume : Bool) : Option Nat :=
  let delta := if resume then resumeDelta else 1
  if h.slot = slot ∧ h.ticket = word ∧ h.ticket % tagBase = 2 ∧
      h.ticket + delta < 2^64 then some (h.ticket + delta) else none

/-- The ownership pass supplies an ordered list of *owned* live virtual
registers. Reject a missing or repeated owner. Different owners of the
same object are distinct references and must both reach drop_lazy. -/
def ownedLocations (pt : ObserveEntry) (owned : List VReg) : Option (List PhysLoc) := do
  guard owned.Nodup
  owned.mapM fun v => do
    let [(_,loc)] := pt.liveMap.toList.filter (·.1 == v) | failure
    return loc

/-- Relocations in block table zero, shared by both implementations.
The first four entries are public. -/
inductive Entry where
  | spawn | suspend | resume | drop | release | next | released | trap
  deriving DecidableEq, Repr

abbrev Blocks := List (Entry × List Encoding)

def emit (start : CodeBuf) (blocks : Blocks) : Option (CodeBuf × Array Nat) := do
  let mut b := start
  let mut offsets := #[]
  for (l,code) in blocks do
    guard (l.ctorIdx == offsets.size)
    offsets := offsets.push b.size
    for e in code do b := e.write b
  guard (offsets.size == Entry.trap.ctorIdx + 1)
  return (b,offsets)

def link (blocks : Blocks) : Option (ByteArray × Array Nat) := do
  let (b,offsets) ← emit (CodeBuf.empty 1024) blocks
  return ((← b.resolve #[] #[offsets]).bytes,offsets)

/-! Calling convention, in ABI argument order on both machines
* spawn(fresh, parent, entry, argument, arenas, drop_lazy)
* resume(child, ticket, parent, value)
* suspend(child, effect, payload) returns the supplied resume value
* drop(child, ticket) consumes a suspended continuation
* entry(child, argument) returns a final payload

Spawn/resume return child, payload, ticket in RAX/RDX/RCX or X0/X1/X2.
A null child means completion. The suspended child's effect is at +80.
Parent and child must be distinct slots. Authority to run a parent and
its ordinary Perceus arena remains local to the owning domain.

+0 state, +8 parent, +16 SP, +24 FP, +32 return PC, +40..72 saves,
+80 effect, +88 payload, +96 live count, +104 drop_lazy, +112 arenas,
+120 FP control. ARM extends the register save area at +128. The packed
root vector follows the header. An outer frame owns the vector prefix
while an inner frame is live. Capture before perform, and refresh on
return, excluding any ownership moved into the result. -/

namespace SysV
open X64 Sinter.Object.NativePorts.X64Asm

def header : Nat := 128

private def target (l : Entry) := Encoding.fix (.block 0 l.ctorIdx) .rel32
def invoke (l : Entry) := Encoding.one 0xe8 ++ target l
private def branch (cc : UInt8) (l : Entry) := jccOp cc ++ target l
private def go (l : Entry) := Encoding.one 0xe9 ++ target l
private def bad := branch 5 .trap

/-- Materialize the owned portion of an ObservePt into the stable shadow
vector. RDX holds the slot and RAX is scratch, both reserved in Sinter.
Only lowering-time work depends on the live map. -/
def capture (l : Layout) (first : Nat) (pt : ObserveEntry) (owned : List VReg) :
    Option Encoding := do
  let locs ← ownedLocations pt owned
  guard (first + locs.length ≤ l.roots && l.fits header 0)
  let mut code := Encoding.nil
  for (loc,i) in locs.zipIdx do
    let off := header + 8*(first+i)
    let src ← match loc with
      | .gpr r => do
        guard (r < 16 && r != rdx && r != rax)
        pure (store rdx r off)
      | .stackSlot d => pure (load rax rbp d.toInt ++ store rdx rax off)
      | .constVal w => pure (imm rax w ++ store rdx rax off)
      | .simd _ => failure
    code := code ++ src
  return code ++ imm rax (first + locs.length).toUInt64 ++ store rdx rax 96

private def fp (base : PReg) (save : Bool) :=
  rexOpt32 false false (base ≥ 8) ++ Encoding.two 0x0f 0xae ++
    memBaseDisp (if save then 3 else 2) base 120 ++
  rexOpt32 false false (base ≥ 8) ++ Encoding.one 0xd9 ++
    memBaseDisp (if save then 7 else 5) base 124

private def save (p : PReg) : List Encoding :=
  [encPop r11, store p rsp 16, store p rbp 24, store p r11 32,
   store p rbx 40, store p r12 48, store p r13 56, store p r14 64,
   store p r15 72, fp p true]

private def restore (p : PReg) : List Encoding :=
  [load rsp p 16, load rbp p 24, load r11 p 32, load rbx p 40,
   load r12 p 48, load r13 p 56, load r14 p 64, load r15 p 72,
   fp p false, encPush r11]

-- LOCK CMPXCHG [rdi],r10. Never accept a running or closed ticket, even
-- if an erroneous caller passes the current word.
def cas := Encoding.four 0xf0 0x4c 0x0f 0xb1 ++ Encoding.one 0x17

private def acquire (resume : Bool) : List Encoding :=
  [mov rax rsi, andI32 rsi 3, cmpI rsi 2, bad, mov r10 rax,
   addI r10 (if resume then resumeDelta else 1), branch 2 .trap, cas, bad]

def stackletSpawn (l : Layout) : List Encoding :=
  [cmpR rdi rsi, branch 4 .trap, imm rax 0, imm r10 1, cas, bad,
   store rdi rsi 8, storeZero (atReg rdi 96), store rdi r9 104, store rdi r8 112] ++
  save rsi ++
  [mov r12 rdi, lea rsp (atReg rdi l.bytes), mov rsi rcx, callReg rdx,
   mov rdi r12, store rdi rax 88, load r8 rdi 8, load r10 rdi 0, addI r10 2,
   store rdi r10 0] ++ restore r8 ++ [go .release]

/-- Switch SP before publishing. A winning consumer can immediately
overwrite the child stack without racing the producer's return. -/
def stackletSuspend : List Encoding :=
  [load rcx rdi 0, mov rax rcx, andI32 rax 3, cmpI rax 1, bad,
   incR rcx, store rdi rsi 80, store rdi rdx 88, load r8 rdi 8] ++
  save rdi ++ restore r8 ++ [mov rax rdi, store rdi rcx 0, encRet]

def stackletResume : List Encoding :=
  [cmpR rdi rdx, branch 4 .trap] ++ acquire true ++ [store rdi rdx 8] ++
  save rdx ++ restore rdi ++ [mov rax rcx, encRet]

def stackletDrop : List Encoding := acquire false ++ [go .release]

/-- Completion and cancellation both drain on the handler's stack. Pop a
root before calling the standard Sinter drop procedure with its arena. -/
def blocks (l : Layout := {}) : Option Blocks := do
  guard (l.fits header 160)
  return [
    (.spawn,stackletSpawn l), (.suspend,stackletSuspend),
    (.resume,stackletResume), (.drop,stackletDrop),
    (.release,[encPush rbx, mov rbx rdi]),
    (.next,[load rcx rbx 96, testR rcx rcx, branch 4 .released,
      decR rcx, store rbx rcx 96, loadAt rsi (indexed rbx rcx header 3),
      load rdi rbx 112, load rax rbx 104, callReg rax, go .next]),
    (.released,[load rdx rbx 88, encPop rbx, imm rax 0, imm rcx 0, encRet]),
    (.trap,[encUd2])]

end SysV

namespace AAPCS
open Arm64

def header : Nat := 240
private def w := Encoding.word
private def ldr (dst base : AReg) (off : Nat) := w (encLdr64UOff dst base off)
private def str (src base : AReg) (off : Nat) := w (encStr64UOff src base off)
private def cmp (a b : AReg) := w (encCmpReg true a b)
private def add (dst src : AReg) (n : Nat) := w (encAddSubImm true false dst src n.toUInt32)
private def go (l : Entry) := Encoding.fix (.block 0 l.ctorIdx) (.imm26 (encB 0))
private def branch (cc : UInt32) (l : Entry) :=
  Encoding.fix (.block 0 l.ctorIdx) (.imm19 (0x54000000 + cc))
def invoke (l : Entry) := Encoding.fix (.block 0 l.ctorIdx) (.imm26 (encBl 0))

/-- X14 is the slot and X13 is scratch, both reserved by the emitter. -/
def capture (l : Layout) (first : Nat) (pt : ObserveEntry) (owned : List VReg) :
    Option Encoding := do
  let locs ← ownedLocations pt owned
  guard (first + locs.length ≤ l.roots && l.fits header 0)
  let mut code := Encoding.nil
  for (loc,i) in locs.zipIdx do
    let off := header + 8*(first+i)
    let src ← match loc with
      | .gpr r => do
        guard (r < 31 && r != 13 && r != 14)
        pure (str r 14 off)
      | .stackSlot d => do
        guard (0 ≤ d.toInt && d.toInt < 32768 && d.toInt % 8 == 0)
        pure (ldr 13 29 d.toInt.toNat ++ str 13 14 off)
      | .constVal v => pure (encMovImm64 13 v ++ str 13 14 off)
      | .simd _ => failure
    code := code ++ src
  return code ++ encMovImm64 13 (first+locs.length).toUInt64 ++ str 13 14 96

-- AAPCS64 preserves the low halves D8-D15, X19-X29, SP and FPCR.
-- The paired D-register forms have the same offset scale as STP/LDP X.
private def context (p : AReg) (save : Bool) : List Encoding :=
  let pair := if save then encStp64 2 else encLdp64 2
  let d (r : AReg) (off : Int) := w (pair r (r+1) p off ^^^ 0xc4000000)
  let move := if save then str else ldr
  (if save then [encMov64 16 xsp, w 0xd53b4411] else []) ++
  [w (pair 16 29 p 16), w (pair 30 19 p 32), w (pair 20 21 p 48),
   w (pair 22 23 p 64), move 17 p 120, w (pair 24 25 p 128),
   w (pair 26 27 p 144), move 28 p 160, d 8 176, d 10 192, d 12 208, d 14 224] ++
  (if save then [] else [encMov64 xsp 16, w 0xd51b4411])

/-- LDAXR X11,[X0], compare expected X9, STLXR W12,X10,[X0].
Only a failed exclusive store retries. A mismatch always traps. -/
def cas : List Encoding :=
  [w 0xc85ffc0b, cmp 11 9, branch 1 .trap, w 0xc80cfc0a, w 0x35ffff8c]

private def checkTag (r : AReg) (tag : UInt64) : List Encoding :=
  [encMovImm64 11 3, w (encAndReg true 11 r 11), encMovImm64 12 tag,
   cmp 11 12, branch 1 .trap]

private def acquire (resume : Bool) :=
  checkTag 1 2 ++ [encMov64 9 1, add 10 1 (if resume then resumeDelta else 1),
    cmp 10 9, branch 3 .trap] ++ cas

def stackletSpawn (l : Layout) : List Encoding :=
  [cmp 0 1, branch 0 .trap, encMovImm64 9 0, encMovImm64 10 1] ++ cas ++
  [str 1 0 8, str 31 0 96, str 5 0 104, str 4 0 112] ++ context 1 true ++
  [encMov64 19 0, encMovImm64 16 l.bytes.toUInt64, w (encAddReg true 16 0 16),
   encMov64 xsp 16, encMov64 1 3, w 0xd63f0040, -- BLR X2
   str 0 19 88, encMov64 0 19, ldr 8 0 8, ldr 10 0 0, add 10 10 2,
   w 0xc89ffc0a] ++ context 8 false ++ [go .release]

def stackletSuspend : List Encoding :=
  [ldr 9 0 0] ++ checkTag 9 1 ++
  [str 1 0 80, str 2 0 88, encMov64 1 2, add 2 9 1, ldr 8 0 8] ++
  context 0 true ++ context 8 false ++ [w 0xc89ffc02, w encRet] -- STLR X2,[X0]

def stackletResume : List Encoding :=
  [cmp 0 2, branch 0 .trap] ++ acquire true ++ [str 2 0 8] ++
  context 2 true ++ context 0 false ++ [encMov64 0 3, w encRet]

def stackletDrop := acquire false ++ [go .release]

def blocks (l : Layout := {}) : Option Blocks := do
  guard (l.fits header 64)
  return [
    (.spawn,stackletSpawn l), (.suspend,stackletSuspend),
    (.resume,stackletResume), (.drop,stackletDrop),
    (.release,[w (encStp64 3 19 30 xsp (-16)), encMov64 19 0]),
    (.next,[ldr 9 19 96, cmp 9 31, branch 0 .released,
      w (encAddSubImm true true 9 9 1), str 9 19 96, add 10 19 header,
      w 0xf8697941, -- LDR X1,[X10,X9,LSL #3]
      ldr 0 19 112, ldr 16 19 104, w 0xd63f0200, go .next]),
    (.released,[ldr 1 19 88, w (encLdp64 1 19 30 xsp 16),
      encMovImm64 0 0, encMovImm64 2 0, w encRet]),
    (.trap,[w encBrk])]

end AAPCS
end Sinter.Runtime.Stacklet
