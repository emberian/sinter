/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.NativePorts

/-! Darwin process ABI. The entry shim bridges LC_MAIN to the same
owned result and packed string layout as the Linux process runtime.
All internal and external branches use CodeBuf relocations. -/
set_option autoImplicit false
namespace Sinter.Object.NativePorts.Darwin
open Sinter.Backend Arm64 Elf64Exe

private inductive L where
  | port | ok | fail | done | fatal | allocBytes | copy | copyDone
  | getEnv | envNext | envCmp | envFound | envLen | envCopy
  | argv | argLoop | argLen | argCopy | argDone | append | length | char | advance
  | decimal | digit | parse | parseLoop | stream | file | path | openFile
  | opened | read | probe | eof | closed | readError | drop | write
  | send | sent | writeError | closeError | pid | unlink | chmod | nanos
  | utf | again | three | four | continuation | range | valid
  | launch | invoke | release | entry | process | decr | drain | add | mul
  | nextArg | nextDigit | saveArg | print | printDigit | printSend | printLoop
  | bytes | nextByte | storeByte | flush | invalid
  | big | limbs | quotient | divide | moreDigits | allDigits | limit
  deriving DecidableEq

private abbrev Block := L × List Encoding
private def asm (blocks : List Block) (pre : ByteArray := ByteArray.empty)
    (targets : List (L × Nat) := []) : Option ByteArray := do
  let mut b : CodeBuf := {bytes := pre}
  let mut pos := Array.replicate L.limit.ctorIdx (none : Option Nat)
  for (name,off) in targets do
    guard (off < pre.size && off % 4 == 0)
    pos := pos.setIfInBounds name.ctorIdx (some off)
  for (name,body) in blocks do
    guard (pos[name.ctorIdx]? == some none)
    pos := pos.setIfInBounds name.ctorIdx (some b.size)
    for e in body do b := e.write b
  for f in b.fixups do
    let .func i := f.target | failure
    guard (← pos[i]?).isSome
  return (← b.resolve (pos.map (·.getD 0)) #[]).bytes

private def ins := Encoding.word
private def mov := encMov64
private def val := encMovImm64
private def addI (d a : AReg) (k : UInt32) := ins (encAddSubImm true false d a k)
private def subI (d a : AReg) (k : UInt32) := ins (encAddSubImm true true d a k)
private def addR (d a b : AReg) := ins (encAddReg true d a b)
private def subR (d a b : AReg) := ins (encSubReg true d a b)
private def cmp (a b : AReg) := ins (encCmpReg true a b)
private def test (a : AReg) (n : UInt64) := val 15 n ++ cmp a 15
private def lsr (d a : AReg) (n : UInt64) :=
  val 15 n ++ ins (encShiftVar true 0x2400 d a 15)
private def load (d a : AReg) (k : Nat) := ins (encLdr64UOff d a k)
private def store (d a : AReg) (k : Nat) := ins (encStr64UOff d a k)
private def byte (d a : AReg) (i : AReg := 31) := ins (encLdrReg .w8 true d a i)
private def put (d a : AReg) (i : AReg := 31) := ins (encStrReg .w8 d a i)
private def jump (l : L) := Encoding.fix (.func l.ctorIdx) (.imm26 (encB 0))
private def call (l : L) := Encoding.fix (.func l.ctorIdx) (.imm26 (encBl 0))
private def cond (c : UInt32) (l : L) := Encoding.fix (.func l.ctorIdx) (.imm19 (0x54000000 + c))
private def eq := cond 0
private def ne := cond 1
private def cs := cond 2
private def lo := cond 3
private def hi := cond 8
private def ls := cond 9
private def ret := ins encRet
private def callback (off : Nat) := mov 0 19 ++ load 16 19 off ++ ins (0xd63f0000 + 16*32)
private def tag (r : AReg) := addR r r r ++ addI r r 1
private def div10 (n q d : AReg) :=
  val 14 10 ++ ins (encDivReg true false q n 14) ++ ins (encMsubReg true d q 14 n) ++ addI d d 48

-- x19 views, x20 arena base, x21/x22 borrowed arguments, x28 selector.
-- Preserve the entire nonvolatile integer bank and the link register.
private def saved := [19,21,23,25,27,29].map Nat.toUInt8
private def prologue :=
  saved.map (fun r => ins (encStp64 3 r (r+1) xsp (-16))) ++
    [subI xsp xsp 1056, mov 19 0, load 20 0 0, mov 21 2, mov 22 3, mov 28 1]
private def operations : List (Nat × L) :=
  [(0,.stream),(1,.file),(2,.file),(3,.nanos),(4,.append),(5,.decimal),
   (6,.parse),(7,.length),(8,.argv),(11,.stream),(14,.file),(15,.file),
   (18,.file),(25,.pid),(27,.file),(28,.getEnv)]

private def common : List Block := [
  (.port, prologue ++ operations.flatMap (fun (i,l) => [test 28 i.toUInt64,eq l]) ++ [jump .fail]),
  (.ok, [val 0 1,jump .done]), (.fail, [val 0 0]),
  (.done, [addI xsp xsp 1056] ++
    saved.reverse.map (fun r => ins (encLdp64 1 r (r+1) xsp 16)) ++ [ret]),
  (.fatal, [val 0 1,unixCall 1,ins encBrk]),
  -- x1 capacity, x0 returned arena offset, x9 header address.
  (.allocBytes, [store 30 xsp 1024,store 1 xsp 1032,addI 1 1 7,lsr 1 1 3,callback 64,
    addR 9 20 0,load 1 xsp 1032,store 1 9 16,addI 10 9 4,val 11 Perceus.byteArrayTag.toUInt64,
    ins (encStrReg .w16 11 10 31),load 30 xsp 1024,ret]),
  -- Advance x10 by x12 bytes copied from x11.
  (.copy, [test 12 0,eq .copyDone,byte 13 11,put 13 10,addI 11 11 1,addI 10 10 1,
    subI 12 12 1,jump .copy]), (.copyDone,[ret]),
  (.pid, [unixCall 20,tag 0,jump .done]),
  -- mach_timebase_info_trap and MACH_ARM_TRAP_ABSTIME. Split the
  -- quotient before scaling to avoid overflowing ticks * numerator.
  (.nanos, [mov 0 xsp,val 16 (-89),svc 128,test 0 0,ne .fatal,val 16 (-3),svc 128,
    ins (encLdrReg .w32 true 9 xsp 31),val 10 4,ins (encLdrReg .w32 true 10 xsp 10),
    test 10 0,eq .fatal,ins (encDivReg true false 11 0 10),ins (encMsubReg true 12 11 10 0),
    ins (encMulReg true 11 11 9),ins (encMulReg true 12 12 9),ins (encDivReg true false 12 12 10),
    addR 0 11 12,tag 0,jump .done])]

private def strings : List Block := [
  -- LC_MAIN's envp is saved alongside the three allocator callbacks.
  (.getEnv, [load 23 19 88,addR 21 20 21,load 24 21 8,addI 21 21 24,test 24 0,eq .ok]),
  (.envNext, [load 25 23 0,addI 23 23 8,test 25 0,eq .ok,val 26 0]),
  (.envCmp, [byte 9 25 26,test 9 0,eq .envNext,test 9 61,eq .envFound,
    cmp 26 24,cs .envNext,byte 10 21 26,cmp 9 10,ne .envNext,addI 26 26 1,jump .envCmp]),
  (.envFound, [cmp 26 24,ne .envNext,addR 25 25 26,addI 25 25 1,val 26 0]),
  (.envLen, [byte 9 25 26,test 9 0,eq .envCopy,addI 26 26 1,jump .envLen]),
  (.envCopy, [mov 1 26,call .allocBytes,mov 27 0,store 26 9 8,addI 10 9 24,mov 11 25,
    mov 12 26,call .copy,val 1 1,val 2 1,callback 72,addR 9 20 0,store 27 9 8,jump .done]),
  (.argv, [val 23 1]),
  (.argLoop, [test 21 1,ls .argDone,subI 21 21 1,val 9 8,ins (encMulReg true 9 21 9),
    ins (encLdrReg .w64 true 24 22 9),val 25 0]),
  (.argLen, [byte 9 24 25,test 9 0,eq .argCopy,addI 25 25 1,jump .argLen]),
  (.argCopy, [mov 1 25,call .allocBytes,mov 26 0,store 25 9 8,addI 10 9 24,mov 11 24,
    mov 12 25,call .copy,val 1 1,val 2 2,callback 72,addR 9 20 0,store 26 9 8,store 23 9 16,
    mov 23 0,jump .argLoop]),
  (.argDone, [mov 0 23,jump .done]),
  (.append, [addR 21 20 21,addR 22 20 22,load 23 21 8,load 24 22 8,addR 1 23 24,
    call .allocBytes,store 1 9 8,addI 10 9 24,addI 11 21 24,mov 12 23,call .copy,
    addI 11 22 24,mov 12 24,call .copy,jump .done]),
  (.length, [addR 9 20 21,load 10 9 8,addI 9 9 24,val 0 1,val 12 192]),
  (.char, [test 10 0,eq .done,byte 11 9,ins (encAndReg true 11 11 12),test 11 128,
    eq .advance,addI 0 0 2]),
  (.advance, [addI 9 9 1,subI 10 10 1,jump .char]),
  (.decimal, [lsr 21 21 1,addI 23 xsp 32,val 24 0]),
  (.digit, [div10 21 10 11,mov 21 10,subI 23 23 1,put 11 23,addI 24 24 1,
    test 21 0,ne .digit,mov 1 24,call .allocBytes,store 24 9 8,addI 10 9 24,
    mov 11 23,mov 12 24,call .copy,jump .done]),
  (.parse, [addR 9 20 21,load 10 9 8,addI 9 9 24,test 10 0,eq .fatal,val 0 0,val 12 10]),
  (.parseLoop, [byte 11 9,subI 11 11 48,test 11 9,hi .fatal,
    test 0 922337203685477580,hi .fatal,ins (encMulReg true 0 0 12),addR 0 0 11,
    test 0 9223372036854775807,hi .fatal,addI 9 9 1,subI 10 10 1,test 10 0,ne .parseLoop,
    tag 0,jump .done])]

-- x23 is the descriptor, x24 the current address, x25 the remaining
-- length. Preserve them across traps since Darwin can also return in x1.
private def files : List Block := [
  (.stream, [lsr 23 21 1,jump .write]),
  (.file, [addR 9 20 21,load 10 9 8,test 10 1024,cs .fail,addI 9 9 24,mov 11 xsp,val 12 0]),
  (.path, [cmp 12 10,eq .openFile,byte 13 9 12,test 13 0,eq .fail,put 13 11 12,
    addI 12 12 1,jump .path]),
  (.openFile, [put 31 11 12,mov 0 xsp,test 28 18,eq .unlink,test 28 27,eq .chmod,
    val 1 0,test 28 1,eq .opened,test 28 14,eq .opened,val 1 0x601]),
  (.opened, [val 2 438,unixCall 5,cs .fail,mov 23 0,test 28 2,eq .write,test 28 15,eq .write,
    val 1 4096,call .allocBytes,mov 21 0]),
  (.read, [addR 24 20 21,load 25 24 8,load 26 24 16,cmp 25 26,eq .probe,
    addI 1 24 24,addR 1 1 25,subR 2 26 25,mov 0 23,unixCall 3,cs .readError,
    test 0 0,eq .eof,addR 25 25 0,store 25 24 8,jump .read]),
  (.readError, [test 0 4,eq .read,jump .closeError]),
  (.probe, [mov 1 xsp,val 2 1,mov 0 23,unixCall 3,cs .readError,test 0 0,eq .eof,
    test 26 134217728,cs .closeError,addR 1 26 26,call .allocBytes,mov 27 0,
    addI 10 9 24,addI 11 24 24,mov 12 25,call .copy,byte 13 xsp,put 13 10,
    addI 25 25 1,store 25 9 8,mov 1 21,callback 80,mov 21 27,jump .read]),
  (.closeError, [mov 0 23,unixCall 6]),
  (.drop, [mov 1 21,callback 80,jump .fail]),
  (.eof, [mov 0 23,unixCall 6,cs .drop,test 28 14,eq .valid,addI 9 24 24,
    addR 10 9 25,val 11 0]),
  -- Reject overlong sequences, surrogate code points and values above U+10FFFF.
  (.utf, [cmp 9 10,eq .again,byte 12 9,addI 9 9 1,test 11 0,ne .continuation,
    test 12 128,lo .utf,test 12 194,lo .drop,val 13 128,val 14 191,val 11 1,
    test 12 224,lo .utf,val 11 2,ne .three,val 13 160]),
  (.three, [test 12 237,ne .four,val 14 159]),
  (.four, [test 12 240,lo .utf,val 11 3,ne .range,val 13 144]),
  (.range, [test 12 244,hi .drop,ne .utf,val 14 143,jump .utf]),
  (.continuation, [cmp 12 13,lo .drop,cmp 12 14,hi .drop,subI 11 11 1,
    val 13 128,val 14 191,jump .utf]),
  (.again, [test 11 0,ne .drop]), (.valid, [mov 0 21,jump .done]),
  (.write, [addR 24 20 22,load 25 24 8,addI 24 24 24]),
  (.send, [test 25 0,eq .sent,mov 0 23,mov 1 24,mov 2 25,unixCall 4,cs .writeError,
    test 0 0,eq .closed,addR 24 24 0,subR 25 25 0,jump .send]),
  (.writeError, [test 0 4,eq .send]),
  (.closed, [test 28 0,eq .fail,test 28 11,eq .fail,mov 0 23,unixCall 6,jump .fail]),
  (.sent, [test 28 0,eq .ok,test 28 11,eq .ok,mov 0 23,unixCall 6,cs .fail,jump .ok]),
  (.unlink, [unixCall 10,cs .fail,jump .ok]),
  (.chmod, [lsr 1 22 1,unixCall 15,cs .fail,jump .ok])]

def processPort : Option (List UInt8) := do
  return (← asm (common ++ strings ++ files)).data.toList

-- ADR x8, . and a full displacement keep the callback table position
-- independent even for text sections larger than ADR's signed 21 bits.
private def callbacks (b : CodeBuf) (offsets : List Nat) : Option CodeBuf := do
  let mut b := b
  for (off,i) in offsets.zipIdx do
    guard (off < b.size)
    let e := ins 0x10000008 ++ val 9 (b.size-off).toUInt64 ++ subR 8 8 9 ++ store 8 19 (64+8*i)
    b := e.write b
  return b

private def launchIO (cfg : Launch) (p : ProcessLayout) (unit : Bool) (code : ByteArray) :
    Option ByteArray := do
  guard (cfg.arity ≤ 1)
  -- Copy both arena descriptors, leaving space for the allocator callbacks.
  let setup := subI xsp xsp 96 ++ mov 19 xsp ++ mov 21 1 ++ mov 22 2 ++ store 3 19 88
  let mut b := setup.write {bytes := code}
  for i in [:8] do b := (load 8 0 (8*i) ++ store 8 19 (8*i)).write b
  b ← callbacks b [p.arrayAlloc,p.alloc,cfg.drop]
  let args := if cfg.arity == 0 then [] else
    [mov 0 19,val 1 8,mov 2 21,mov 3 22,call .process,mov 1 0]
  asm [
    (.launch,args ++ [mov 0 19,call .entry,mov 1 0,load 9 19 0,addR 9 9 0,addI 10 9 4,
      ins (encLdrReg .w16 true 10 10 31),val 21 1,test 10 0,ne .release] ++
      (if unit then [val 21 0] else [load 21 9 8,lsr 21 21 1])),
    (.release,[mov 0 19,call .decr,mov 0 19,val 1 (-1),call .drain,load 9 19 0,
      load 9 9 16,test 9 0,ne .fatal,mov 0 21,unixCall 1,ins encBrk]),
    (.fatal,[val 0 1,unixCall 1,ins encBrk])] b.bytes
    [(.process,p.port),(.entry,cfg.entry),(.decr,cfg.drop),(.drain,cfg.drain)]

-- Parse tagged decimal operands with the runtime's promoting arithmetic.
-- x27 owns the result until the last output byte has been written.
private def launchNat (cfg : Launch) (code : ByteArray) : Option ByteArray := do
  guard (cfg.arity ≤ 5)
  let args := (List.range cfg.arity).map fun i => load (i+1).toUInt8 xsp (8*i)
  let print := match cfg.output with
    | .scalar => [mov 0 27,call .print]
    | .pair => [addR 21 20 27,load 0 21 8,call .print,val 10 32,mov 1 xsp,put 10 1,
        val 2 1,call .printSend,load 0 21 16,call .print]
    | _ => [jump .bytes]
  asm [
    (.launch, [mov 19 0,load 20 0 0,test 1 (cfg.arity+1).toUInt64,ne .invalid,
      subI xsp xsp 128,mov 22 2,val 24 0]),
    (.nextArg, [test 24 (8*cfg.arity).toUInt64,eq .invoke,addI 22 22 8,load 25 22 0,
      byte 9 25,test 9 0,eq .invalid,val 26 1]),
    (.nextDigit, [byte 9 25,test 9 0,eq .saveArg,subI 9 9 48,test 9 9,hi .invalid,
      mov 0 19,mov 1 26,val 2 21,call .mul,mov 1 0,mov 0 19,byte 2 25,subI 2 2 48,
      tag 2,call .add,mov 26 0,addI 25 25 1,jump .nextDigit]),
    (.saveArg, [ins (encStrReg .w64 26 xsp 24),addI 24 24 8,jump .nextArg]),
    (.invoke, [mov 0 19] ++ args ++ [call .entry,mov 27 0] ++ print ++
      [mov 1 xsp,val 10 10,put 10 1,val 2 1,call .printSend,jump .release]),
    (.print, [val 11 1,ins (encAndReg true 9 0 11),test 9 0,eq .big,
      lsr 0 0 1,addI 1 xsp 128,val 2 0]),
    (.printDigit, [div10 0 10 11,mov 0 10,subI 1 1 1,put 11 1,addI 2 2 1,
      test 0 0,ne .printDigit,jump .printSend]),
    -- Work on a private copy. Divide one 64-bit limb by ten in two
    -- 32-bit steps so the intermediate remainder always fits a register.
    (.big, [addR 22 20 0,load 23 22 8,load 9 22 16,cmp 23 9,hi .fatal,test 23 0,eq .fatal,
      test 23 134217728,cs .fatal,val 0 0,val 9 28,ins (encMulReg true 24 23 9),mov 1 24,
      val 2 3,val 3 0x1002,val 4 (-1),val 5 0,unixCall 197,cs .fatal,
      mov 25 0,addR 26 0 24,mov 28 26,addI 22 22 24,val 9 8,ins (encMulReg true 23 23 9),
      val 9 0]),
    (.limbs, [ins (encLdrReg .w64 true 10 22 9),ins (encStrReg .w64 10 25 9),
      addI 9 9 8,cmp 9 23,lo .limbs,val 14 10,val 13 0x100000000]),
    (.quotient, [mov 9 23,val 10 0]),
    (.divide, [subI 9 9 4,ins (encLdrReg .w32 true 11 25 9),ins (encMulReg true 10 10 13),
      addR 11 11 10,ins (encDivReg true false 12 11 14),ins (encMsubReg true 10 12 14 11),
      ins (encStrReg .w32 12 25 9),test 9 0,ne .divide,addI 10 10 48,subI 26 26 1,put 10 26]),
    (.moreDigits, [subI 9 23 8,ins (encLdrReg .w64 true 10 25 9),test 10 0,ne .quotient,
      mov 23 9,test 23 0,ne .moreDigits]),
    (.allDigits, [mov 1 26,subR 2 28 26]),
    (.printSend, [mov 23 1,mov 24 2]),
    (.printLoop, [mov 1 23,mov 2 24,val 0 1,unixCall 4,cs .writeError,test 0 0,eq .fatal,
      addR 23 23 0,subR 24 24 0,test 24 0,ne .printLoop,ret]),
    (.writeError, [test 0 4,eq .printLoop,jump .fatal]),
    (.bytes, [addR 21 20 27,load 22 21 8,val 10 4,ins (encLdrReg .w32 true 26 21 10),
      addI 21 21 24,val 25 0]),
    (.nextByte, [test 22 0,eq .flush,load 9 21 0,test 26 0x0100fff8,eq .storeByte,lsr 9 9 1]),
    (.storeByte, [put 9 xsp 25,addI 25 25 1,addI 21 21 8,subI 22 22 1,test 25 128,lo .nextByte]),
    (.flush, [test 25 0,eq .release,mov 1 xsp,mov 2 25,call .printSend,val 25 0,jump .nextByte]),
    (.release, [mov 0 19,mov 1 27,call .decr,mov 0 19,val 1 (-1),call .drain,
      load 9 20 16,test 9 0,ne .fatal,val 0 0,unixCall 1,ins encBrk]),
    (.invalid,[val 0 2,unixCall 1,ins encBrk]), (.fatal,[val 0 1,unixCall 1,ins encBrk])] code
    [(.entry,cfg.entry),(.decr,cfg.drop),(.drain,cfg.drain),(.add,cfg.add),(.mul,cfg.mul)]

def executable (cfg : Launch) (code : ByteArray) (names : DebugSym.Symbols) :
    Option ByteArray := do
  guard (cfg.targets.all fun i => i < code.size && i % 4 == 0)
  let image ← match cfg.output, cfg.process with
    | .io unit, some p => launchIO cfg p unit code
    | .io _, none | _, some _ => failure
    | _, none => launchNat cfg code
  let xs := names.push ("_sinter_main",code.size.toUInt64,(image.size-code.size).toUInt64)
  writeStandaloneMachO64Exe image xs code.size

theorem executable_image {cfg : Launch} {code img : ByteArray} {names : DebugSym.Symbols}
    (ok : executable cfg code names = some img) :
    ∃ linked xs, writeStandaloneMachO64Exe linked xs code.size = some img := by
  simp only [executable, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,out⟩ := ok
  split at out <;> obtain ⟨linked,_,done⟩ := Option.bind_eq_some_iff.mp out <;>
    exact ⟨linked,_,done⟩

end Sinter.Object.NativePorts.Darwin
