/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.MegaGhidra.Native
import Sinter.MegaGhidra.SbpfLifter
import Sinter.MegaGhidra.Pretty
import Sinter.MegaGhidra.CounterexampleOracle
import Sinter.Opt.SsaDce

open Sinter Sinter.MegaGhidra Sinter.Ir Sinter.Core Sinter.Backend
open Sinter.MegaGhidra.Oracle

private def le (n : Nat) (x : UInt64) : List UInt8 :=
  (List.range n).map fun i => (x >>> (8*i).toUInt64).toUInt8

private def raw (xs : List UInt8) := ByteArray.mk xs.toArray

private def words (xs : List UInt32) := raw (xs.flatMap fun x => le 4 x.toUInt64)

private def sb (xs : List UInt64) := raw (xs.flatMap (le 8))

-- Guard x, y and dx below 2^32 before either multiplication. The zero
-- return is shared by the invalid-fee, overflow and denominator guards.
private def swap := sb [
  0x1279,0x081379,0x101479,0x181579,0xb7,
  0x0618,0x100000000,
  0x0c623d,0x0b633d,0x0a653d,0x271000090425,
  0x2710000006b7,0x461f,0x652f,0x271000000537,
  0x520f,0x030215,0x352f,0x253f,0x50bf,0x95]

private def quoteSwap (p : PoolState) :=
  let dx := p.amountIn * (10000 - p.feeBps) / 10000
  if p.amountIn ≥ 0x100000000 || p.reserveX ≥ 0x100000000 || p.reserveY ≥ 0x100000000 ||
      p.feeBps > 10000 || p.reserveX + dx == 0 then (0 : UInt64)
  else dx * p.reserveY / (p.reserveX + dx)

-- Rounds up, in contrast with the conjectured floor.
private def rounded := sb [0x181079,0x101279,0x202f,0x270f00000007,0x271000000037,0x95]

private def xfnv := raw ([0x48,0xb8] ++ le 8 0xcbf29ce484222325 ++
  [0x49,0xb8] ++ le 8 0x100000001b3 ++
  [0x48,0x85,0xf6,0x74,20,0x0f,0xb6,0x17,0x48,0x31,0xd0,0x49,0x0f,0xaf,0xc0,
   0x48,0x83,0xc7,1,0x48,0x83,0xee,1,0x75,0xec,0xc3])

open Arm64 in
private def afnv := raw ((encMov64 4 0).view ++ (encMovImm64 0 0xcbf29ce484222325).view ++
  (encMovImm64 3 0x100000001b3).view ++ (words [encCbz64 1 28,0x39400082,
    encEorReg true 0 0 2,encMulReg true 0 0 3,encAddSubImm true false 4 4 1,
    encAddSubImm true true 1 1 1,0xb5ffff61,encRet]).data.toList)

private def xquarter := raw [1,0xc8,0x31,0xc3,0xc1,0xc3,16,1,0xda,0x31,0xd1,0xc1,0xc1,12,
  1,0xc8,0x31,0xc3,0xc1,0xc3,8,1,0xda,0x31,0xd1,0xc1,0xc1,7,0x89,0xc8,0xc3]

private def aquarter := words [0x0b010000,0x4a000063,0x13834063,0x0b030042,0x4a020021,0x13815021,
  0x0b010000,0x4a000063,0x13836063,0x0b030042,0x4a020021,0x13816421,0x2a0103e0,0xd65f03c0]

-- Lower bound. The search interval is [lo, hi).
private def xsearch := raw [
  0x31,0xc0, 0x48,0x39,0xf0,0x73,35,
  0x48,0x89,0xf1,0x48,0x29,0xc1,0x48,0xd1,0xe9,0x48,0x01,0xc1,
  0x4c,0x8b,0x04,0xcf,0x49,0x39,0xd0,0x72,5,
  0x48,0x89,0xce,0xeb,0xe1,0x48,0x89,0xc8,0x48,0x83,0xc0,1,0xeb,0xd8,0xc3]

private def asearch := words [0xd2800003,0xeb01007f,0x54000162,0xcb030024,0xd341fc84,
  0x8b040064,0xf8647805,0xeb0200bf,0x54000063,0xaa0403e1,0x17fffff7,
  0x91000483,0x17fffff5,0xaa0303e0,0xd65f03c0]

-- A two-entry SCC. The path can enter at A or B and leave via either exit.
private def crossed := raw [0x48,0x85,0xff,0x74,6,0x48,0x83,0xee,1,0x74,6,
  0x48,0x83,0xee,1,0x75,0xf4,0x48,0x89,0xf0,0xc3]

private def expect (g : Graph) (regs : Array UInt64) (mem : Array ArenaView)
    (value : UInt64) (fuel := 500) : IO Unit := do
  let s := g.initial regs mem
  let some (.returned a ..) := g.run fuel s | throw (IO.userError "region did not return")
  let some (.returned b ..) := runSteps fuel g.program s | throw (IO.userError "CFG did not return")
  unless a == value && b == value do throw (IO.userError s!"want {value}, region {a}, CFG {b}")

private def build (dir : Option String) (name : String) (isa : ISA) (bytes : ByteArray) :
    IO Graph := do
  let .ok g := (if isa == .sbpf then Sbpf.lift bytes else Native.lift isa bytes)
    | throw (IO.userError s!"failed to lift {name}")
  let some text := prettyDecompileLean g | throw (IO.userError s!"failed to print {name}")
  if let some path := dir then
    IO.FS.writeBinFile (path ++ "/" ++ name) bytes
    IO.FS.writeFile (path ++ "/" ++ name ++ ".expected") text
  else IO.println s!"BEGIN {name}\n{text}END {name}"
  return g

private def vm (p : PoolState) : Trjitt.Sbpf.VmState :=
  let m : Trjitt.Sbpf.GuestMem := {(default : Trjitt.Sbpf.GuestMem) with input := ⟨0x400000000,p.bytes,true⟩}
  {regs := (Array.replicate 11 0).set! 1 0x400000000,pc := 0,cu := 100,mem := m,frames := #[]}

private def compareVM (bytes : ByteArray) (p : PoolState) (want : UInt64) : IO Unit := do
  let .ok prog := Sbpf.decode bytes | throw (IO.userError "failed to verify guest program")
  let .halt .ok a := Trjitt.Sbpf.runFuel prog Trjitt.Sbpf.defaultSyscallHandler 100 (vm p)
    | throw (IO.userError "VM did not return")
  let some (.halt .ok b) := Sbpf.execute prog.cfg prog.numSlots (Sbpf.fragments prog) 100 (vm p)
    | throw (IO.userError "fragment table did not return")
  unless a.getReg 0 == want && b.regs == a.regs && a.pc == b.pc && a.cu == b.cu do
    throw (IO.userError "wrong guest result")

-- A closed three-instruction window. Both operands remain arbitrary.
private def feeWindow : ByteArray :=
  ⟨#[0x2f,0x10,0,0,0,0,0,0, 0x37,0,0,0,0x10,0x27,0,0, 0x95,0,0,0,0,0,0,0]⟩

private def feeReturn (x bps : UInt64) : Option UInt64 := do
  let atPC := fun pc => (Trjitt.Sbpf.decodeAt .v3 feeWindow pc).toOption.bind (Sbpf.liftOne pc)
  let s : Trjitt.Sbpf.VmState :=
    {regs := #[x,bps,0,0,0,0,0,0,0,0,0],pc := 0,cu := 3,frames := #[],mem := default}
  let .halt .ok t ← Sbpf.execute {} 3 #[atPC 0,atPC 1,atPC 2] 3 s | none
  return t.getReg 0

open Trjitt.Sbpf in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem fee_all_inputs (x bps : UInt64) : feeReturn x bps = some (x * bps / 10000) := by
  unfold feeReturn
  have h0 : decodeAt .v3 feeWindow 0 = .ok (.alu64Reg .mul 0 1) := by rfl
  have h1 : decodeAt .v3 feeWindow 1 = .ok (.alu64Imm .div 0 10000) := by rfl
  have h2 : decodeAt .v3 feeWindow 2 = .ok .exit := by rfl
  dsimp only
  rw [h0,h1,h2]
  with_unfolding_all apply congrArg some
  apply UInt64.eq_of_toBitVec_eq
  rfl

theorem tooth_fee_rounding : ((1*30+9999)/10000 : UInt64) ≠ 1*30/10000 := by decide

private def oracleTests (g : Graph) : IO Unit := do
  let v := vectors 8
  let spec := fun (i : Input) =>
    let p := readPool i.bytes 0
    Observation.value (p.amountIn*p.feeBps/10000)
  let .refuted w := differential g 80 v spec | throw (IO.userError "missed fee rounding")
  unless w.binary == .value 1 && w.conjectured == .value 0 && w.divergence == some 5 &&
      w.pcs == [0,1,2,3,4,5] do throw (IO.userError w.describe)
  IO.println w.describe
  let .unknown 0 := differential g 1 v spec | throw (IO.userError "fuel was accepted")
  let .refuted _ := invariant g 80 v (fun _ x _ => x == .value 0)
    | throw (IO.userError "invariant failed to refute")
  let .bounded 16 := differential g 80 v (fun i =>
    let p := readPool i.bytes 0
    .value ((p.amountIn*p.feeBps+9999)/10000)) | throw (IO.userError "bounded run")
  let .bounded 32 := interval g 80 0 32 (fun n => .pool ⟨0,0,30,n⟩) (fun i =>
    .value (((readPool i.bytes 0).amountIn*30+9999)/10000))
    | throw (IO.userError "exhaustive interval")
  let add := scalar 0 (.bin .add64 1 2)
  let flip := scalar 0 (.bin .add64 2 1)
  unless agrees 48 add flip && !agrees 48 add (scalar 0 (.bin .sub64 2 1)) do
    throw (IO.userError "bad algebraic verdict")

-- Compare entire lowered functions, including source PCs and branch targets.
-- Exercise every opcode with both valid and invalid raw register fields.
private def compareDecoders (bytes : ByteArray) : IO Unit := do
  match Sbpf.lift bytes, Sbpf.liftBytes bytes with
  | .error _, .error _ => return
  | .ok a, .ok b =>
    if a.origins == b.origins && Opt.Dce.exactFuncEq a.func b.func then return
  | _, _ => pure ()
  throw (IO.userError s!"sBPF decoder disagreement on {bytes.data}")

private def decoderTests : IO Unit := do
  for opcode in [:256] do
    for regs in ([0x21, 0xa9, 0x1a, 0xb1, 0x1b] : List UInt64) do
      let lo := opcode.toUInt64 ||| (regs <<< 8)
      compareDecoders (sb [lo ||| 0x700000000, 0x95])
      compareDecoders (sb [lo ||| 0xffffffff00000000, 0x1234567800000000, 0x95])
  for op in ([0x37,0x97,0x67,0x77,0xc7] : List UInt64) do
    for imm in ([0,1,63,64,0xffffffff] : List UInt64) do
      compareDecoders (sb [op ||| (imm <<< 32), 0x95])
  for words in [[],[0x18],[0x18,0x95],[0xfffe0005,0x95],[0x10005,0x18,0,0x95],
                [0x10015,0x95,0x95],[0xffff001d,0x95],[0x7b,0x79,0x95]] do
    compareDecoders (sb words)

private def memoryTests : IO Unit := do
  let p : PoolState := ⟨1,2,30,4⟩
  -- Store a sign-extended immediate and read back with zero extension.
  for (st,ld,expected) in [(0x72,0x1071,0xff),(0x6a,0x1069,0xffff),
      (0x62,0x1061,0xffffffff),(0x7a,0x1079,0xffffffffffffffff)] do
    let b := sb [0xffffffff00000000 + st + 0x100,ld,0x95]
    compareVM b p expected
    let .ok g := Sbpf.lift b | throw (IO.userError "memory decode")
    expect g #[] #[p.view] expected
  let .ok bad := Sbpf.decode (sb [0x201079,0x95]) | throw (IO.userError "load decode")
  let some (.halt .accessViolation fault) :=
    Sbpf.execute bad.cfg bad.numSlots (Sbpf.fragments bad) 2 (vm p)
    | throw (IO.userError "load must fault")
  unless fault.faultVaddr == 0x400000020 && fault.faultLen == 8 && fault.cu == 99 do
    throw (IO.userError "wrong access fault")
  let .ok zero := Sbpf.decode (sb [0x203f,0x95]) | throw (IO.userError "division decode")
  let some (.halt .divByZeroOrOverflow _) :=
    Sbpf.execute zero.cfg zero.numSlots (Sbpf.fragments zero) 2 (vm p)
    | throw (IO.userError "division must trap")

def main (args : List String) : IO Unit := do
  let dir := args.head?
  decoderTests
  memoryTests
  let amm ← build dir "swap" .sbpf swap
  for p in [PoolState.mk 1000 2000 30 100,⟨1,2,10001,3⟩,⟨0,12,0,0⟩,⟨1,1,1,0xffffffff⟩,
      ⟨1,1,0,0x100000000⟩,⟨0xffffffffffffffff,8,9,2⟩] do
    expect amm #[] #[p.view] (quoteSwap p)
    compareVM swap p (quoteSwap p)
  oracleTests (← build dir "round" .sbpf rounded)
  let letters : ArenaView := ⟨0,7,5,"hello".toUTF8 ++ ⟨Array.replicate 24 0⟩⟩
  let sorted : ArenaView := ⟨0,31,32,(sb [2,5,5,9]) ++ ⟨Array.replicate 16 0⟩⟩
  for (arch,f,q,b) in [(ISA.x64,xfnv,xquarter,xsearch),(.arm64,afnv,aquarter,asearch)] do
    let stem := if arch == .x64 then "x" else "a"
    let fnv ← build dir (stem ++ "fnv") arch f
    for (n,h) in [(0,0xcbf29ce484222325),(5,0xa430d84680aabd0b)] do
      expect fnv (if arch == .x64 then #[0,0,0,0,0,0,n,0] else #[0,n]) #[letters] h
    let quarter ← build dir (stem ++ "quarter") arch q
    expect quarter #[0x11111111,0x01020304,0x9b8d6f43,0x01234567] #[] 0xcb1cf8ce
    let search ← build dir (stem ++ "search") arch b
    for (key,index) in [(0,0),(2,0),(5,1),(6,3),(10,4)] do
      let rs := if arch == .x64 then #[0,0,key,0,0,0,4,0] else #[0,4,key]
      expect search rs #[sorted] index
  let irr ← build dir "crossed" .x64 crossed
  for entry in [0,1] do expect irr #[0,0,0,0,0,0,7,entry] #[] 0
  IO.println "PASS lifted regions, flat CFGs, guest transitions and bounded oracle"
