/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.ExoNative
import Sinter.Foundry.NativeReport
import Sinter.Cert.CheckNative

set_option autoImplicit false
open Sinter.Core Sinter.Core.Counted Sinter.Foundry Sinter.Foundry.ExoSchedule
open Sinter.Ir Sinter.Ir.Slab Sinter.Perceus Sinter.Cert Sinter.Backend Sinter.Object.Elf64Host

/-- Pure source kernel. The last partial word, if any, is untouched. -/
def xorWords (src : ByteArray) (n : Nat) (key : UInt64) : ByteArray :=
  let step := fun (s : Nat × ByteArray) =>
    let word := baReadU64LE src s.1
    (s.1 + 8, baWriteU64LE s.2 s.1 (word ^^^ key))
  (times step (min n (src.size / 8)) (0,src)).2

theorem xor_source (v : ArenaView) (rs : Array UInt64) :
    (mapView { view := 0, count := 0, op := .xor, operands := #[1] } rs v).bytes =
      xorWords v.bytes (rdReg rs 0).toNat (rdReg rs 1) := by
  rw [map_ok _ (by simp [legal])]
  have lane (x : UInt64) : Counted.scalar .xor #[rdReg rs 1] x = x ^^^ rdReg rs 1 := by
    unfold Counted.scalar
    rw [← Array.foldl_toList]
    rfl
  have same : one .xor v.bytes #[rdReg rs 1] = fun s =>
      (s.1+8,baWriteU64LE s.2 s.1 (baReadU64LE v.bytes s.1 ^^^ rdReg rs 1)) := by
    funext s
    simp only [one,lane]
  simp [same,xorWords]

theorem xor_simd (m : SinterModule) (ρ : Cache) :
    evalRegion m ρ (.counted { view := 0, count := 0, op := .xor, operands := #[1], width := 2, packed := true }) =
      evalRegion m ρ (scalarKernel .xor) :=
  schedule_sound simd (by rfl) m ρ

private def cold (escape : Bool) : AnfFunDecl :=
  let done := AnfExp.ret (.var 0)
  let arm := if escape then AnfExp.letVal 2 (.ctorBox 7 [.var 0,.var 0]) (.ret (.var 2)) else done
  {name := "cold", params := [(0,.borrowed),(1,.borrowed)], body := .ifScalar (.var 1) arm done}

theorem tooth_cold_escape :
    (GlassBox.verifyZeroAlloc (cold false)).toOption.isSome = true ∧
    (GlassBox.verifyZeroAlloc (cold true)).toOption.isSome = false ∧
    (analyzeFip (cold true)).blame = some (.creditDeficit 1 (some 1)) := by decide +kernel

private def check (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def checkBalances : IO Unit := do
  let arm := AnfExp.letVal 4 (.ctorBox 0 [.var 1,.var 2])
    (.letVal 5 (.ctorBox 1 [.var 4,.var 2]) (.ret (.var 5)))
  let sample := AnfExp.reset 3 0 2 [1,2] (.ifScalar (.var 1) arm (.ret (.var 2)))
  let [yes,no] := GlassBox.balances [0] {} sample | throw (IO.userError "credit paths")
  check (yes.deficit[1]! == 1 && yes.firstMiss.bind (·.dst) == some 5 &&
    no.surplus[1]! == 1 && no.deficit[1]! == 0) "wrong first unfunded site or arm balance"
  let [yes',no'] := GlassBox.balances [] {} sample | throw (IO.userError "borrow paths")
  check (yes'.deficit[1]! == 2 && no'.surplus[1]! == 0) "borrow supplied a credit"
  let many := (List.range 260).foldl (fun b i =>
    AnfExp.letVal (i+1) (.ctorBox 0 [.scalar 1]) b) (.ret (.scalar 0))
  let [all] := GlassBox.balances [] {} many | throw (IO.userError "linear paths")
  check (all.deficit[0]! == 260) "credit count wrapped"

def main (args : List String) : IO Unit := do
  checkBalances
  let tiny : ArenaView := ⟨0,7,8,ByteArray.mk (Array.replicate 24 0)⟩
  let some pairView := packedAt .xor 0 1 0 tiny | throw (IO.userError "packed opcode")
  let some two := (scalarAt .xor 0 1 0 tiny).bind (scalarAt .xor 0 1 8)
    | throw (IO.userError "scalar opcode")
  check (two.bytes != pairView.bytes) "masked wrap failed to separate the two semantics"
  let dir := args.headD "."
  let a := scalarKernel .xor
  let b := scalarKernel .and 1
  check ((splitTileLoop 3 a).isNone && (packSimdV128 a).isNone &&
    (reorderIndependentLoops (.seq a a)).isNone && (reorderIndependentLoops (.seq a b)).isSome &&
    (hoistScratchSlice a).isSome) "unsound schedule accepted or independent schedule refused"
  let mut fs := #[]
  for op in [Op.xor,.and,.or] do
    for k in [1,2,4,8] do
      let kernel := scalarKernel op
      let p := (splitTileLoop k).thenDo packSimdV128
      let some region := (if k == 1 then some kernel else p kernel)
        | throw (IO.userError s!"scheduling tile {k}")
      let some fn := lower s!"words{fs.size}" region | throw (IO.userError "lower")
      let m : SinterModule := { funcs := #[fn], entryFunc := 0 }
      check (checkModuleWf m) s!"ill-formed SSA {fn.name}"
      let key := (0xfedcba9876543210 : UInt64)
      for n in [:20] do
        let bytes := ByteArray.mk ((Array.range 272).map fun i => (i*37).toUInt8)
        let view : ArenaView := ⟨0,255,256,bytes⟩
        let some (.returned ret vs _) := evalModule 1024 m [n.toUInt64,key] #[view]
          | throw (IO.userError s!"execution failed, {fn.name} n={n}")
        let want := if op == .xor then xorWords bytes n key else
          (mapView {view := 0, count := 0, op, operands := #[1]} #[n.toUInt64,key] view).bytes
        check (ret == n.toUInt64 && vs[0]!.bytes == want) s!"bad tail {fn.name} n={n}"
      fs := fs.push fn
  let some unrolled := (splitTileLoop 2 a).bind (lower "unrolled") | throw (IO.userError "unroll")
  fs := fs.push unrolled
  let m : SinterModule := {funcs := fs,entryFunc := 0}
  let some (x,xw) := X64.emitModuleX64 m | throw (IO.userError "x86 emission")
  let some (arm,aw) := Arm64.emitModuleArm64 m | throw (IO.userError "ARM emission")
  check (checkNativeModuleX64 m x xw && checkNativeModuleArm64 m arm aw) "certificate replay"
  let syms := Sinter.Object.DebugSym.procedures m (xw.funcs.map (·.entryOff)) x.size
  let exports : List ElfExport := syms.toList.map fun (name,off,size) =>
    { name, codeOff := off.toNat, size := size.toNat }
  let some elf := Sinter.Object.DebugSym.hostElf exports x syms | throw (IO.userError "ELF symbols")
  check (checkStandaloneHostElf64 elf) "ELF certificate"
  IO.FS.writeBinFile (dir ++ "/words.so") elf
  IO.FS.writeFile (dir ++ "/native.json") (GlassBox.report m 0 [] [] x.size xw arm.size aw)
  IO.println s!"checked {fs.size} word kernels, x86-64 {x.size} B, ARM64 {arm.size} B"
