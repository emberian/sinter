/- SPDX-License-Identifier: AGPL-3.0-only -/
import ZellicX86.Spec.Elf
import Sinter.Elab.Schedule
import Lean.LoadDynlib

/-! Execute the same scheduled code from an editor command and from a stock
Lean process. The plugin has a single tagged Nat → Nat entry and no C runtime.
As in OleanPlugin, the caller must stay within the tagged scalar range. -/
set_option autoImplicit false
namespace Sinter.Elab
open Lean Lean.Elab Command
open Sinter.Frontend Sinter.Frontend.OleanPlugin Sinter.Perceus Sinter.Ir
open Sinter.Object.Elf64Host

private def unaryNat (i : Input) : Bool :=
  let n := KExpr.const (.mkSimple "Nat") []
  match i.env.findDecl? (kernelName i.name) with
  | some (.defn _ [] (.forallE _ a b) _ none) => a == n && b == n
  | _ => false

private def plugin (i : Input) (p : Image i.raw) (symbol : String) :
    Except String LeanDynlibPlugin := do
  let some top := p.anf.funcs.head? | throw "empty program"
  unless unaryNat i && taggedABI i.env (kernelName i.name) 1 &&
      p.anf.entryFunc == 0 && p.ir.entryFunc == 0 && top.params.length == 1 &&
      p.anf.funcs.all (fun d => d.params.length <= 5 && d.layout.isEmpty && scalarBody d.body) &&
      p.ir.funcs.size == p.anf.funcs.length && symbol.utf8ByteSize <= 400 do
    throw "requires an arena-free tagged Nat → Nat program with entry at offset zero"
  return ⟨symbol,1,p.ir,p.x,p.xw,p.a,p.aw,p.xok,p.aok⟩

private def checkedElf (p : LeanDynlibPlugin) : CommandElabM ByteArray := do
  let elf := p.so
  unless checkStandaloneHostElf64 elf &&
      ZellicX86.dynSymbol (rdByte elf) (p.symbol.toUTF8.data.toList.map UInt8.toBitVec) == some 4096 do
    throwError "standalone ELF or exported entry check failed"
  return elf

private def build (i : Input) (p : Image i.raw) (sym : String) : CommandElabM ByteArray := do
  match plugin i p sym with
  | .ok lib => checkedElf lib
  | .error e => throwError "{e}"

/-- The explicit export is independent of the editor process's symbol table. -/
elab "#sinter_emit_plugin " id:ident path:str : command => do
  let i ← reflectInput id
  let p := (← selected i).image
  let sym := mangleLeanSymbol (kernelName i.name)
  let elf ← build i p sym
  if let some dir := (System.FilePath.mk path.getString).parent then IO.FS.createDirAll dir
  IO.FS.writeBinFile path.getString elf
  logInfo m!"{sym} · {p.x.size} B x64 [CERTIFIED] · {elf.size} B ELF"

private def reference (i : Input) (p : Image i.raw) (n : Nat) : Except String Nat := do
  if n >= 2^63 then throw "input exceeds the tagged Nat range"
  let some (.scalar v) := evalPureModule 4096 i.raw [.scalar n.toUInt64]
    | throw "raw ANF did not return a scalar within fuel"
  if v.toNat >= 2^63 then throw "result exceeds the tagged Nat range"
  let some (.returned w _ _) := evalModule 65536 p.ir [tagScalar n.toUInt64] #[]
    | throw "scheduled SSA did not return within fuel"
  unless w == tagScalar v do throw "raw ANF and scheduled SSA disagree"
  return v.toNat

/-- Keep the call inside the IO loop. Report elapsed time including dispatch,
comparison and the loop. A missing extern always disagrees with a small Nat. -/
def benchmark (name : String) (source native : Nat → Nat) (n expected : Nat) : IO Unit := do
  let original := source n
  unless original == expected do
    throw (IO.userError s!"Lean returned {original}, ANF and SSA returned {expected}")
  let trials := 1000
  let t ← IO.monoNanosNow
  for _ in [:trials] do
    let got := native n
    unless got == expected do
      throw (IO.userError s!"native returned {got}, expected {expected}")
  let ns := (← IO.monoNanosNow) - t
  IO.println s!"[native] {name} {n} = {expected} · {trials} checked calls in {ns} ns (including dispatch)"

/-- Use Lean's own interpreter bridge, with a new ELF symbol for each load.
A short-lived generated declaration stays out of the user's environment. -/
elab "#sinter_eval_native " id:ident arg:num : command => do
  unless System.Platform.target.startsWith "x86_64" && System.Platform.isLinux do
    throwError "in-process ELF evaluation requires x86-64 Linux"
  let i ← reflectInput id
  let p := (← selected i).image
  let expected ← match reference i p arg.getNat with
    | .ok n => pure n
    | .error e => throwErrorAt arg "{e}"
  let name := Name.mkSimple s!"sinterlive{← IO.monoNanosNow}"
  let env ← getEnv
  let decl := mkPrivateNameCore env.mainModule ((← getCurrNamespace) ++ name)
  let sym := getSymbolStem env decl
  let bytes ← build i p sym
  IO.FS.withTempDir fun dir => do
    let file := dir / "live.so"
    IO.FS.writeBinFile file bytes
    loadDynlib (← IO.FS.realPath file)
  withoutModifyingEnv do
    let fn := mkIdent name
    let exportName := Syntax.mkStrLit sym
    elabCommand (← `(@[extern $exportName:str] private def $fn (_ : Nat) : Nat := 2^63))
    let actual ← resolveGlobalConstNoOverload fn
    unless getSymbolStem (← getEnv) actual == sym do
      throwError "native bridge symbol mismatch"
    elabCommand (← `(#eval Sinter.Elab.benchmark $(quote i.name.toString) $id $fn
      $(quote arg.getNat) $(quote expected)))

end Sinter.Elab
