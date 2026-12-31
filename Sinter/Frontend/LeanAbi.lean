/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanPlugin
import Sinter.Object.Elf64Reloc

/-! Lean ABI entry points for checked x86-64 arena code. The Lean runtime
    lives in the process loading the plugin. The host adapter owns the
    conversion between Lean objects and private Sinter heap offsets. -/
set_option autoImplicit false

namespace Sinter.Frontend.LeanAbi
open Sinter.Backend Sinter.Object.Elf64Reloc

/-- One nibble per argument, least significant first after the result.
    Zero terminates the argument list. See host/sinter_lean_abi.c. -/
private def kind : KExpr → Option Nat
  | .const n [] =>
    if n == .mkSimple "Nat" then some 1
    else if n == .mkSimple "Bool" then some 2
    else if n == .mkSimple "ByteArray" then some 3
    else none
  | .app (.const n [.zero]) (.const elem []) =>
    if n != .mkSimple "Array" then none
    else if elem == .mkSimple "Nat" then some 4
    else if elem == .mkSimple "Bool" then some 5
    else none
  | _ => none

structure Signature where
  arity : Nat
  bits : UInt32
  deriving BEq

private def parseType (args : List Nat) : KExpr → Option Signature
  | .forallE _ arg rest => do
    guard (args.length < 5)
    parseType ((← kind arg) :: args) rest
  | result => do
    guard (!args.isEmpty)
    let n := args.foldl (fun acc k => 16 * acc + k) 0
    return ⟨args.length, (16 * n + (← kind result)).toUInt32⟩

private def signature (env : KEnv) (entry : KName) : Option Signature :=
  match env.findDecl? entry with
  | some (.defn _ [] ty _ none) | some (.opaqueDecl _ [] ty (some _)) => parseType [] ty
  | _ => none

/-- Expose only monomorphic first-order calls with explicit scalar or
    container types. A replacement must obey the same boundary. -/
def check (env : KEnv) (name : String) (entry : KName) : Option Signature := do
  guard (name.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    name.toList.all (fun c => c.isAlphanum || c == '_') &&
    !name.startsWith "lean_" && !name.startsWith "sinter_lean_" && !name.endsWith "___boxed")
  let sig ← signature env entry
  if let some r := env.csimpRules.find? (·.srcConst == entry) then
    guard (signature env r.targetConst == some sig)
  return sig

/-- SysV passes up to five Lean values in RDI through R8. R9D holds the
    descriptor. A tail jump preserves stack alignment and the return PC.
    The interpreter's owning entry takes a boxed Bool and returns one.
    All relocations lie past the end of the replayed text. -/
private def adapter (t : Text) (name : String) (bits : UInt32) : Text :=
  let code := t.code.push4 0xf3 0x0f 0x1e 0xfa |>.push2 0x41 0xb9 |>.pushU32LE bits |>.push8 0xe9
  { code := code.pushU32LE 0, defs := t.defs.push (name,t.code.size)
    calls := t.calls.push (code.size,"sinter_lean_invoke") }

def pluginObject (code : ByteArray) (body alloc : Nat) (name : String) (sig : Signature) :
    Option ByteArray := do
  guard (body < code.size && alloc < code.size)
  let t : Text := {code := {bytes := code}, defs := #[("sinter_lean_body",body),("sinter_lean_alloc",alloc)]}
  let t := adapter t name sig.bits
  let t := adapter t (name ++ "___boxed") (sig.bits ||| 0x80000000)
  objectFile t ["sinter_lean_body","sinter_lean_alloc"]

/-- Use the installed linker when available, or the system ELF linker
    in a Lake build directory. Publish only a successful link. -/
def link (obj : ByteArray) (outDir stem : String) : IO Unit := do
  let bin ← IO.appDir
  let helper := bin / "sinter_lean_abi.o"
  let lld := bin / ".." / ".." / "bin" / "ld.lld"
  let cmd := if ← lld.pathExists then lld.toString else "ld"
  IO.FS.withTempDir fun dir => do
    let input := dir / "body.o"
    let output := dir / "plugin.so"
    IO.FS.writeBinFile input obj
    let result ← IO.Process.output {
      cmd, args := #["-shared", "-z", "noexecstack", "-z", "now", "-z", "relro", "-o",
        output.toString, input.toString, helper.toString] }
    unless result.exitCode == 0 do throw (IO.userError result.stderr)
    IO.FS.createDirAll outDir
    IO.FS.writeBinFile s!"{outDir}/lib{stem}.so" (← IO.FS.readBinFile output)

private theorem mixed_arguments :
    let ty := fun n => KExpr.const (.mkSimple n) []
    let arr := KExpr.app (.const (.mkSimple "Array") [.zero]) (ty "Nat")
    let fn := KExpr.forallE .anonymous
    parseType [] (fn arr (fn (ty "Bool") (ty "ByteArray"))) == some ⟨2,0x243⟩ := by decide +kernel

private theorem rejects_wide_scalar :
    parseType [] (.forallE .anonymous (.const (.mkSimple "UInt64") [])
      (.const (.mkSimple "Nat") [])) = none := by decide +kernel

end Sinter.Frontend.LeanAbi
