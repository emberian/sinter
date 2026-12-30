/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanPlugin
import Sinter.Frontend.Dictionary
import Sinter.Runtime.Allocator

/-! Pure compiler ABI. A successful call returns the complete checked ELF file.
    Empty output signals rejection. Entry specifications use the CLI spelling,
    one per line. A bundle is a sequence of little-endian u32 lengths followed
    by the corresponding unmodified olean bytes, in CLI input order.
    A zero length introduces three such records for an olean with its
    server and private companions. -/

set_option autoImplicit false
namespace Sinter.Cli
open Sinter.Frontend Sinter.Frontend.OleanPlugin

/-- Numeric name components follow Lean decimal syntax. Fold the characters
    directly so the compiler does not need a general string slice iterator. -/
private def decimal (seg : String) : Option Nat :=
  let rec go : List Char → Nat → Bool → Option Nat
    | [], n, digit => if digit then some n else none
    | c :: cs, n, digit =>
      if c.toNat == 95 then
        if digit then go cs n false else none
      else if 48 ≤ c.toNat && c.toNat ≤ 57 then go cs (n * 10 + (c.toNat - 48)) true
      else none
  go seg.toList 0 false

/-- Parse a dotted Lean declaration name (`Foo.Bar.baz`) into a `KName`. -/
def parseKName (s : String) : KName :=
  let parts := s.splitOn "."
  parts.foldl (init := KName.anonymous) fun acc seg =>
    if seg.isEmpty then acc
    else match decimal seg with
      | some n => .num acc n
      | none   => .str acc seg

/-- Parse `--entry` accepting either `DeclName` (symbol defaults to `mangleLeanSymbol`)
    or `c_symbol=DeclName`. -/
def parseEntrySpec (s : String) : String × KName :=
  match s.splitOn "=" with
  | [sym, decl] => (sym, parseKName decl)
  | _ =>
    let nm := parseKName s
    (mangleLeanSymbol nm, nm)

end Sinter.Cli

namespace Sinter.Bootstrap
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Frontend Sinter.Frontend.OleanPlugin
open Sinter.Object.Elf64Host Sinter.Runtime

def checkedElf? (m : SinterModule) (exports : List (String × Nat)) : Option ByteArray := do
  let names := exports.map Prod.fst
  guard (!names.any String.isEmpty && names.eraseDups.length == names.length)
  guard (exports.all (fun e => e.2 < m.funcs.size))
  let .isTrue wf := (inferInstance : Decidable (checkModuleWf m = true)) | none
  let (code, wit) ← X64.emitModuleX64OfWf m wf
  guard (checkNativeModuleX64OfWf m code wit wf)
  let syms : List ElfExport := exports.map fun (name, i) =>
    let start := wit.funcs[i]!.entryOff
    let stop := if i + 1 < m.funcs.size then wit.funcs[i+1]!.entryOff else code.size
    { name, codeOff := start, size := stop - start }
  let elf := writeHostElf64So syms code
  guard (checkStandaloneHostElf64 elf)
  return elf

/-- Shared with the CLI. Check proof rewrites before overlaying any
    partial implementations. Only the kernel view resolves dictionaries. -/
def compilerInputs (env : KEnv) (partialOK olean : Bool) (ops : OperationalBodies) :
    Except EraseError (CompileEnv × OpLookup × List (KName × KName)) := do
  let rules ← verifyAllCsimps env
  let execEnv := if partialOK then {env with decls := ops.bodies ++ env.decls} else env
  let index := CompileEnv.indexed execEnv
  let kernel := if partialOK then CompileEnv.indexed env else index
  let opIndex := if partialOK then OpLookup.indexed ops else {}
  let view := if olean then
      {index with prepareBody := Dictionary.prepare kernel, reduceApp? := Dictionary.reduce? kernel}
    else index
  return (view, opIndex, rules)

/-- The compiler itself has a deeper application spine than a small user
    program. Use the same fuel for both sides of the bootstrap gate. -/
def compilerFuel : Nat := 4096

private def compile (env : KEnv) (spec : ByteArray) (partialOK : Bool)
    (ops : OperationalBodies) : ByteArray := Id.run do
  let some names := String.fromUTF8? spec | return .empty
  let entries := (names.splitOn "\n").map Cli.parseEntrySpec
  let .ok (view, opIndex, rules) := compilerInputs env partialOK partialOK ops | return .empty
  let .ok (anf, names, used) := eraseEntriesWith view entries compilerFuel true partialOK opIndex rules
    | return .empty
  let (opt, exports) := Specialize.optimizeEntries anf names
  let artifact := lowerEntries opt exports used runtimeFuncs compilerFuel
  -- The self-hosting ABI exports the entire runtime, including host-only byte operations.
  let mod := checkedMiddleEndFrom runtimeFuncs.size artifact.ssa
  return (checkedElf? mod (runtimeExports ++ artifact.exports)).getD .empty

def sinterCompileKEnvBinToElf64 (kenvSlab entryNameBytes : ByteArray) : ByteArray :=
  match decodeKEnvBin kenvSlab with
  | .error _ => .empty
  | .ok env => compile env entryNameBytes false {}

def sinterCompileOleanToElf64 (oleanBytes entryNameBytes : ByteArray) : ByteArray :=
  match decodeOleanModuleData oleanBytes with
  | .error _ => .empty
  | .ok m => compile (mergeKEnvs [m.kenv]) entryNameBytes true m.operational

private def record? (b : ByteArray) (i : Nat) : Option (ByteArray × Nat) := do
  if i + 4 > b.size then return ← none
  let len := b[i]!.toNat + 256 * (b[i+1]!.toNat + 256 * (b[i+2]!.toNat + 256 * b[i+3]!.toNat))
  let stop := i + 4 + len
  if stop > b.size then return ← none
  return (b.extract (i+4) stop, stop)

private def module? (b : ByteArray) (i : Nat) : Option (DecodedOleanModule × Nat) := do
  let (file, j) ← record? b i
  if file.size != 0 then return (← (decodeOleanModuleData file).toOption, j)
  let (pub, k) ← record? b j
  let (server, l) ← record? b k
  let (priv, stop) ← record? b l
  return (← (decodeOleanParts pub server priv).toOption, stop)

private def bundle (b spec : ByteArray) : Nat → Nat → List KEnv → OperationalBodies → ByteArray
  | 0, _, _, _ => .empty
  | fuel+1, i, es, ops => Id.run do
    if i == b.size then
      if es.isEmpty then return .empty
      return compile (mergeKEnvs es.reverse) spec true ops
    let some (m,stop) := module? b i | return .empty
    return bundle b spec fuel stop (m.kenv :: es)
      { bodies := ops.bodies ++ m.operational.bodies
        implementedBy := ops.implementedBy ++ m.operational.implementedBy }

def sinterCompileBundleToElf64 (bytes entryNameBytes : ByteArray) : ByteArray :=
  bundle bytes entryNameBytes (bytes.size / 4 + 1) 0 [] {}

end Sinter.Bootstrap
