/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanPlugin
import Sinter.Frontend.Dictionary
import Sinter.Frontend.Modular
import Sinter.Object.DebugSym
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
  let .isTrue checked := (inferInstance : Decidable (checkModuleWfFast m = true)) | none
  have wf := (congrFun checkModuleWf_eq_fast m).trans checked
  let (code, wit) ← X64.emitModuleX64OfWf m wf
  let xs := Sinter.Object.DebugSym.procedures m (wit.funcs.map (·.entryOff)) code.size
  let syms : List ElfExport := exports.map fun (name, i) =>
    let start := wit.funcs[i]!.entryOff
    { name, codeOff := start, size := xs[i]!.2.2.toNat }
  let elf ← Sinter.Object.DebugSym.hostElf syms code xs
  guard (checkStandaloneHostElf64 elf)
  return elf

/-- Shared with the CLI. Check proof rewrites before overlaying any
    partial implementations. Only the kernel view resolves dictionaries. -/
abbrev compilerInputs := Dictionary.compilerInputs

/-- The compiler itself has a deeper application spine than a small user
    program. Use the same fuel for both sides of the bootstrap gate. -/
def compilerFuel : Nat := 4096

private def prepare (env : KEnv) (spec : ByteArray) (partialOK : Bool)
    (ops : OperationalBodies) : Option (Perceus.AnfModule × Specialize.Exports × Bool) := do
  let names ← String.fromUTF8? spec
  let entries := (names.splitOn "\n").map Cli.parseEntrySpec
  let (view, opIndex, rules) ← (compilerInputs env partialOK partialOK ops).toOption
  (eraseEntriesWith view entries compilerFuel true partialOK opIndex rules).toOption

private def assemble (used : Bool) (opt : Perceus.AnfModule × Specialize.Exports) : Option ByteArray :=
  let artifact := lowerEntries opt.1 opt.2 used runtimeFuncs compilerFuel
  -- The self-hosting ABI exports the entire runtime, including host-only byte operations.
  let mod := checkedMiddleEndFrom runtimeFuncs.size artifact.ssa
  checkedElf? mod (runtimeExports ++ artifact.exports)

/-- Pure session interface for hosts compiling successive entry sets.
    Return the new worker bank only after successful ELF construction. -/
def compileResident (bank : Core.ModularSpec.DirectBank) (env : KEnv) (spec : ByteArray)
    (partialOK : Bool) (ops : OperationalBodies) :
    Option (Core.ModularSpec.DirectBank × ByteArray) :=
  match prepare env spec partialOK ops with
  | none => none
  | some (anf,names,used) =>
    let result := Core.ModularSpec.optimize bank anf names
    (assemble used result.1.val).map (result.2.1,·)

/-- The byte ABI cannot return a session. Erase its unused state and
    specialize the same worker driver with the cold resolver. -/
def compile (env : KEnv) (spec : ByteArray) (partialOK : Bool)
    (ops : OperationalBodies) : ByteArray :=
  match prepare env spec partialOK ops with
  | none => .empty
  | some (anf,names,used) => (assemble used (Specialize.optimizeEntries anf names)).getD .empty

theorem compileResident_eq (bank : Core.ModularSpec.DirectBank) (env : KEnv)
    (spec : ByteArray) (partialOK : Bool) (ops : OperationalBodies) :
    ((compileResident bank env spec partialOK ops).map Prod.snd).getD .empty =
      compile env spec partialOK ops := by
  unfold compileResident compile
  cases prepare env spec partialOK ops with
  | none => rfl
  | some a =>
    obtain ⟨anf,names,used⟩ := a
    simp only [(Core.ModularSpec.optimize bank anf names).1.property]
    cases assemble used (Specialize.optimizeEntries anf names) <;> rfl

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
        directives := ops.directives ++ m.operational.directives
        implementedBy := ops.implementedBy ++ m.operational.implementedBy }

def sinterCompileBundleToElf64 (bytes entryNameBytes : ByteArray) : ByteArray :=
  bundle bytes entryNameBytes (bytes.size / 4 + 1) 0 [] {}

end Sinter.Bootstrap
