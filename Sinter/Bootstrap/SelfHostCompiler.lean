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

/-! The standalone bootstrap only needs a single X64 plan per function.
    A shared row supplies the same flow and points to register allocation,
    address sizing and final layout, including in a compiler that implements
    a Lean thunk by an ordinary function call. -/

namespace Planning

-- Keep forcing on the valid-module side of the well-formedness test.
private def pin (r : SinterFunc × ReplayData) : SinterFunc × ReplayData :=
  let a := r.2.analysis.get
  (r.1, { r.2 with analysis := Thunk.mk fun _ => a })

private theorem pin_eq : pin = id := by
  funext r
  obtain ⟨f,slots,slices,a,table,calls⟩ := r
  have h : (Thunk.mk fun _ => a.get) = a := Thunk.ext rfl
  simp only [pin,h,id_eq]

private def materialize {m : SinterModule} (c : ModuleReplay m) : ModuleReplay m :=
  {c with rows := c.rows.map pin, valid := by rw [pin_eq,Array.map_id,c.valid]}

private def plans {m : SinterModule} (c : ModuleReplay m) : Array AllocPlan :=
  c.rows.map fun (f,d) =>
    TreeScan.allocateWith f d.flow d.points 10 12 (defaultCalleeSavedGprs 10)

private theorem plans_eq (m : SinterModule) (c : ModuleReplay m) : plans c = X64.plans m := by
  simp only [plans,c.valid,Array.map_map,X64.plans,← Array.toList_map,Array.toArray_toList]
  rfl

private def layout (m : SinterModule) (c : ModuleReplay m) (w : X64.X64ModWitness) :=
  let offsets := offsetsX64 false m w
  (List.range m.funcs.size).foldlM (stepX64Cached offsets c.fetch false m w) {}

private theorem layout_eq (m : SinterModule) (c : ModuleReplay m) (w : X64.X64ModWitness) :
    layout m c w = layoutX64 m w := by
  have step : stepX64Cached (offsetsX64 false m w) c.fetch false m w =
      layoutX64Step m w := by
    funext l i
    simp only [layoutX64Step,stepX64With,stepX64Cached,withReplay_eq]
  simp only [layout, step, layoutX64]

private def emitRows (m : SinterModule) (c : ModuleReplay m) :
    Option (ByteArray × X64.X64ModWitness) := do
  let ps := plans c
  let rows ← measureRows m.funcs.size (fun i => c.rows[i]?) ps (X64.sizingWith m) 2147483647
  let fs := X64.witnesses m ps rows
  let l ← layout m c ⟨fs,#[]⟩
  return (l.text, ⟨fs,l.obsRev.reverse.toArray⟩)

private theorem emitRows_eq (m : SinterModule) (c : ModuleReplay m) :
    emitRows m c = X64.emitOrdinary m := by
  simp only [emitRows,plans_eq,measureRows_eq,layout_eq,X64.emitOrdinary]

def emit (m : SinterModule) : Option (ByteArray × X64.X64ModWitness) :=
  let c := prepareReplay m
  if c.wf then emitRows m (materialize c) else none

/-- Exact reference result, including rejection, every byte, and the witness. -/
theorem emit_eq (m : SinterModule) : emit m = X64.emitModuleX64 m := by
  simp only [emit, ModuleReplay.wf_eq, checkModuleWf_eq_fast, emitRows_eq,
    X64.emitModuleX64, X64.emitModuleX64OfWf, dite_eq_ite]

theorem certified (m : SinterModule) {code : ByteArray} {w : X64.X64ModWitness}
    (ok : emit m = some (code,w)) : checkNativeModuleX64 m code w = true := by
  rw [emit_eq, X64.emitModuleX64] at ok
  split at ok
  next wf => exact X64.emitModuleX64_certified m ((congrFun checkModuleWf_eq_fast m).trans wf) ok
  next => contradiction

end Planning

private def package (emit : SinterModule → Option (ByteArray × X64.X64ModWitness))
    (m : SinterModule) (exports : List (String × Nat)) : Option ByteArray := do
  let names := exports.map Prod.fst
  guard (!names.any String.isEmpty && names.eraseDups.length == names.length)
  guard (exports.all (fun e => e.2 < m.funcs.size))
  let (code, wit) ← emit m
  let xs := Sinter.Object.DebugSym.procedures m (wit.funcs.map (·.entryOff)) code.size
  let syms : List ElfExport := exports.map fun (name, i) =>
    let start := wit.funcs[i]!.entryOff
    { name, codeOff := start, size := xs[i]!.2.2.toNat }
  let elf ← Sinter.Object.DebugSym.hostElf syms code xs
  guard (checkStandaloneHostElf64 elf)
  return elf

def checkedElf? (m : SinterModule) (exports : List (String × Nat)) : Option ByteArray :=
  package Planning.emit m exports

/-- Sharing does not change even the ELF envelope or export validation. -/
theorem checkedElf?_eq (m : SinterModule) (exports : List (String × Nat)) :
    checkedElf? m exports = package X64.emitModuleX64 m exports := by
  rw [checkedElf?, funext Planning.emit_eq]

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

-- Only the three bundle fields travel through this ABI. Keep their
-- prefixes reversed so adding a module walks the new lists once, even
-- when a bundle has hundreds of modules. Reversal restores lookup order.
private def extendOps (rev next : OperationalBodies) : OperationalBodies :=
  { bodies := next.bodies.reverseAux rev.bodies
    directives := next.directives.reverseAux rev.directives
    implementedBy := next.implementedBy.reverseAux rev.implementedBy }

private def finishOps (rev : OperationalBodies) : OperationalBodies :=
  { bodies := rev.bodies.reverse
    directives := rev.directives.reverse
    implementedBy := rev.implementedBy.reverse }

private theorem finishOps_extend (rev next : OperationalBodies) :
    finishOps (extendOps rev next) =
      { bodies := (finishOps rev).bodies ++ next.bodies
        directives := (finishOps rev).directives ++ next.directives
        implementedBy := (finishOps rev).implementedBy ++ next.implementedBy } := by
  simp [finishOps,extendOps,List.reverseAux_eq_append]

private def bundle (b spec : ByteArray) : Nat → Nat → List KEnv → OperationalBodies → ByteArray
  | 0, _, _, _ => .empty
  | fuel+1, i, es, rev => Id.run do
    if i == b.size then
      if es.isEmpty then return .empty
      return compile (mergeKEnvs es.reverse) spec true (finishOps rev)
    let some (m,stop) := module? b i | return .empty
    return bundle b spec fuel stop (m.kenv :: es) (extendOps rev m.operational)

def sinterCompileBundleToElf64 (bytes entryNameBytes : ByteArray) : ByteArray :=
  bundle bytes entryNameBytes (bytes.size / 4 + 1) 0 [] {}

end Sinter.Bootstrap
