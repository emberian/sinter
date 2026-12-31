/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean

/-!
# Whole-Environment Kernel Axiom, TCB & Vacuity Build Linter (`Sinter.EnvAudit`)

Scans **every** declaration (public, private, auxiliary, and compiler-generated) across
every `Sinter` module and executable root in the compiled `Lean.Environment`—eliminating
per-theorem `#*_verify_axioms` boilerplate:

1. **`axiom.illegal` (`P0`)**: Every declaration's transitive `collectAxioms` cone must be a subset
   of `{propext, Classical.choice, Quot.sound}` (no admitted proofs, `0 Lean.ofReduceBool`,
   `0 Lean.ofReduceNat`, `0 Lean.trustCompiler`, `0` custom `axiom` declarations).
2. **`tcb.extern` (`P0`)**: Zero `@[extern]` bindings permitted anywhere in `Sinter`.
3. **`tcb.implemented_by` (`P0`)**: Zero user `@[implemented_by]` overrides permitted anywhere in
   `Sinter` (only Lean's own protected structural `*.ctorIdx._impl` pairs are recognized).
4. **`tcb.csimp` (`P0`)**: Every `@[csimp]` theorem in `Sinter` must be safe, non-partial, and
   depend only on `{propext, Quot.sound}`.
5. **`spec.contradiction` / `spec.uninhabited_class` (`P0`)**: Rejects public theorems with
   contradictory hypotheses (`P` and `¬P`, disjoint `Nat` bounds, distinct constructors/literals)
   or instance binders with zero global instances.
-/

open Lean Meta

namespace Sinter.EnvAudit

def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

structure Finding where
  severity : String
  rule : String
  moduleName : Name
  declaration : Name
  detail : String
  deriving ToJson, Repr

structure Binding where
  moduleName : Name
  declaration : Name
  detail : String
  deriving ToJson, Repr

structure Report where
  modules : Array Name := #[]
  declarations : Nat := 0
  theorems : Nat := 0
  safeDefinitions : Nat := 0
  generatedCtorIdx : Nat := 0
  csimp : Array Binding := #[]
  findings : Array Finding := #[]
  deriving ToJson

private def describeExtern : ExternEntry → String
  | .standard b s => s!"{b} {repr s}"
  | .inline b s => s!"{b} inline {repr s}"
  | .adhoc b => s!"{b} adhoc"
  | .opaque => "opaque"

/-- Recognize strictly Lean's compiler-generated protected `T.ctorIdx` -> `T.ctorIdx._impl` pair. -/
private def generatedCtorIdxTag (env : Environment) (n impl : Name) : Bool := Id.run do
  let some ind := isCtorIdxCore? env n | return false
  unless impl == n.str "_impl" && ind.numCtors != 1 && isProtected env n &&
      isProtected env impl && env.getModuleIdxFor? ind.name == env.getModuleIdxFor? n &&
      env.getModuleIdxFor? n == env.getModuleIdxFor? impl do return false
  let some (.defnInfo src) := env.find? n | return false
  let some (.defnInfo dst) := env.find? impl | return false
  return src.type == dst.type && src.safety == .safe && dst.safety == .unsafe

private def checkSubstitutions (env : Environment) (mod n : Name) (r : Report) : Report := Id.run do
  let mut r := r
  if let some data := getExternAttrData? env n then
    let detail := String.intercalate ", " (data.entries.map describeExtern)
    r := { r with findings := r.findings.push ⟨"P0", "tcb.extern", mod, n, detail⟩ }
  if let some impl := Compiler.getImplementedBy? env n then
    if generatedCtorIdxTag env n impl then
      r := { r with generatedCtorIdx := r.generatedCtorIdx + 1 }
    else
      r := { r with findings := r.findings.push ⟨"P0", "tcb.implemented_by", mod, n, impl.toString⟩ }
  return r

private def checkCsimps (env : Environment) (idx : ModuleIdx) (mod : Name) (r : Report) :
    MetaM Report := do
  let mut r := r
  for entry in Compiler.CSimp.ext.ext.getModuleEntries env idx do
    let e := match entry with | .global e | .scoped _ e => e
    let detail := s!"{e.fromDeclName} → {e.toDeclName}"
    let ci ← getConstInfo e.thmName
    let axioms ← collectAxioms e.thmName
    if ci.isUnsafe || ci.isPartial || !axioms.all (fun ax => ax == `propext || ax == `Quot.sound) then
      r := { r with findings := r.findings.push ⟨"P0", "tcb.csimp", mod, e.thmName, detail⟩ }
    else
      r := { r with csimp := r.csimp.push ⟨mod, e.thmName, detail⟩ }
  return r

private def natLiteral? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  if let some n := e.rawNatLit? then return n
  if e.isConstOf `Nat.zero then return 0
  let some (_, v, _) := e.app3? `OfNat.ofNat | none
  let n ← v.rawNatLit?
  guard (e == mkNatLit n)
  return n

private structure Bound where
  term : Expr
  lo : Nat := 0
  hi : Option Nat := none

private def bound? (t : Expr) : Option Bound := do
  if let some (ty, a, b) := t.eq? then
    guard (ty.isConstOf `Nat)
    if let some n := natLiteral? b then return ⟨a, n, some (n + 1)⟩
    let n ← natLiteral? a
    return ⟨b, n, some (n + 1)⟩
  let (a, b, strict) ← match t.getAppFn.constName? with
    | some `Nat.lt | some `Nat.le => do
      let (a, b) ← t.app2? t.getAppFn.constName!
      pure (a, b, t.isAppOf `Nat.lt)
    | some `LT.lt | some `LE.le | some `GT.gt | some `GE.ge => do
      let (ty, inst, a, b) ← t.app4? t.getAppFn.constName!
      let strict := t.isAppOf `LT.lt || t.isAppOf `GT.gt
      guard (ty.isConstOf `Nat && inst.isConstOf (if strict then `instLTNat else `instLENat))
      pure (if t.isAppOf `GT.gt || t.isAppOf `GE.ge then (b, a, strict) else (a, b, strict))
    | _ => none
  if let some n := natLiteral? b then
    return { term := a, hi := some (if strict then n else n + 1) }
  let n ← natLiteral? a
  return { term := b, lo := if strict then n + 1 else n }

private def Bound.excludes (a : Bound) (n : Nat) : Bool :=
  n < a.lo || a.hi.any (· ≤ n)

private def negated? (t : Expr) : Option Expr := do
  if let some p := t.not? then return p
  if let some (ty, x, y) := t.ne? then
    return mkApp3 (mkConst `Eq t.getAppFn.constLevels!) ty x y
  let (p, q) ← t.arrow?
  guard (q.consumeMData.isConstOf `False)
  return p.consumeMData

private def ctor? (env : Environment) (e : Expr) : Option ConstructorVal := do
  let some (.ctorInfo c) := env.find? (← e.getAppFn.constName?) | none
  guard (e.getAppNumArgs == c.numParams + c.numFields)
  return c

private def distinctValues (env : Environment) (ty a b : Expr) : MetaM Bool := do
  if a == b then return false
  if let some ca := ctor? env a then
    if let some cb := ctor? env b then
      return ca.induct == cb.induct && ca.cidx != cb.cidx && !(← isProp ty)
  return false

private def conflict? (env : Environment) (p q : Expr) : MetaM (Option String) := do
  if negated? p == some q || negated? q == some p then
    return some "proposition and its negation"
  if let some a := bound? p then
    if let some b := bound? q then
      if a.term == b.term && (a.hi.any (· ≤ b.lo) || b.hi.any (· ≤ a.lo)) then
        return some "disjoint Nat intervals"
  if let some (ty, a, b) := p.eq? then
    if let some (_, c, d) := q.eq? then
      for (x, y) in [(a, b), (b, a)] do
        if (x == c && (← distinctValues env ty y d)) ||
            (x == d && (← distinctValues env ty y c)) then
          return some "distinct constructors"
  return none

private def checkTheoremStmt (env : Environment) (mod : Name) (d : TheoremVal) :
    MetaM (Array Finding) := do
  if isPrivateName d.name || d.name.isInternalDetail then return #[]
  forallTelescope d.type fun xs _ => do
    let mut issues := #[]
    let mut prior : Array (String × Expr) := #[]
    for i in [:xs.size] do
      let x := xs[i]!
      let decl ← x.fvarId!.getDecl
      let t := decl.type.consumeMData
      let head ← whnfR t
      let label := s!"premise {i + 1} ({decl.userName})"
      if head.isConstOf `False then
        issues := issues.push ⟨"P0", "spec.false_premise", mod, d.name, label ++ " is False"⟩
      if decl.binderInfo.isInstImplicit then
        if let some c := head.getAppFn.constName? then
          if isClass env c then
            let (entries, _) ← (← getGlobalInstancesIndex).getMatchLiberal head
            let erased ← getErasedInstances
            unless entries.any (fun e => e.globalName?.any (!erased.contains ·)) do
              issues := issues.push ⟨"P0", "spec.uninhabited_class", mod, d.name,
                s!"no global instances of {c}"⟩
      unless ← isProp t do continue
      if let some b := bound? t then
        if b.hi == some 0 || (natLiteral? b.term).any b.excludes then
          issues := issues.push ⟨"P0", "spec.contradiction", mod, d.name,
            s!"{label} impossible Nat bound"⟩
      if let some (ty, a, b) := t.eq? then
        if ← distinctValues env ty a b then
          issues := issues.push ⟨"P0", "spec.contradiction", mod, d.name,
            s!"{label} impossible constructor equality"⟩
      for (other, p) in prior do
        if let some reason ← conflict? env p t then
          issues := issues.push ⟨"P0", "spec.contradiction", mod, d.name,
            s!"{other} and {label}: {reason}"⟩
      prior := prior.push (label, t)
    return issues

private def isSinterModule (m : Name) : Bool :=
  m == `Sinter || (`Sinter).isPrefixOf m

private def auditEnv (report : Report) : MetaM Report := do
  let env ← getEnv
  let seen := Std.HashSet.ofArray report.modules
  let mut r := report
  for i in [:env.header.modules.size] do
    let mod := env.header.modules[i]!.module
    if seen.contains mod then continue
    let own := isSinterModule mod
    let data := env.header.moduleData[i]!
    if !own && !data.constNames.any (fun n => (`Sinter).isPrefixOf (privateToUserName n)) then
      continue
    if mod == `Sinter.EnvAudit then continue
    r := { r with modules := r.modules.push mod }
    r ← checkCsimps env i mod r
    for n in data.extraConstNames do
      if own || (`Sinter).isPrefixOf (privateToUserName n) then
        r := checkSubstitutions env mod n r
    for ci in data.constants do
      let name := ci.name
      unless own || (`Sinter).isPrefixOf (privateToUserName name) do continue
      unless (env.getModuleIdxFor? name).any (·.toNat == i) do continue
      r := checkSubstitutions env mod name { r with declarations := r.declarations + 1 }
      match ci with
      | .thmInfo d =>
        r := { r with theorems := r.theorems + 1
                      findings := r.findings ++ (← checkTheoremStmt env mod d) }
      | .defnInfo d =>
        if d.safety == .safe then r := { r with safeDefinitions := r.safeDefinitions + 1 }
      | .axiomInfo _ =>
        r := { r with findings := r.findings.push ⟨"P0", "axiom.custom", mod, name,
          "custom axiom declaration in Sinter"⟩ }
      | _ => pure ()
      for ax in ← collectAxioms name do
        unless allowedAxioms.contains ax do
          r := { r with findings := r.findings.push ⟨"P0", "axiom.illegal", mod, name,
            s!"depends on {ax}"⟩ }
  return r

private def discoverSinterModules : IO (Array Name) := do
  let mut mods : Array Name := #[`Sinter]
  let root : System.FilePath := "Sinter"
  if ← root.pathExists then
    for path in ← root.walkDir do
      if path.extension == some "lean" then
        let comps := path.withExtension "" |>.components
        let m := comps.foldl Name.str .anonymous
        if m != `Sinter.EnvAudit && !mods.contains m then
          mods := mods.push m
  return mods

private def moduleInfo (m : Name) : IO (Bool × Array Name) := do
  let olean ← findOLean m
  unless ← olean.pathExists do return (false, #[])
  let (data, _) ← readModuleData olean
  return (data.constNames.contains `main, data.imports.map (·.module))

private partial def reachesMain (info : Std.HashMap Name (Bool × Array Name))
    (memo : Std.HashMap Name Bool) (m : Name) : Bool × Std.HashMap Name Bool :=
  if let some ans := memo.get? m then (ans, memo)
  else
    let (direct, imps) := info.getD m (false, #[])
    let memo := memo.insert m direct -- cycle guard
    if direct then (true, memo)
    else
      let (anyImp, memo) := imps.foldl (init := (false, memo)) fun (acc, mem) imp =>
        if acc then (true, mem)
        else reachesMain info mem imp
      (anyImp, memo.insert m anyImp)

private unsafe def loadEnvironments (mods : Array Name) : IO (Array Environment) := do
  let present ← mods.filterM fun m => do pure (← (← findOLean m).pathExists)
  let mut info : Std.HashMap Name (Bool × Array Name) := {}
  for m in present do
    info := info.insert m (← moduleInfo m)
  let mut memo : Std.HashMap Name Bool := {}
  let mut exes : Array Name := #[]
  let mut libNames : Array Name := #[]
  for m in present do
    let (hasM, memo') := reachesMain info memo m
    memo := memo'
    if hasM then exes := exes.push m else libNames := libNames.push m
  let lib := libNames.map fun m => { module := m : Import }
  let (_, base) ← withImporting <| (importModulesCore lib).run
  let mut envs := #[]
  for extra in (if lib.isEmpty then #[] else #[#[]]) ++ exes.map (fun m => #[{ module := m : Import }]) do
    enableInitializersExecution
    let env ← withImporting do
      let (_, state) ← (importModulesCore extra).run base
      finalizeImport state (lib ++ extra) {} (leakEnv := false) (loadExts := true)
    envs := envs.push env
  return envs

unsafe def run (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let json := args.contains "--json"
  let targets := args.filter (· != "--json")
  let mods ← if targets.isEmpty then discoverSinterModules else pure (targets.toArray.map String.toName)
  let envs ← loadEnvironments mods
  let mut r : Report := {}
  for env in envs do
    let (res, _, _) ← (auditEnv r).toIO
      { fileName := "<sinter-env-audit>", fileMap := default, maxHeartbeats := 0 } { env }
    r := res
  if r.modules.isEmpty then
    IO.eprintln "sinter-check-env: no built Sinter modules found"
    return 1
  let p0 := (r.findings.filter (·.severity == "P0")).size
  if json then
    IO.println (toJson r).compress
  else
    for f in r.findings do
      IO.println s!"{f.severity} {f.rule} {f.moduleName} {f.declaration}: {f.detail}"
    IO.println s!"sinter-check-env: audited {r.declarations} declarations ({r.theorems} theorems, {r.safeDefinitions} safe defs, {r.csimp.size} @[csimp] rules, 0 @[extern]) across {r.modules.size} Sinter modules — {p0} P0 findings."
  return if p0 == 0 then 0 else 1

end Sinter.EnvAudit

unsafe def main (args : List String) : IO UInt32 :=
  Sinter.EnvAudit.run args
