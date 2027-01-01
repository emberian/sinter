-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Environment
import Lean.Util.Path
import Lean.Data.Json
import Lean.Util.Recognizers

/-!
Generate standalone clients from *locally built* module data, without importing
project modules into the discoverer's environment. Usage with LEAN_PATH set:
    lean --run tests/wide/Discover.lean Module.Name [maxCandidates]
Each candidate still requires elaboration, bounded stock execution and comparison
by the caller. Safe total code can take arbitrarily long even on small inputs.
-/
open Lean

namespace Discover

private def valid (s : String) : Bool :=
  s.length ≤ 220 && (s.splitOn ".").all fun k =>
    !k.isEmpty && k.front.isAlpha && k.toList.all (fun c => c.isAlphanum || "_'!?₀₁₂₃₄₅₆₇₈₉".toList.contains c)

private def qname (s : String) : String :=
  String.intercalate "." <| (s.splitOn ".").map fun x => "«" ++ x ++ "»"

private structure Codec where
  family : String
  input : String → String
  digest : String → String
  weight : Nat := 1

private def number (x : String) := s!"({x} % 13 + 1)"
private def salt (x : String) (i : Nat) := s!"(({x} * {13 + 2*i} + {17*i}) % 65521)"
private def mix (x y : String) := s!"(({x} * 257 + {y}) % 1000003)"

private def scalar (s : String) : Option Codec := do
  if ["UInt8","UInt16","UInt32","UInt64","USize"].contains s then
    return ⟨"word", fun x => s!"({s}.ofNat {number x})", fun x => s!"{x}.toNat", 1⟩
  match s with
  | "Nat" => return ⟨"natural", number, id, 1⟩
  | "Int" => return ⟨"integer", fun x => s!"(Int.ofNat {number x} - 6)", fun x => s!"(Int.toNat (Int.neg {x}) * 2 + {x}.natAbs)", 1⟩
  | "Bool" => return ⟨"boolean", fun x => s!"(decide ({x} % 2 = 0))", fun x => s!"(if {x} then 1 else 0)", 1⟩
  | "Ordering" => return ⟨"ordering",
      fun x => s!"(compare ({x} % 3) 1)",
      fun x => s!"(match {x} with | .lt => 0 | .eq => 1 | .gt => 2)", 1⟩
  | "Int8" | "Int16" | "Int32" | "Int64" | "ISize" =>
    return ⟨"word", fun x => s!"({s}.ofInt (Int.ofNat {number x} - 6))",
      fun x => s!"({x}.toInt + 37).natAbs", 1⟩
  | "Float" => return ⟨"float", fun x => s!"(Float.ofNat {number x} / 7.0)", fun x => s!"{x}.toBits.toNat", 2⟩
  | "Char" => return ⟨"character", fun x => s!"(Char.ofNat ({x} % 26 + 97))", fun x => s!"{x}.toNat", 1⟩
  | "String" | "ByteArray" =>
    let str := s == "String"
    let bytes := if str then "" else ".toUTF8"
    return ⟨if str then "string" else "bytes",
      fun x => s!"(toString ({x} % 10000 + 10)){bytes}",
      fun x => s!"(let b := {x}{if str then ".toUTF8" else ""}; (b.extract 0 32).foldl (fun z c => (z * 31 + c.toNat) % 1000003) b.size)", 5⟩
  | _ => none

private abbrev Table := Std.HashMap Name ConstantInfo

private def codec (tab : Table) (asInput : Bool) : Nat → Expr → Option Codec
  | 0, _ => none
  | fuel+1, ty => do
    let .const name _ := ty.getAppFn | none
    let s := name.toString false
    let args := ty.getAppArgs
    if args.isEmpty then
      if let some c := scalar s then return c
    let sub := codec tab asInput fuel
    let k := s!"k{fuel}"
    let v := s!"e{fuel}"
    if s == "optParam" && args.size == 2 then return ← sub args[0]!
    if s == "Fin" && args.size == 1 then
      let n ← args[0]!.rawNatLit? <|> args[0]!.nat?
      guard (n ≥ 2 && n ≤ 65536)
      return ⟨"finite", fun x => s!"(Fin.ofNat {n} {x})", fun x => s!"{x}.val", 1⟩
    if s == "Lean.Name" then
      let some str := scalar "String" | none
      return ⟨"name", fun x => s!"(Lean.Name.str .anonymous {str.input x})",
        fun x => str.digest (x ++ ".toString"), 4⟩
    if let some (.defnInfo alias) := tab[name]? then
      guard (alias.hints.isAbbrev && alias.value.approxDepth ≤ 64 && args.size ≤ 4)
      let mut rhs := alias.value
      for arg in args do
        let .lam _ _ body _ := rhs | none
        rhs := body.instantiate1 arg
      return ← sub rhs
    if ["Array","List","Option"].contains s && args.size == 1 then
      let elem ← sub args[0]!
      if s == "Option" then
        return ⟨"optional", fun x => s!"(if {x} % 3 = 0 then none else some {elem.input x})",
          fun x => s!"(Option.elim {x} 0 (fun {v} => 1 + {elem.digest v}))", elem.weight + 2⟩
      let arr := s == "Array"
      let conv := if arr then ".toArray" else ""
      return ⟨if arr then "array" else "list",
        fun x => s!"((List.range ({x} % 8 + 1)).map (fun {k} => {elem.input s!"(({x} + {k} * 17) % 65521)"})){conv}",
        fun x => s!"({if arr then s!"({x}.extract 0 32)" else s!"({x}.take 32)"}.foldl (fun z {v} => {mix "z" (elem.digest v)}) 1)", elem.weight + 6⟩
    if s == "Except" && args.size == 2 then
      let a ← sub args[0]!
      let b ← sub args[1]!
      return ⟨"except", fun x => s!"(if {x} % 3 = 0 then Except.error {a.input x} else Except.ok {b.input x})",
        fun x => s!"(match {x} with | .error {v} => {mix "1" (a.digest v)} | .ok {v} => {mix "2" (b.digest v)})", a.weight + b.weight⟩
    if s == "Prod" && args.size == 2 then
      let a ← sub args[0]!
      let b ← sub args[1]!
      return ⟨"pair", fun x => s!"({a.input x}, {b.input (salt x 1)})",
        fun x => mix (a.digest (x ++ ".1")) (b.digest (x ++ ".2")), a.weight + b.weight⟩
    -- Permit simple, fully instantiated user-defined records and enumerations.
    let some (.inductInfo ind) := tab[name]? | none
    guard (args.size == ind.numParams && args.size ≤ 3 && ind.numIndices == 0 &&
      !ind.isRec && !ind.ctors.isEmpty && ind.ctors.length ≤ 8)
    let mut kind := ind.type
    for _ in args do
      let .forallE _ dom rest _ := kind | none
      guard (dom.isSort && !dom.isProp)
      kind := rest
    guard (kind.isSort && !kind.isProp)
    let mut names := #[]
    let mut fields : Array Codec := #[]
    for ctor in ind.ctors do
      let some (.ctorInfo c) := tab[ctor]? | none
      guard (valid (ctor.toString false) && (ctor.toString false).toName == ctor && c.numFields ≤ 4 && (ind.ctors.length == 1 || c.numFields == 0))
      names := names.push ("_root_." ++ qname (ctor.toString false))
      let mut ft := c.type
      for arg in args do
        let .forallE _ _ rest _ := ft | none
        ft := rest.instantiate1 arg
      for _ in [:c.numFields] do
        let .forallE _ dom body .default := ft | none
        fields := fields.push (← sub dom)
        ft := body
    if fields.isEmpty then
      guard (names.size ≥ 2)
      return ⟨"enum", fun x => (names.toList.zipIdx.dropLast).foldr
        (fun (n,i) rest => s!"(if {x} % {names.size} = {i} then {n} else {rest})") names.back!,
        fun x => "(match " ++ x ++ " with " ++ String.intercalate " "
          (names.toList.zipIdx.map fun (n,i) => s!"| {n} => {i}") ++ ")", 2⟩
    -- Do not invent storage + metadata combinations (e.g. a ring buffer
    -- with unrelated capacity and length). Such records remain observable.
    if asInput && fields.size > 1 then
      guard (!fields.any (fun f => ["array","bytes","list","record"].contains f.family))
    let fs := fields.toList.zipIdx
    let field := fun i : Nat => s!"r{fuel}_{i}"
    let pat := String.intercalate " " (fs.map fun (_,i) => field i)
    let digest := fs.foldl (fun z (c,i) => mix z (c.digest (field i))) "1"
    return ⟨"record", fun x => "(" ++ names[0]! ++ " " ++ String.intercalate " "
      (fs.map fun (c,i) => c.input (salt x (i+1))) ++ ")",
      fun x => s!"(match {x} with | {names[0]!} {pat} => {digest})", 5 + fields.size⟩

-- Deterministic callbacks for common searches, folds and ordering arguments.
private def callback (ty : Expr) : Option Codec := do
  let .forallE _ a b _ := ty | none
  guard (a.isConstOf ``Nat)
  let f ←
    if b.isConstOf ``Nat then some "(fun p => p * 2 + 1)"
    else if b.isConstOf ``Bool then some "(fun p => p % 2 == 0)"
    else do
      let .forallE _ a' b' _ := b | none
      guard (a'.isConstOf ``Nat)
      if b'.isConstOf ``Nat then some "(fun p q => (p * 3 + q) % 31)"
      else if b'.isConstOf ``Bool then some "(fun p q => decide (p < q))"
      else if b'.isConstOf ``Ordering then some "(fun p q => compare p q)"
      else none
  return ⟨"callback", fun _ => f, id, 0⟩

private structure Candidate where
  target : String
  source : String
  family : String
  score : Nat
  n : Nat := 30000
  small : Nat := 17
  description : String
  deriving ToJson

private def propose (tab : Table) (mod : String) (c : ConstantInfo) : Except String Candidate := do
  let .defnInfo d := c | throw "not_definition"
  unless d.safety == .safe do throw "unsafe_or_partial"
  let target := d.name.toString false
  unless valid target && target.toName == d.name && !d.name.isInternal && !["main","bench"].contains target &&
    !(target.splitOn ".").any (fun x => x.startsWith "inst" || x.startsWith "match_" ||
      ["ctorIdx","noConfusion","sizeOf","casesOn","recOn"].contains x) do throw "internal"
  unless d.type.approxDepth ≤ 96 do throw "complex_type"
  let mut ty := d.type
  let mut body := d.value
  let mut inputs : Array String := #[]
  let mut count := 0
  let mut score := 0
  let mut family := ""
  let mut maxWeight := 0
  for i in [:9] do
    let .forallE _ dom rest bi := ty | break
    if i == 8 then throw "arity"
    if let .lam _ _ sub _ := body then body := sub
    if dom.isSort && !dom.isProp then
      inputs := inputs.push "Nat"
      ty := rest.instantiate1 (mkConst ``Nat)
    else
      if bi.isInstImplicit then inputs := inputs.push "inferInstance"
      else
        let some a := codec tab true 4 dom <|> callback dom | throw "unsupported_input"
        if a.weight > maxWeight then
          family := a.family
          maxWeight := a.weight
        score := score + a.weight
        inputs := inputs.push (a.input (salt "seed" (count+1)))
        if a.weight > 0 then count := count + 1
      ty := rest
  unless count > 0 do throw "no_data"
  let some out := codec tab false 4 ty | throw "unsupported_output"
  if body.isBVar || body.isProj || (d.value.isLambda && !body.hasLooseBVars) then throw "trivial"
  let call := "@_root_." ++ qname target ++ " " ++ String.intercalate " " inputs.toList
  -- Feedback ties the next argument to the actual return value. Bound
  -- container digests and the accumulator independently of the workload.
  let source := String.intercalate "\n" [
    s!"import {qname mod}", "",
    "def bench (n : Nat) : Nat := Id.run do",
    "  let mut acc : Nat := 17",
    "  for i in [:n] do",
    "    let seed := (acc * 47 + i * 19 + 3) % 65521",
    s!"    let result := {call}",
    s!"    acc := {mix "acc" (out.digest "result")}",
    "  return acc", ""]
  if source.length > 5000 then throw "large_driver"
  -- Prefer substantial bodies and structured inputs to simple predicates,
  -- which often return a constant on independently generated inputs.
  let complexity := min 50 body.approxDepth.toNat
  let penalty := if out.family == "boolean" then 25 else 0
  return {
    target, source, family
    description := s!"{mod} • {target} (varying arguments {count}, {out.family} result)"
    score := score + out.weight + complexity - penalty
  }

def discover (mod : String) (limit : Nat) : IO Json := do
  unless valid mod do throw (IO.userError "invalid module name")
  let f ← findOLean mod.toName
  let files := if ← (f.addExtension "private").pathExists then
    #[f, f.addExtension "server", f.addExtension "private"] else #[f]
  let parts ← readModuleDataParts files
  let some (pub,_) := parts[0]? | throw (IO.userError "no module data")
  let mut tab : Table := {}
  let names := (pub.constants.take 4096).map (·.name)
  for c in pub.constants.take 4096 do tab := tab.insert c.name c
  -- In the module system public defs may look like axioms until the
  -- private part supplies bodies. Never add a name absent from exports.
  for (part,_) in parts do
    for c in part.constants do
      if tab.contains c.name then tab := tab.insert c.name c
  let mut cs : Array Candidate := #[]
  let mut reasons : Std.HashMap String Nat := {}
  for name in names do
    let some c := tab[name]? | continue
    match propose tab mod c with
    | .ok a => cs := cs.push a
    | .error why => reasons := reasons.insert why (reasons.getD why 0 + 1)
  cs := cs.qsort (fun a b => a.score > b.score || (a.score == b.score && a.target < b.target))
  return Json.mkObj [("module", toJson mod), ("scanned", toJson names.size),
    ("truncated", toJson (decide (pub.constants.size > names.size))), ("eligible", toJson cs.size),
    ("candidates", toJson (cs.take limit)), ("reasons", Json.mkObj (reasons.toList.map fun (k,v) => (k,toJson v)))]

end Discover

def main (args : List String) : IO Unit := do
  let (mod, limit) ← match args with
    | [m] => pure (m, 3)
    | [m,n] => pure (m, n.toNat?.getD 0)
    | _ => throw (IO.userError "expected Module.Name [maxCandidates]")
  unless limit > 0 && limit ≤ 8 do throw (IO.userError "maxCandidates must be 1..8")
  initSearchPath (← findSysroot)
  IO.println (← Discover.discover mod limit).compress
