-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.NativeJob
import Lean.Environment

/-! A small host interface. The driver can parse import requests before
    loading either the application or the optimizer. -/
set_option autoImplicit false
namespace Sinter.Elab
open Lean System
namespace ObservationAuto

structure Limits where
  definitions : Nat := 512
  attempts : Nat := 96
  cuts : Nat := 16
  blockWidth : Nat := 64
  /-- Calls awakened by a checked conditional residual. All wakeups
      are also charged to the ordinary attempt and cut budgets. -/
  wakeups : Nat := 32
  /-- Compare additional implementations even after an early success. -/
  explore : Bool := false
  /-- Exact strategy names from the trial log. Skipping takes precedence. -/
  skip : List String := []
  /-- Try a local strategy first and keep it if it succeeds. -/
  prefer : Option String := none
  deriving Inhabited

end ObservationAuto
namespace ObservationDriver

structure Config where
  app : Name := .anonymous
  entry : Name := .anonymous
  laws : Array Name := #[]
  out : Option FilePath := none
  report : Option FilePath := none
  planOnly : Bool := false
  brief : Bool := false
  limit : ObservationAuto.Limits := {}
  jobs : Nat := 2
  tune : Array Nat := #[]
  split : Bool := false
  alternatives : Nat := 4
  allowPartial : Bool := false
  allowFfi : Bool := false
  libs : Array String := #[]
  requireChange : Bool := false
  compareNative : Bool := false
  compiler : Option String := none
  backend : Option Sinter.NativeRunner := none

private def decl (s : String) : Except String Name := do
  unless (s.splitOn ".").all (fun p => p.toList.head?.any (fun c => c.isAlpha || c == '_') &&
      p.toList.all (fun c => c.isAlphanum || c == '_' || c.toNat == 39)) do
    throw s!"expected a dotted declaration name, received {s}"
  return s.toName

private def tag (s : String) : Except String String := do
  unless !s.isEmpty && s.utf8ByteSize ≤ 256 && s.toList.all (·.toNat ≥ 32) do
    throw "invalid strategy tag"
  return s

private def arg (c : Config) (key value : String) : Except String Config := do
  let nat : Unit → Except String Nat := fun _ => match value.toNat? with
    | some n => .ok n
    | none => .error s!"expected a natural number after {key}"
  match key with
  | "--entry" => return {c with entry := ← decl value}
  | "--laws" => return {c with laws := c.laws.push (← decl value)}
  | "-o" | "--output" => return {c with out := some value}
  | "--report" => return {c with report := some value}
  | "--sinterc" => return {c with compiler := some value}
  | "--link-lib" => return {c with libs := c.libs.push value}
  | "--skip" => return {c with limit.skip := c.limit.skip ++ [← tag value]}
  | "--prefer" => return {c with limit.prefer := some (← tag value)}
  | "--attempts" => return {c with limit.attempts := ← nat ()}
  | "--wakeups" => return {c with limit.wakeups := ← nat ()}
  | "--block-width" => return {c with limit.blockWidth := ← nat ()}
  | "--alternatives" => return {c with alternatives := ← nat ()}
  | "--jobs" => return {c with jobs := ← nat ()}
  | "--tune" => return {c with tune := c.tune.push (← nat ()), limit.explore := true}
  | _ => throw s!"unknown option {key}"

def parse (args : List String) : Except String Config := do
  let mut c : Config := {}
  let mut pending := none
  for a in args do
    if let some key := pending then
      c ← arg c key a
      pending := none
      continue
    match a with
    | "--explore" => c := {c with limit.explore := true}
    | "--tune-split" => c := {c with split := true}
    | "--require-change" => c := {c with requireChange := true}
    | "--allow-partial" => c := {c with allowPartial := true}
    | "--allow-ffi" => c := {c with allowFfi := true}
    | "--brief" => c := {c with brief := true}
    | "--compare-native" => c := {c with compareNative := true}
    | "--plan-only" => c := {c with planOnly := true}
    | _ =>
      if a.startsWith "-" then
        match a.splitOn "=" with
        | k :: v :: vs => c ← arg c k (String.intercalate "=" (v::vs))
        | _ => pending := some a
      else if c.app.isAnonymous then c := {c with app := ← decl a}
      else throw s!"unexpected argument {a}"
  if let some key := pending then throw s!"missing value after {key}"
  if c.app.isAnonymous || c.entry.isAnonymous then throw "expected MODULE --entry NAME"
  if c.out.isSome == c.planOnly || (c.planOnly && c.report.isNone) then
    throw "choose -o FILE or --plan-only --report FILE"
  if c.jobs == 0 || c.limit.attempts > 4096 || c.limit.wakeups > 4096 ||
      c.alternatives > 8 || c.limit.blockWidth == 1 || c.limit.blockWidth > 64 then
    throw "expected positive jobs, 0–4096 attempts and wakeups, 0–8 alternatives and block width 0 or 2–64"
  if !c.allowFfi && !c.libs.isEmpty then throw "--link-lib requires --allow-ffi"
  if c.compareNative && c.planOnly then throw "--compare-native requires native compilation"
  if !c.tune.isEmpty && (c.planOnly || c.allowFfi || c.tune.size > 16) then
    throw "tuning requires a standalone executable and up to 16 inputs"
  if c.split && c.tune.toList.eraseDups.length < 2 then
    throw "--tune-split requires at least two distinct --tune inputs"
  return c

/-- A fresh CLI invocation owns its environment until process exit. -/
abbrev Host := Environment → Config → Nat → IO Unit

/-- The source host also supplies phase timings and the private build's
    module inventory. -/
abbrev SourceHost := Environment → Config → Nat → Json → IO Unit

def plannerPrefix : Array Import :=
  #[{module := `Init}, {module := `Sinter.Elab.ObservationLibrary}]

def importsFor (app : Name) (laws : Array Name) : Array Import :=
  plannerPrefix ++ (#[app] ++ laws ++ #[`Sinter.Elab.ObservationDriver]).map fun n => {module := n}

def options : Options := ({} : Options).setBool `Elab.async false
  |>.set `maxHeartbeats 1600000 |>.set `maxRecDepth 8192

end ObservationDriver
end Sinter.Elab
