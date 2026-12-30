/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr

/-! Each resident result carries an equality to its pure function. A hash
hit requires equality of the entire input, including the argument slab. -/
set_option autoImplicit false

namespace Sinter.Frontend.ResidentMiddle
open Sinter.Ir Sinter.Opt

private structure Saved {α : Type} (pass : SinterFunc → α) where
  input : SinterFunc
  output : α
  valid : output = pass input

private abbrev Table {α : Type} (pass : SinterFunc → α) :=
  Std.HashMap UInt64 (Saved pass)

private def key (f : SinterFunc) := mixHash (hash f.name) (hash f.opsSlab)

private def cached {α : Type} (pass : SinterFunc → α) (table : Table pass)
    (f : SinterFunc) : {x // x = pass f} :=
  if let some row := table[key f]? then
    if h : Dce.exactFuncEq f row.input then
      ⟨row.output, by rw [Dce.exactFuncEq_eq h]; exact row.valid⟩
    else ⟨pass f,rfl⟩
  else ⟨pass f,rfl⟩

private def memo {α : Type} (pass : SinterFunc → α) (old : Table pass)
    (start : Nat) (src : SinterModule) (eligible : String → Bool) :
    Table pass × {g // g = pass} := Id.run do
  let mut table := if old.size > 8192 then {} else old
  for i in [start:src.funcs.size] do
    let f := src.funcs[i]!
    if eligible f.name then
      let result := cached pass old f
      table := table.insert (key f) ⟨f,result.val,result.property⟩
  return (table, ⟨fun f => (cached pass table f).val,
    funext fun f => (cached pass table f).property⟩)

structure Store where
  private regions : Table Sinter.Core.RegionLower.lower := {}
  private dce : Table Dce.published := {}

private def mark (profile : Bool) (phase : String) (start : Nat) : IO Nat := do
  if !profile then return 0
  let now ← IO.monoNanosNow
  IO.eprintln s!"PROFILE middle.{phase} {now-start} ns"
  return now

def run (cache : Store) (start : Nat) (m : SinterModule) (eligible : String → Bool)
    (profile := false) : IO (Store × {n // n = checkedMiddleEndFrom start m}) := do
  let t ← IO.monoNanosNow
  let (regions,r) := memo Sinter.Core.RegionLower.lower cache.regions start m eligible
  let mid := mapFrom start r.val m
  let t ← mark profile "regions" t
  let (dce,d) := memo Dce.published cache.dce start mid eligible
  let out := mapFrom start d.val mid
  let _ ← mark profile "dce" t
  return (⟨regions,dce⟩,⟨out, by
    simp only [out,mid,r.property,d.property]; rfl⟩)

end Sinter.Frontend.ResidentMiddle
