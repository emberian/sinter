/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr

/-! Memoize local pass proposals. A saved proposal carries its equality
    to the pure pass. Cross-function validators still run on the newly
    linked graph, including every user and every runtime edge. -/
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
  private loops : Table LoopOpt.optimizeIfScalar := {}
  private scalar : Table (aeStep true false) := {}
  private vector : Table (aeStep false false) := {}
  private dce : Table Dce.compact := {}
  private spill : Table spillStep := {}

private def aeWith (start : Nat) (m : SinterModule) (pass : SinterFunc → AeChoice) :=
  if m.entryFunc.toNat < start then m else
  let users := (m.funcs.toList.drop start).map pass
  if users.all (·.preferred) || users.all (·.general.get) then
    {m with funcs := (m.funcs.toList.take start ++ users.map (·.image)).toArray}
  else m

private def ae (cache : Store) (start : Nat) (m : SinterModule) (eligible : String → Bool) :
    Store × {n // n = aeFrom start m} :=
  if hs : (m.funcs.size == 1) = true then (cache,⟨aeFrom start m,rfl⟩)
  else if h : AeGraph.modHasNoHiWrite m then
    let (scalar,pass) := memo (aeStep true false) cache.scalar start m eligible
    ({cache with scalar},⟨aeWith start m pass.val, by
      simp only [aeFrom,aeWith,pass.property,h,Bool.eq_false_iff.mpr hs]⟩)
  else
    let (vector,pass) := memo (aeStep false false) cache.vector start m eligible
    ({cache with vector},⟨aeWith start m pass.val, by
      simp only [aeFrom,aeWith,pass.property,Bool.eq_false_iff.mpr h,Bool.eq_false_iff.mpr hs]⟩)

private def mark (profile : Bool) (phase : String) (start : Nat) : IO Nat := do
  if !profile then return 0
  let now ← IO.monoNanosNow
  IO.eprintln s!"PROFILE middle.{phase} {now-start} ns"
  return now

/-- The output is definitionally tied to the ordinary optimizer, including
    the per-function selection of spill candidates. -/
def run (cache : Store) (start : Nat) (m : SinterModule) (eligible : String → Bool)
    (profile := false) : IO (Store × {n // n = checkedMiddleEndFrom start m}) := do
  let t ← IO.monoNanosNow
  let (loops,l) := if m.funcs.toList.all LoopOpt.hiSafe then
      memo LoopOpt.optimizeIfScalar cache.loops start m eligible
    else (cache.loops,⟨LoopOpt.optimizeIfScalar,rfl⟩)
  let first := if m.funcs.toList.all LoopOpt.hiSafe then mapFrom start l.val m else m
  have eq : first = loopFrom start m := by simp only [first,l.property,loopFrom]
  let t ← mark profile "loop" t
  let (cache,mid) := ae cache start first eligible
  let t ← mark profile "ae" t
  let (dce,d) := memo Dce.compact cache.dce start mid.val eligible
  let next := mapFrom start d.val mid.val
  let t ← mark profile "dce" t
  let (spill,s) := memo spillStep cache.spill start next eligible
  let out := mapFrom start s.val next
  let t ← mark profile "spill" t
  return ({cache with loops,dce,spill},⟨out, by
    simp only [out,next,checkedSpillFrom,s.property,d.property,mid.property,eq,checkedMiddleEndFrom]⟩)

end Sinter.Frontend.ResidentMiddle
