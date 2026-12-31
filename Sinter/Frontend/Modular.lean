/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.ModularSpec
import Sinter.Frontend.Specialize

/-! The production pipeline needs the full optimization sequence, including
    ownership inference, ABI legalization and checked native relocation.
    Defer stencil emission until those choices are final. -/
set_option autoImplicit false
namespace Sinter.Core.ModularSpec
open Sinter.Perceus Sinter.Perceus.Specialize
variable {lib : Library}

def directAddress (lib : Library) (w : Key) : Option Address := do
  let d ← lib[w.fn]?
  let p ← project lib d.demand w
  return (← request lib w.fn p.shape).1

/-- The sparse shape routes the probe. Retain the original key and its
    simulation until the production call table has assigned all slots. -/
private def Session.findDirect (s : Session none lib) (d : AnfFunDecl) (w : Key) :
    Option (Direct {} d w) := do
  let row ← s.direct.rows[← directAddress lib w]?
  if h : row.key = w then
    let ⟨e⟩ ← Frontend.UnitLower.sameDecl row.decl d
    return e ▸ h ▸ row.trace
  else none

def Session.resolveDirect (s : Session none lib) : Resolve {} := fun d w =>
  s.findDirect d w <|> traceDirect {} d w

theorem Session.resolveDirect_eq (s : Session none lib) :
    s.resolveDirect = traceDirect {} := by
  funext d w
  unfold resolveDirect
  cases s.findDirect d w with
  | none => rfl
  | some t =>
    have complete : ∀ (x : Option (Worker [] false d w)) (a : {v // x = some v}),
        some a = x.attach := by rintro _ ⟨_,rfl⟩; rfl
    exact complete _ t

structure Stats where
  workers : Nat := 0
  hits : Nat := 0
  routes : Std.HashMap String Address := {}

def Session.publishDirect (s : Session none lib) (rows : List (DirectRow {})) (profile : Bool) :
    DirectBank × Nat := Id.run do
  let mut next := if s.direct.rows.size ≥ 8192 then {} else s.direct.rows
  let mut hits := 0
  for row in rows do
    let some address := directAddress lib row.key | continue
    if profile && (s.findDirect row.decl row.key).isSome then hits := hits + 1
    next := next.insert address row
  return (⟨next,none⟩,hits)

private def sameFuncs : (a b : List AnfFunDecl) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | x::xs, y::ys => do
    let ⟨h⟩ ← Frontend.UnitLower.sameDecl x y
    let ⟨t⟩ ← sameFuncs xs ys
    return ⟨by rw [h,t]⟩
  | _, _ => none

private def ClosedGraph.lookup (g : ClosedGraph) (m : AnfModule) (roots : List Nat) :
    Option {b // build m roots {} = some b} := do
  if hr : g.roots = roots then
    if hi : g.source.entryFunc = m.entryFunc then
      let ⟨hf⟩ ← sameFuncs g.source.funcs m.funcs
      have he : g.source = m := congr (congrArg AnfModule.mk hf) hi
      return he ▸ hr ▸ (⟨g.bundle,g.valid⟩ : {b // build g.source g.roots {} = some b})
    else none
  else none

private def routesFor (lib : Library) {m} (b : Bundle m) : Std.HashMap String Address := Id.run do
  let mut routes : Std.HashMap String Address := {}
  for key in b.keys, d in b.out.funcs do
    let some address := directAddress lib key | continue
    routes := routes.insert d.name address
  return routes

abbrev Optimized (m : AnfModule) (names : Frontend.Specialize.Exports) :=
  {r // r = Frontend.Specialize.optimizeEntries m names}

/-- Validate the closed build against the ordinary multi-export pipeline.
    Failure leaves no partially published rows. -/
private def closed (old : DirectBank) (m : AnfModule) (names : Frontend.Specialize.Exports)
    (profile : Bool) : Option (Optimized m names × DirectBank × Stats) := do
  let l : Limits := {}
  guard (m.funcs.length ≤ l.maxWorkers)
  let src := specConstr (upliftLists m)
  let roots := src.entryFunc :: names.map Prod.snd
  if let some g := old.graph then
    if let some ⟨b,h⟩ := g.lookup src roots then
      let optimized ← Frontend.Specialize.resumeClosed m names l b h
      return (optimized,old,⟨b.keys.length,b.keys.length,g.routes⟩)
  let lib ← prepareLibrary src.funcs.toArray
  let session : Session none lib := {direct := old}
  match eq : buildWith src roots l session.resolveDirect with
  | none => none
  | some (bundle,rows) =>
    guard (!LowerM.modHasApplyN bundle.out && (count bundle.out).pap == 0)
    have hb : build src roots l = some bundle := by
      rw [Session.resolveDirect_eq] at eq
      unfold build
      rw [eq]
      rfl
    let optimized ← Frontend.Specialize.resumeClosed m names l bundle hb
    let (next,hits) := session.publishDirect rows profile
    let routes := routesFor lib bundle
    let graph : ClosedGraph := ⟨src,roots,bundle,hb,routes⟩
    return (optimized,{next with graph := some graph},⟨bundle.keys.length,hits,routes⟩)

def optimize (old : DirectBank) (m : AnfModule) (names : Frontend.Specialize.Exports)
    (profile := false) : Optimized m names × DirectBank × Option Stats :=
  match closed old m names profile with
  | some (r,bank,stats) => (r,bank,some stats)
  | none => (⟨Frontend.Specialize.optimizeEntries m names,rfl⟩,old,none)

end Sinter.Core.ModularSpec
