-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Expr
import Lean.Data.Json

/-!
A local cost signal for alternative bodies of the same definition. Expr
sharing in the metaprogram is not let sharing in the emitted program.
Inspect occurrences, including repeated edges to a single Expr node.
No unfolding, type inference or change to the program or its proof.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSharing
open Lean

structure Report where
  /-- Operation heads newly evaluated inside callbacks without depending
      on their iteration variables. -/
  sunk : Array (Name × Nat) := #[]
  /-- Additional identical strict calls within one lexical region. -/
  duplicated : Array (Name × Nat) := #[]
  /-- Additional array updates followed by a read of the old binding. -/
  retained : Nat := 0
  sharedBefore : Nat := 0
  sharedAfter : Nat := 0
  penalty : Nat := 0
  deriving ToJson, Inhabited

private structure Sites where
  outside : Nat := 0
  invariant : Nat := 0
  copies : Nat := 0
  bound : Bool := false
  deriving Inhabited

private structure Scan where
  fuel : Nat
  ops : NameMap Sites := {}
  seen : Std.HashSet (Nat × Expr) := {}
  retained : Nat := 0
  shared : Nat := 0
  deriving Inhabited

private abbrev M := StateT Scan Option

private def tick : M Unit := do
  let f := (← get).fuel
  guard (f > 0)
  modify fun s => {s with fuel := f-1}

/-- Bit i denotes de Bruijn index i in this scope. -/
private structure Uses where
  reads : Nat := 0
  twice : Nat := 0
  update : Nat := 0
  head : Option Name := none
  deriving Inhabited

private def join (x y : Uses) : Uses :=
  {reads := x.reads ||| y.reads, twice := x.twice ||| y.twice ||| (x.reads &&& y.reads)}

private def close (x : Uses) : Uses := {reads := x.reads >>> 1, twice := x.twice >>> 1}

/-- Position of the repeated callback in the elaborated application.
    Treat unknown higher-order operations as ordinary calls. -/
private def callback (n : Name) : Option Nat :=
  match n with
  | ``ForIn.forIn => some 7
  | ``ForM.forM => some 5
  | ``List.foldlM | ``List.foldrM | ``Array.foldlM | ``Array.foldrM
  | ``List.mapM | ``Array.mapM | ``List.forM => some 4
  | ``List.foldl | ``List.foldr | ``Array.foldl | ``Array.foldr | ``List.map | ``Array.map
  | ``List.mapIdx | ``Array.mapIdx | ``List.ofFn
  | ``List.filterMap | ``Array.ofFn | ``List.any | ``Array.any | ``List.all | ``Array.all => some 2
  | ``List.filter | ``Array.filter | ``Nat.repeat | ``Nat.repeatTR => some 1
  | _ => none

private def traversal (n : Name) : Bool :=
  (callback n).isSome || [``Array.range,``List.range,``Array.replicate,``List.replicate,
    ``List.reverse,``List.toArray,``Array.toList].contains n

private def writesArray (n : Name) : Bool :=
  [``Array.set!,``Array.set,``Array.push,``Array.setIfInBounds,``Array.modify,``Array.swap].contains n

/-- The remaining fuel supplies unique lexical region ids. A callback
    starts a fresh dependency mask. Let-bound values transitively depend
    on the callback parameters read by their RHS. -/
private partial def visit (e : Expr) (scope hot depth : Nat) (cb := false) : M Uses := do
  tick
  guard (depth ≤ 192)
  let next := depth + 1
  match e with
  | .bvar i =>
    guard (i < depth)
    return {reads := 1 <<< i}
  | .mdata _ body => visit body scope hot next cb
  | .proj _ _ body => return join {} (← visit body scope hot next)
  | .lam _ _ body _ =>
    let mask := (hot <<< 1) ||| (if cb then 1 else 0)
    return close (← visit body (← get).fuel mask next cb)
  | .letE _ _ val body _ =>
    let v ← visit val scope hot next
    let mask := (hot <<< 1) ||| (if v.reads &&& hot != 0 then 1 else 0)
    let b ← visit body (← get).fuel mask next
    if v.update &&& (b.reads >>> 1) != 0 then
      modify fun s => {s with retained := s.retained + 1}
    if let some n := v.head then
      let op := (← get).ops.getD n {}
      modify fun s => {s with
        ops := s.ops.insert n {op with bound := true}
        shared := s.shared + (b.twice &&& 1)}
    return join v (close b)
  | .app .. =>
    let mut fn := e
    let mut args := #[]
    let mut fuel := (← get).fuel
    while let .app f a := fn do
      guard (fuel > 0)
      fuel := fuel - 1
      args := args.push a
      fn := f
    modify fun s => {s with fuel}
    let mut uses ← if fn.isConst then pure ({} : Uses) else visit fn scope hot next
    let n := fn.constName?.getD .anonymous
    let loop := callback n
    let branch := n == ``ite || n == ``dite || n == ``cond
    let mut update := 0
    for i in [:args.size] do
      let a := args[args.size - 1 - i]!
      -- Closed arguments (including type and dictionary trees) carry no
      -- reads of this scope. Still inspect callback bodies and let RHSs.
      if !a.hasLooseBVars && !a.isLambda && !a.isLet && !a.isMData then continue
      let fresh := branch && i + 2 ≥ args.size
      let step := loop == some i && (a.isLambda || a.isMData)
      let id := (← get).fuel
      let u ← visit a (if fresh then id else scope) (if step then 0 else hot) next step
      if i == 1 && writesArray n && a.isBVar then update := u.reads
      uses := join uses u
    if n.isAnonymous || uses.reads == 0 then return uses
    let op := (← get).ops.getD n {}
    let key := (scope,e)
    let duplicate := (← get).seen.contains key
    let op := {op with
      outside := op.outside + (if hot == 0 then 1 else 0)
      invariant := op.invariant + (if hot != 0 && uses.reads &&& hot == 0 then 1 else 0)
      copies := op.copies + (if duplicate then 1 else 0)}
    modify fun s => {s with ops := s.ops.insert n op, seen := s.seen.insert key}
    return {uses with head := some n, update}
  | _ => return {}

/-- Compare closed bodies using one shared occurrence budget. A missing
    report means no recommendation. Only increases carry a cost, and lost
    lets alone are free because eliminating their work is often the goal.
    The weights use the existing traversal and project-call score units.
    Counts describe source syntax, not execution frequencies or RC events. -/
def analyze (source target : Expr) (budget : Nat := 4096) : Option Report := do
  guard (!source.hasLooseBVars && !source.hasFVar && !source.hasMVar &&
         !target.hasLooseBVars && !target.hasFVar && !target.hasMVar)
  let (_,a) ← (visit source budget 0 0).run {fuel := budget}
  let (_,b) ← (visit target a.fuel 0 0).run {fuel := a.fuel}
  let retained := b.retained - a.retained
  let mut r : Report := {retained, sharedBefore := a.shared, sharedAfter := b.shared,
                          penalty := 128 * retained}
  for (n,y) in b.ops do
    let x := a.ops.getD n {}
    let cheap := [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HMod.hMod,``HDiv.hDiv,
                   ``Nat.add,``Nat.sub,``Nat.mul,``Nat.div,``Nat.mod].contains n
    let expensive := traversal n || (x.bound && !cheap)
    let moved := y.invariant - x.invariant
    if expensive && x.outside > 0 && moved > 0 then
      r := {r with sunk := r.sunk.push (n,moved), penalty := r.penalty + 128 * moved}
    let copies := y.copies - x.copies
    if copies > 0 && (expensive || [``HMod.hMod,``HDiv.hDiv,``Nat.div,``Nat.mod].contains n) then
      r := {r with
             duplicated := r.duplicated.push (n,copies)
             penalty := r.penalty + (if expensive then 64 else 4) * copies}
  return r

end Sinter.Elab.ObservationSharing
