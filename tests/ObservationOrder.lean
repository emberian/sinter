-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationOrder
import Sinter.Perceus.CprUnbox

set_option autoImplicit false
namespace Sinter.Perceus.ObservationOrder.Tests
open Specialize

private def atom : AnfModule := ⟨[{name := "entry",params := [(0,.owned)],body := .ret (.var 0)}],0⟩

-- A pure representation change may be expensive or cheap depending
-- on its continuation. Rename only, so the example exercises the
-- scheduler without needing a particular optimizer heuristic.
private def rename (name : String) (m : AnfModule) : Bundle m :=
  match m with
  | ⟨[d],0⟩ =>
    match h : d.body with
    | .ret (.var 0) =>
      ⟨⟨[{d with name}],0⟩,[],by
        intro xs v
        simp only [evalPureModule, List.getElem?_cons_zero, h]
        apply exists_congr
        intro k
        cases k <;> rfl⟩
    | _ => (root ⟨[d],0⟩).plan
  | other => (root other).plan

private def name (m : AnfModule) := m.funcs[0]!.name

private def passes : Array Pass := #[
  ⟨"expand",fun m => if name m == "entry" then some (rename "wide" m) else none⟩,
  ⟨"fuse",fun m => if name m == "wide" then some (rename "loop" m) else none⟩,
  ⟨"short",fun m => if name m == "entry" then some (rename "short" m) else none⟩]

private def tree := explore atom passes 9
#guard tree.nodes.map (·.order) == #[[],[0],[2],[0,1]] && !tree.truncated
#guard tree.change 0 1 1 == some .enabled && tree.change 0 1 2 == some .lost
#guard tree.change 0 1 0 == none
#guard (explore atom passes 3).change 0 1 1 == none
#guard (List.range 10).all fun n => (explore atom passes n).attempts.size ≤ n
#guard (explore atom passes 0).truncated

private def price (s : String) : ObservationSearch.Cost :=
  {alloc := match s with | "loop" => 0 | "short" => 1 | "wide" => 9 | _ => 4}

#guard (choose tree name price).winner.node.order == [0,1]
#guard (choose (explore atom passes 3) name price).winner.node.order == [2]
#guard (choose tree name (fun _ => {})).winner.node.order == []
#guard (choose tree (fun m => if name m == "loop" then "wide" else name m) price).winner.value == "short"

-- Independent pass histories can converge. Keep both candidates and
-- both reports. Only the completed value and its price can be shared.
private def twins := explore atom #[
  ⟨"a",fun m => some (rename "short" m)⟩,
  ⟨"b",fun m => some (rename "short" m)⟩] 2

#guard Id.run do
  let c := choose twins name price
  let some a := twins.nodes[1]? | return false
  let some b := twins.nodes[2]? | return false
  return twins.nodes.size == 3 && c.winner.node.order == [0] &&
    c.trace.map (·.selected) == [true,false] &&
    (sameInput a.plan.out b.plan.out).isSome

private def saved : Saved name := ⟨atom,name atom,rfl⟩

#guard Id.run do
  let row := atom.funcs[0]!
  let replace := fun d => AnfModule.mk [d] 0
  return (saved.read? sameInput atom).isSome &&
    [replace {row with name := "other"},replace {row with nextFreshId := row.nextFreshId+1},
     replace {row with signature := .scalars [0] true},
     replace {row with body := .ret (.scalar 42)},
     {atom with entryFunc := 1}].all fun a => (saved.read? sameInput a).isNone

-- Heat and incoming counts belong to the new graph. The same unchanged
-- helper can be cold, live once, used twice or called from a cycle.
private def graph (body : AnfExp) : AnfModule :=
  ⟨[{name := "entry", params := [(0,.owned)], body},
    {name := "box", params := [(0,.owned)],body :=
      .letVal 1 (.ctorBox 0 [.var 0]) (.ret (.var 1))}],0⟩

#guard Id.run do
  let cold := graph (.ret (.var 0))
  let once := graph (.tailCall 1 [.var 0])
  let twice := graph (.letVal 1 (.directCall 1 [.var 0]) (.tailCall 1 [.var 1]))
  let hot := graph (.ifScalar (.var 0) (.tailCall 0 [.var 0]) (.tailCall 1 [.var 0]))
  let book := costs cold
  let variants := [cold,once,twice,hot]
  return (variants.map (fun m => (priceWith book m).alloc) == [0,1,2,2]) &&
    variants.all fun a => priceWith book a == footprint a

-- A same-width history entry is only a lookup hint. Reordering and
-- freshening must invalidate the changed slots even if their names
-- and apparent size survive.
#guard Id.run do
  let a := graph (.tailCall 1 [.var 0])
  let b := graph (.letVal 1 (.atom (.var 0)) (.ret (.var 1)))
  let c := graph (.letVal 1 (.ctorBox 0 [.var 0]) (.ret (.var 1)))
  let moved : AnfModule := ⟨a.funcs.reverse,1⟩
  let mut state := sharedPricing.initial
  for x in [atom,a,b,atom,c,moved,a] do
    let (score,next) := sharedPricing.step state x
    unless score.val == footprint x do return false
    state := next
  return (footprint b).alloc == 0 && (footprint c).alloc == 1

-- Compare every candidate price and winner, including ties, under
-- different rankers and a truncated policy.
#guard [ObservationSearch.Policy.speed, .size, {ObservationSearch.Policy.speed with limit := 1}].all fun policy =>
  let finish := fun m => if name m == "wide" then graph (.tailCall 1 [.var 0])
    else graph (.ret (.var 0))
  let ordinary := choose tree finish footprint policy
  let shared := chooseAnf tree finish policy
  let rows := fun (c : Choice atom finish) =>
    c.trace.map fun r => (r.id,r.score,r.cost,r.selected,r.dominatedBy)
  ordinary.winner.node.order == shared.winner.node.order && rows ordinary == rows shared

-- Compose a real forward simulation at the boundary of the search.
example (m : AnfModule) (ps : Array Pass) (n k : Nat) (xs : List PureVal) (v : PureVal)
    (ok : evalPureModule k m xs = some v) :
    ∃ j, evalPureModule j (choose (explore m ps n) (fun a => CprUnbox.run a 512)
      footprint).winner.value xs = some v := by
  let c := choose (explore m ps n) (fun a => CprUnbox.run a 512) footprint
  apply c.transport (R := fun a ys w => ∃ j, evalPureModule j a ys = some w) _ ok
  rintro a ys w ⟨i,h⟩
  exact ⟨i,CprUnbox.run_sound _ _ _ _ _ h⟩

end Sinter.Perceus.ObservationOrder.Tests
