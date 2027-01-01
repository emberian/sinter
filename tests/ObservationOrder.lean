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
