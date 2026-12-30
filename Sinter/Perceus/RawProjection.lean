-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

set_option autoImplicit false
namespace Sinter.Perceus.RawProjection

/-- After RC insertion a raw projection may sit between a retain and
    release of its parent. The only intervening read is the unscanned
    field, whose own retain is inert. No owner release, call or COW
    operation may intervene. Reject shadowing and scanned fields. -/
def cancel (layout : FieldLayout) (e : AnfExp) : AnfExp :=
  match e with
  | .dup a (.letVal x (.projField p i) (.dup y (.drop b k)) rep) =>
    if a == p && a == b && x == y && x != a && layout.rawReads.contains x then
      .letVal x (.projField p i) k rep
    else e
  | _ => e

/-- Wide declarations bypass scalar prefix lowering. Run on the
    elaborated RC tree before choosing either lowering path. -/
private def sweep (layout : FieldLayout) : Nat → AnfExp → AnfExp
  | 0, e => e
  | fuel+1, e =>
    let go := sweep layout fuel
    match cancel layout e with
    | .letVal x r b rep => .letVal x r (go b) rep
    | .dup x b => .dup x (go b)
    | .drop x b => .drop x (go b)
    | .dropReuse x b => .dropReuse x (go b)
    | .reset tok x n ps b => .reset tok x n ps (go b)
    | .ifScalar a l r => .ifScalar a (go l) (go r)
    | .jp j ps l r => .jp j ps (go l) (go r)
    | .cases x arms fb =>
      .cases x (arms.map fun (.mk t sc ps b) => .mk t sc ps (go b)) (fb.map go)
    | last => last

def clean (fuel : Nat) (d : AnfFunDecl) : AnfFunDecl :=
  if d.layout.rawReads.isEmpty then d else { d with body := sweep d.layout fuel d.body }

/-- The live parent keeps its payload and RC across the cancelled pair.
    The RC model represents an unscanned field by a scalar. -/
theorem cancel_live (h : RcHeap) (a n fuel : Nat) (obj : ObjPayload) (w : UInt64)
    (live : h.getCell a = .live (n+1) obj) :
    (do
      let held ← h.dupVal (.ptr a)
      let next ← held.dupVal (.scalar w)
      next.dropVal (fuel+1) (.ptr a)) = .ok h := by
  have ha : a < h.cells.size := by
    by_cases hbad : a < h.cells.size
    · exact hbad
    simp [RcHeap.getCell,hbad] at live
  have read : h.cells[a] = .live (n+1) obj := by simpa [RcHeap.getCell,ha] using live
  have first : h.dupVal (.ptr a) = .ok (h.setCell a (.live (n+2) obj)) := by
    simp [RcHeap.dupVal,live]
  have second : (h.setCell a (.live (n+2) obj)).getCell a = .live (n+2) obj := by
    simp [RcHeap.getCell,RcHeap.setCell,Array.set!,Array.setIfInBounds,ha]
  rw [first]
  change (h.setCell a (.live (n+2) obj)).dropVal (fuel+1) (.ptr a) = .ok h
  rw [RcHeap.dropVal, second]
  simp [RcHeap.setCell,Array.set!,Array.setIfInBounds,ha,← read]

theorem tooth_projection :
    let k := AnfExp.ret (.var 2)
    let e := AnfExp.dup 1 (.letVal 2 (.projField 1 0) (.dup 2 (.drop 1 k)))
    sweep {slots := [(2,.rawWord 64,true)]} 10 e = .letVal 2 (.projField 1 0) k ∧
    cancel {} e = e := by
  exact ⟨rfl,rfl⟩

end Sinter.Perceus.RawProjection
