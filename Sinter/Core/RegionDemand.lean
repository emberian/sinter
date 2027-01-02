/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.StructuredRegion

/-! Native region construction consumes preheader requests and linear diamonds.
    This projection ignores the arithmetic of individual assignments while
    retaining the edge shapes consumed by the materializer. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Sinter.Core.RegionDemand
open Sinter.Ir

/-- The exits accepted by a linear diamond. An edge goes directly to the
    destination, a body prepends assignments, and a via arm enters a
    private block before following its body to that destination. -/
inductive End where
  | other
  | set
  | edge (dst : UInt16)
  | body (dst : UInt16)
  | via (dst : UInt16)

def End.thenDo : End → End → End
  | .set, .edge d | .set, .body d => .body d
  | .edge _, .edge d | .edge _, .body d => .via d
  | _, _ => .other

def End.diamond : End → End → Bool
  | .via i, .via j | .via i, .edge j | .edge i, .via j => i == j
  | _, _ => false

/-- The port describes how a parent may use this whole region. The edit
    bit also covers nested candidates when that outer use is impossible. -/
structure View where
  port : End
  edit : Bool

def atom : Atom → View
  | .set _ => ⟨.set,false⟩
  | .edge e => ⟨.edge e.target,false⟩

def sequence (a b : View) : View := ⟨a.port.thenDo b.port, a.edit || b.edit⟩
def branch (a b : View) : View := ⟨.other,a.edit || b.edit || a.port.diamond b.port⟩
def enclose (edit : Bool) : View := ⟨.other,edit⟩

def linear : Linear → View
  | .atom a => atom a
  | .append a b => sequence (linear a) (linear b)
  | .select _ a b => branch (linear a) (linear b)

def view (hoist : Bool) : SRegion → View
  | .step a => atom a
  | .linear c => linear c
  | .seq a b => sequence (view hoist a) (view hoist b)
  | .branch _ a b _ => branch (view hoist a) (view hoist b)
  | .join _ a b => enclose ((view hoist a).edit || (view hoist b).edit)
  | .loop _ _ _ b _ | .letVal _ b => enclose (hoist || (view hoist b).edit)
  | .switch .. | .effect .. | .cfg | .packed .. => enclose false
  | .counted .. => enclose true

open ScopedAeGraph
variable (h : Bool)

private theorem sink_view (a : Assign) (p : Nat) (ps : List Nat) (r : SRegion) :
    view h (sink a p ps r).2 = view h (cons a r) := by
  induction ps,r using sink.induct a p with
  | case1 q qs b r ok _ _ _ ih =>
    simp only [sink,ok,↓reduceIte,cons,view]
    rw [ih]
    rfl
  | case2 q qs b r no => simp only [sink,no,Bool.false_eq_true,↓reduceIte]; rfl
  | case3 => rw [sink] <;> first | rfl | assumption

private theorem append_view (x y : Output) :
    view h (ScopedAeGraph.append x y).frag.code =
      sequence (view h x.frag.code) (view h y.frag.code) := by
  unfold ScopedAeGraph.append
  split
  · rename_i a eq
    rw [eq]
    simp only [sorted,sink_view,cons,view,atom]
  · rename_i e eq; rw [eq]; rfl
  · rename_i op eq; rw [eq]; rfl
  · rfl

private theorem assemble_view (r : SRegion) (x y : Output)
    (hx : view h x.frag.code = view h r) :
    view h (assemble r x y).frag.code =
      sequence (view h r) (view h y.frag.code) := by
  unfold assemble
  split <;> rw [append_view]
  · rfl
  · rw [hx]

private theorem rotate_view (l : UInt16) (ps is os : Array VReg) (es : List Expr)
    (k : SRegion → SRegion) (r : SRegion)
    (hk : ∀ t, (view h (k t)).edit = (view h t).edit) :
    view h (rotate l ps is os es k r) = enclose (h || (view h r).edit) := by
  induction k,r using rotate.induct l es with
  | case1 k a r ok ih =>
    rw [rotate,ite_eq_left ok]
    have eq : ∀ t, (view h (rotateTail l k t)).edit = (view h t).edit := by
      intro t
      simp [rotateTail,view,enclose,atom,hk]
    simp only [cons,view,ih eq]
    rfl
  | case2 k a r no =>
    rw [rotate,ite_eq_right no]
    simp only [view,hk]
    rfl
  | case3 =>
    rw [rotate] <;> first | assumption | rw [view,hk]

private theorem loop_view (l : UInt16) (ps is os : Array VReg) (es bs : List Expr) (r : SRegion) :
    view h (RegionLICM.preheader es (bindLoop l ps is os bs r)) = enclose (h || (view h r).edit) := by
  induction es with
  | nil =>
    simp only [RegionLICM.preheader,List.foldr_nil,bindLoop]
    split
    · exact rotate_view h _ _ _ _ _ _ _ (fun _ => rfl)
    · rfl
  | cons e es ih =>
    unfold RegionLICM.preheader at *
    rw [List.foldr_cons,view,ih]
    cases h <;> rfl

theorem walk_view (g : Scope) (s : PureSea) (p : Permit) (r : SRegion) :
    view h (walk g s p r).frag.code = view h r := by
  induction g,s,p,r using walk.induct <;> rw [walk] <;> try assumption
  case case1 => unfold one; split <;> rfl
  case case2 => rfl
  case case3 g s p a b x ia ib => rw [assemble_backward,assemble_view _ _ _ _ ia,ib]; rfl
  case case4 => simp +zetaDelta only [branchFrag, view, *]
  case case5 => simp +zetaDelta only [opaqueFrag,view, *]
  case case6 => rfl
  case case7 g sea p l ps is b os wr permit ih =>
    simp only [opaqueFrag,loop_view,view]
    exact congrArg (fun v : View => enclose (h || v.edit)) ih
  case case8 => simp only [opaqueFrag,view, *]
  case case9 => rfl

private theorem plan_view {r : SRegion} {p : RegionIfConvert.Plan}
    (ok : RegionIfConvert.plan r = some p) : linear p.code = view h r := by
  induction r using RegionIfConvert.plan.induct generalizing p <;>
    simp only [RegionIfConvert.plan,Option.bind_eq_bind,Option.pure_def,
      Option.bind_eq_some_iff,Option.some.injEq] at ok <;> try contradiction
  case case1 a yes => rw [ite_eq_left yes] at ok; cases ok; rfl
  case case2 a no => rw [ite_eq_right no] at ok; contradiction
  case case3 => subst p; rfl
  case case4 x y ix iy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ok
    simp only [linear,view,ix ha,iy hb]
  case case5 => subst p; rfl

private theorem apply_view (r : SRegion) :
    view h (RegionIfConvert.pass.applyAt () r) = view h r := by
  unfold RegionPass.applyAt
  cases e : RegionIfConvert.pass.rule () r with
  | none => rfl
  | some p =>
    change RegionIfConvert.rule () r = some p at e
    unfold RegionIfConvert.rule at e
    split at e <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨a,ha,b,hb,_,_,rfl⟩ := e
    simp only [Option.getD_some,view,linear,plan_view h ha,plan_view h hb]

theorem convert_view (r : SRegion) :
    view h (RegionIfConvert.pass.visit () r) = view h r := by
  induction r using view.induct <;> rw [RegionPass.visit,apply_view] <;> try rfl
  all_goals simp only [view, trivialAnalysis] at * <;> grind

/-- This second projection only counts nodes inspected by the native collector.
    After if-conversion, a surviving branch is a container, never a diamond. -/
def reads (hoist : Bool) : SRegion → Bool
  | .linear c => (linear c).edit
  | .letVal _ b => hoist || reads hoist b
  | .loop _ _ _ b _ => reads hoist b
  | .seq a b | .branch _ a b _ | .join _ a b => reads hoist a || reads hoist b
  | .counted .. => true
  | _ => false

private theorem read_view (r : SRegion) (no : (view h r).edit = false) :
    reads h r = false := by
  induction r using view.induct <;>
    simp only [view,sequence,branch,enclose,reads,Bool.or_eq_false_iff] at * <;> grind

private theorem read_at (r : SRegion) (inside : Bool) (no : reads h r = false) :
    reads h (Packed.schedule.applyAt inside r) = false := by
  unfold RegionPass.applyAt
  cases e : Packed.schedule.rule inside r with
  | none => exact no
  | some r' =>
    simp only [Packed.schedule] at e
    split at e
    · obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp e
      simp [reads] at no ⊢
      exact no.2.2
    · obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp e
      rfl
    · contradiction
    · contradiction

private theorem read_pack (r : SRegion) (inside : Bool) (no : reads h r = false) :
    reads h (Packed.schedule.visit inside r) = false := by
  induction r using view.induct generalizing inside <;>
    rw [RegionPass.visit] <;> apply read_at <;> simp only [reads,Bool.or_eq_false_iff] at * <;> grind

theorem no_edits (n : Nat) (r : SRegion) (no : (view h r).edit = false) :
    reads h (optimize n r false) = false := by
  unfold optimize
  apply read_pack
  apply read_view
  simp only [Bool.false_eq_true,↓reduceIte,convert_view]
  unfold elaborateRegion
  split
  · exact no
  · rw [walk_view]; exact no

end Sinter.Core.RegionDemand
