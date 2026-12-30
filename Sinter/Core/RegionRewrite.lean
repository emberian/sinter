/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionFacts

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sinter.Core
open Sinter.Ir

namespace RegionCSE

def reuse (a : Assign) (b : Binding) : SRegion :=
  .step (.set {a with src := match b.reg with | some r => .low r | none => .saved})

def rule (g : RegionFacts) : SRegion → Option SRegion
  | .step (.set ⟨d,e,.compute⟩) =>
    (g.available.find? (fun b => decide (b.e = e))).map (reuse ⟨d,e,.compute⟩)
  | _ => none

def pass : RegionPass analysis where
  rule := rule
  sound := by
    intro g ρ s r r' hit hg m n
    change g.Holds ρ s at hg
    unfold rule at hit
    split at hit <;> try contradiction
    rename_i d e
    obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    have valid := hg.2 b (List.mem_of_find?_eq_some found)
    have same := List.find?_some found
    have eq : b.e = e := of_decide_eq_true same
    subst e
    unfold Binding.valid at valid
    cases n <;> simp only [reuse,evalRegion,atomRun,Assign.value]
    cases h : b.reg <;> simp only [h] at valid ⊢ <;> simp only [valid]

/-- Fuse the numbering pass with its forward analysis. A long left spine
of joins otherwise runs `post` once per enclosing sibling. The facts
always describe the original region. Skip the final meet when no sibling
will consume it, including for the root. -/
def sweep (p : RegionPass analysis) (g : RegionFacts) (need : Bool) : SRegion → SRegion × RegionFacts
  | .seq a b =>
    let l := sweep p g true a
    let r := sweep p l.2 need b
    (p.applyAt g (.seq l.1 r.1),if need then r.2 else g)
  | .join i a b =>
    let l := sweep p g true a
    let r := sweep p l.2 need b
    (p.applyAt g (.join i l.1 r.1),if need then meet l.2 r.2 else g)
  | .branch c y z os =>
    let l := sweep p g need y
    let r := sweep p g need z
    (p.applyAt g (.branch c l.1 r.1 os),if need then meet l.2 r.2 else g)
  | .switch i xs d os =>
    (p.applyAt g (.switch i (xs.map fun x => (sweep p g false x).1) (sweep p g false d).1 os),
      if need then post g (.switch i xs d os) else g)
  | .loop h ps xs b os =>
    (p.applyAt g (.loop h ps xs (sweep p (analysis.invariant g b) false b).1 os),
      if need then post g (.loop h ps xs b os) else g)
  | .letVal e b =>
    (p.applyAt g (.letVal e (sweep p (analysis.enter g e) false b).1),
      if need then post g (.letVal e b) else g)
  | .step a => (p.applyAt g (.step a),if need then post g (.step a) else g)
  | .linear c => (p.applyAt g (.linear c),if need then post g (.linear c) else g)
  | .effect op => (p.applyAt g (.effect op),if need then post g (.effect op) else g)
  | .cfg => (p.applyAt g .cfg,if need then post g .cfg else g)
  | .counted l => (p.applyAt g (.counted l),if need then post g (.counted l) else g)
termination_by r => sizeOf r

theorem sweep_eq (p : RegionPass analysis) (g : RegionFacts) (need : Bool) (r : SRegion) :
    sweep p g need r = (p.visit g r, if need then post g r else g) := by
  have post_eq : analysis.post = post := rfl
  induction g,need,r using sweep.induct p with
  | case1 g n a b left l r | case2 g n _ a b left l r =>
    dsimp only [left] at r
    rw [sweep,RegionPass.visit]
    dsimp only
    rw [r,l]
    cases n <;> simp only [post_eq,post,↓reduceIte,Bool.false_eq_true]
  | case3 g n _ a b _ l r =>
    rw [sweep,RegionPass.visit]
    dsimp only
    rw [r,l]
    cases n <;> simp only [post,↓reduceIte,Bool.false_eq_true]
  | case4 g n i xs d os arms deflt =>
    have h : (xs.map fun x => (sweep p g false x).1) = xs.map (p.visit g) :=
      Array.map_congr_left (fun x hx => congrArg Prod.fst (arms x hx))
    rw [sweep,RegionPass.visit,h,deflt]
  | case5 _ _ _ _ _ _ _ ih | case6 _ _ _ _ ih =>
    rw [sweep,RegionPass.visit,ih]
  | case7 | case8 | case9 | case10 | case11 => rw [sweep,RegionPass.visit]

end RegionCSE

namespace RegionLICM

/-- A private cache slot is allocated for each distinct invariant
expression. Ignore inner loops, whose preheaders are already in place. -/
def collect : SRegion → List Expr
  | .step (.set ⟨_,e,.compute⟩) => [e]
  | .seq a b | .join _ a b | .branch _ a b _ => collect a ++ collect b
  | .switch _ xs d _ => (xs.map fun x => collect x).toList.flatten ++ collect d
  | _ => []
termination_by r => sizeOf r

/-- Scope introduction must precede substitution. Even an arbitrary
input tree can contain a read of an enclosing preheader temporary. -/
def independent : SRegion → Bool
  | .step (.set ⟨_,_,.saved⟩) | .linear .. => false
  | .seq a b | .join _ a b | .branch _ a b _ => independent a && independent b
  | .switch _ xs d _ => (xs.map fun x => independent x).toList.all id && independent d
  | .loop _ _ _ b _ | .letVal _ b => independent b
  | _ => true
termination_by r => sizeOf r

theorem independent_ok (m : SinterModule) (r : SRegion) (ρ σ : Cache)
    (h : independent r) : evalRegion m ρ r = evalRegion m σ r := by
  induction ρ,r using evalRegion.induct generalizing σ
  case case1 ρ a =>
    funext n s
    cases a with
    | edge => simp only [evalRegion]; cases n <;> rfl
    | set a =>
      rcases a with ⟨d,e,src⟩
      cases src <;> simp only [independent,Bool.false_eq_true] at h <;> try contradiction
      all_goals simp only [evalRegion]; cases n <;> rfl
  case case2 | case10 | case11 => simp only [evalRegion]
  case case3 => simp [independent] at h
  case case4 ρ a b ia ib | case5 ρ _ a b _ ia ib | case7 ρ _ a b ia ib =>
    simp only [independent,Bool.and_eq_true] at h
    simp only [evalRegion,ia σ h.1,ib σ h.2]
  case case6 ρ i xs d os ix id =>
    simp only [independent,Bool.and_eq_true,List.all_eq_true] at h
    funext n s
    simp only [evalRegion,Array.getElem?_map,id σ h.2]
    cases he : xs[(rdReg s.regs i).toNat]? with
    | none => rfl
    | some a =>
      obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp he
      have mem := Array.getElem_mem ha
      have ok := h.1 _ (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨_,mem,rfl⟩))
      simp only [Option.map_some,ix _ mem σ ok]
  case case8 ρ i ps xs b os ih =>
    simp only [independent] at h
    simp only [evalRegion,ih σ h]
  case case9 ρ e b ih =>
    simp only [independent] at h
    funext n s
    simp only [evalRegion,ih s (σ.push e s) h]

def preheader (es : List Expr) (r : SRegion) := es.foldr SRegion.letVal r

theorem preheader_ok (m : SinterModule) (es : List Expr) (r : SRegion)
    (h : independent r) (ρ : Cache) (n : Nat) (s : ExecState) :
    evalRegion m ρ (preheader es r) n s = evalRegion m ρ r n s := by
  induction es generalizing ρ with
  | nil => rfl
  | cons e es ih =>
    change evalRegion m ρ (.letVal e (preheader es r)) n s = _
    simp only [evalRegion,ih,independent_ok m r (ρ.push e s) ρ h]

def candidates (body : SRegion) : List Expr :=
  let w := footprint body
  ((collect body).filter fun e => (e.safe || match e with | .len .. => true | _ => false)
    && w.keeps e).eraseDups

def rule (_ : Unit) : SRegion → Option SRegion
  | .loop i ps xs b os =>
    if independent b then some (preheader (candidates b) (.loop i ps xs b os)) else none
  | _ => none

def pass : RegionPass trivialAnalysis where
  rule := rule
  sound := by
    intro g ρ s r r' hit _ m n
    unfold rule at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    rename_i h
    cases hit
    exact preheader_ok _ _ _ (by simpa [independent] using h) _ _ _

end RegionLICM

namespace RegionIfConvert

/-- A linear plan has one lexical exit. Every leaf is a total operation
or an edge copy. Combining two plans retains this single-exit invariant. -/
structure Plan where
  code : Linear
  target : Option UInt16

def plan : SRegion → Option Plan
  | .step (.set a) =>
    if a.expr.safe then some ⟨.atom (.set a),none⟩ else none
  | .step (.edge e) => some ⟨.atom (.edge e),some e.target⟩
  | .seq x y => do
    let a ← plan x
    let b ← plan y
    return ⟨.append a.code b.code,b.target⟩
  | .linear c => some ⟨c,linearTarget c⟩
  | _ => none
where
  linearTarget : Linear → Option UInt16
    | .atom (.edge e) => some e.target
    | .atom _ => none
    | .append _ b => linearTarget b
    | .select _ a _ => linearTarget a

theorem plan_ok {r : SRegion} {p : Plan} (h : plan r = some p) (m : SinterModule) (ρ : Cache) :
    p.code.run ρ = evalRegion m ρ r := by
  induction r using plan.induct generalizing p <;>
    simp only [plan,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,
      Option.some.injEq] at h <;> try contradiction
  case case1 a ok => rw [ite_eq_left ok] at h; cases h; rw [evalRegion]; rfl
  case case2 a no => rw [ite_eq_right no] at h; contradiction
  case case3 => subst p; rw [evalRegion]; rfl
  case case4 x y ix iy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    funext n s
    simp only [Linear.run_append,evalRegion,ix ha,iy hb]
  case case5 => subst p; rw [evalRegion]

def rule (_ : Unit) : SRegion → Option SRegion
  | .branch c y z _ => do
    let a ← plan y
    let b ← plan z
    guard (a.target == b.target)
    return .linear (.select c a.code b.code)
  | _ => none

def pass : RegionPass trivialAnalysis where
  rule := rule
  sound := by
    intro g ρ s r r' hit _ m n
    unfold rule at hit
    split at hit <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨a,ha,b,hb,_,_,rfl⟩ := hit
    simp only [evalRegion,Linear.run_select,plan_ok ha m ρ,plan_ok hb m ρ]

end RegionIfConvert
end Sinter.Core
