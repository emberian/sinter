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
  | .packed a => (p.applyAt g (.packed a),if need then post g (.packed a) else g)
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
  | case7 | case8 | case9 | case10 | case11 | case12 => rw [sweep,RegionPass.visit]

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
  case case2 | case10 | case11 | case12 => simp only [evalRegion]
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
namespace LoopFacts.Loop
open AlgebraicAnalysis AlgebraicAnalysis.Guarded

variable (l : Loop)

def next (p : Summary) (op : SinterSlot) := l.A.seq p (l.A.letter (.effect op))

def jump (p : Summary) (e : Edge) := l.A.seq p (l.A.letter (.atom (.edge e)))

def seed (p : Summary) : Bool :=
  ((l.start == 0 && l.stride == 1) ||
    match p.out l.index with | .lit w => w.toNat == l.start | _ => false) &&
  (l.cap == 2^64-1 ||
    match p.out l.limit with | .lit w => w.toNat ≤ l.cap | _ => false)

def permits (j : UInt16) (p : Summary) (taken : Option VReg) (e : Edge) : Bool :=
  let q := l.jump p e
  (e.target != l.header ||
    if j == l.body then
      (l.A.star l.header q).stride == some l.stride && q.out l.limit == .reg l.limit 0
    else l.seed q) &&
  (e.target != l.body ||
    (j == l.header && taken.any (fun c => p.out c == .ult l.index l.limit) &&
     q.out l.index == .reg l.index 0 && q.out l.limit == .reg l.limit 0 &&
     q.out l.flag == .ult l.index l.limit))

def within (p : Summary) (x y : VReg) (signed : Bool) : Bool :=
  p.out x == .reg l.index 0 &&
  ((p.out y == .reg l.limit 0 && (!signed || l.cap < 2^63)) ||
    match p.out y with
    | .lit w => l.cap ≤ w.toNat && (!signed || w.toNat < 2^63)
    | _ => false)

def proves (p : Summary) (cc : CmpCond) (x y : VReg) : Bool :=
  match cc with
  | .ult => l.within p x y false
  | .slt => l.within p x y true
  | .uge => p.out x == .reg l.index 0 &&
    match p.out y with | .lit w => w.toNat ≤ l.start | _ => false
  | _ => false

/-- Reuse the live true edge value. Unlike a literal, this operation
    leaves the high bank untouched even in a callee on malformed input. -/
def replace (j : UInt16) (p : Summary) : SinterSlot → SinterSlot
  | .cmp cc false d x y =>
    if j == l.body && p.out l.flag == .reg l.flag 0 && l.proves p cc x y then
      .aluImm .add64 d l.flag 0
    else .cmp cc false d x y
  | op => op

def taken (j : UInt16) (p : Summary) (c : VReg) :=
  j == l.body && p.out c == .ult l.index l.limit

def term (j : UInt16) (p : Summary) : SinterSlot → SinterSlot
  | .brCond c a b d e f g tok =>
    if l.taken j p c then .br a b d tok else .brCond c a b d e f g tok
  | op => op

variable {l} {p : Summary} {x y z : Registers} {j : UInt16}

theorem seed_ok (tr : Tracks p.out x y) (test : l.seed p) : l.Head y := by
  simp only [seed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at test
  obtain ⟨a,b⟩ := test
  constructor
  · rcases a with ⟨a,b⟩|a
    · exact ⟨(y l.index).toNat,by simp [a,b]⟩
    · split at a <;> try contradiction
      exact ⟨0,by rw [tr.lit (by assumption)]; simpa using a⟩
  · rcases b with b|b
    · have h := (y l.limit).toNat_lt
      rw [b]; omega
    · split at b <;> try contradiction
      rw [tr.lit (by assumption)]; exact of_decide_eq_true b

theorem permits_ok {e : Edge} {c : Option VReg}
    (en : l.Entry j x) (pr : l.Prefix p x y)
    (tr : Tracks (letter l.size (.atom (.edge e))) y z)
    (ok : l.permits j p c e) (yes : ∀ v, c = some v → y v ≠ 0) :
    l.Entry e.target z := by
  have post : l.Prefix (l.jump p e) x z := pr.edge tr
  simp only [permits,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
  obtain ⟨a,b⟩ := ok
  constructor
  · intro eq
    rcases a with bad|a
    · exact (bad eq).elim
    split at a
    · simp only [Bool.and_eq_true,beq_iff_eq] at a
      exact post.back (en.2 (beq_iff_eq.mp (by assumption))) a.1 a.2
    · exact seed_ok post.tracks a
  · intro eq
    rcases b with bad|b
    · exact (bad eq).elim
    simp only [beq_iff_eq] at b
    obtain ⟨⟨⟨⟨jh,cond⟩,hi⟩,hn⟩,hf⟩ := b
    cases c with
    | none => contradiction
    | some v =>
      have nz := yes v rfl
      have hv : p.out v = .ult l.index l.limit := beq_iff_eq.mp cond
      rw [pr.tracks.ult hv] at nz
      have lt : x l.index < x l.limit := by simpa [evalCmp] using nz
      unfold Hot Head
      rw [post.tracks.keep hi,post.tracks.keep hn,post.tracks.ult hf]
      exact ⟨en.1 jh,lt,by simp [evalCmp,lt]⟩

theorem within_ok {a b : VReg} {sgn : Bool} (h : l.Hot x)
    (tr : Tracks p.out x y) (test : l.within p a b sgn) :
    y a < y b ∧ (sgn = true → (y b).toNat < 2^63) := by
  simp only [within,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,beq_iff_eq] at test
  rw [tr.reg test.1]
  rw [show Nat.toUInt64 0 = 0 from rfl,UInt64.add_zero]
  rcases test.2 with ⟨bnd,s⟩|v
  · rw [tr.reg bnd,show Nat.toUInt64 0 = 0 from rfl,UInt64.add_zero]
    exact ⟨h.2.1,fun hs => Nat.lt_of_le_of_lt h.1.2 (s.resolve_left (by simp [hs]))⟩
  · split at v <;> try contradiction
    rename_i w hw
    rw [tr.lit hw]
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at v
    exact ⟨UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h.2.1)
      (Nat.le_trans h.1.2 v.1)),fun hs => v.2.resolve_left (by simp [hs])⟩

private theorem signed {a b : UInt64} (h : a < b) (small : b.toNat < 2^63) :
    evalCmp .slt false a b = 1 := by
  have lt := UInt64.lt_iff_toNat_lt.mp h
  simp [evalCmp,BitVec.slt,BitVec.toInt]
  split <;> split <;> omega

theorem proves_ok {a b : VReg} {cc : CmpCond} (h : l.Hot x)
    (tr : Tracks p.out x y) (test : l.proves p cc a b) :
    evalCmp cc false (y a) (y b) = 1 := by
  unfold proves at test
  split at test <;> try contradiction
  · simp [evalCmp,(within_ok h tr test).1]
  · exact signed (within_ok h tr test).1 ((within_ok h tr test).2 rfl)
  · simp only [Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨hi,hw⟩ := test
    split at hw <;> try contradiction
    rename_i w ew
    obtain ⟨k,hk⟩ := h.1.1
    have le : w ≤ x l.index := UInt64.le_iff_toNat_le.mpr
      (Nat.le_trans (of_decide_eq_true hw) (by omega))
    simp [evalCmp,tr.reg hi,tr.lit ew,le]

theorem taken_ok {c : VReg} (en : l.Entry j x) (pr : l.Prefix p x y)
    (hit : l.taken j p c) : y c ≠ 0 := by
  simp only [taken,Bool.and_eq_true,beq_iff_eq] at hit
  rw [pr.tracks.ult hit.2]
  simp [evalCmp,(en.2 hit.1).2.1]

end LoopFacts.Loop
end Sinter.Core
