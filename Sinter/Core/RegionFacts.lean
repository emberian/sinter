/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLift
import Sinter.Core.AlgebraicAnalysis
import Sinter.Core.RegionPass

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Sinter.Core
open Sinter.Ir

structure Foot where
  regs : List VReg := []
  memory : Bool := false
  allRegs : Bool := false

def Foot.union (a b : Foot) : Foot :=
  ⟨a.regs ++ b.regs,a.memory || b.memory,a.allRegs || b.allRegs⟩

def Foot.free (a : Foot) (x : VReg) : Bool := !a.allRegs && !a.regs.contains x
def Foot.keeps (a : Foot) (e : Expr) : Bool :=
  e.reads.all a.free && (match e with | .len .. => !a.memory | _ => true)

structure Stable (a : Foot) (s t : ExecState) : Prop where
  size : t.regs.size = s.regs.size
  lo : ∀ x, a.free x → rdReg t.regs x = rdReg s.regs x
  hi : ∀ x, a.free x → rdReg t.regsHi x = rdReg s.regsHi x
  mem : a.memory = false → t.arenas = s.arenas

variable {a b : Foot} {s t u : ExecState}

theorem free_union (a b : Foot) (x : VReg) :
    (a.union b).free x = true ↔ a.free x ∧ b.free x := by
  simp [Foot.union,Foot.free]
  grind

theorem Stable.left (h : Stable a s t) (b : Foot) : Stable (a.union b) s t :=
  ⟨h.size,fun x hx => h.lo x ((free_union ..).mp hx).1,
    fun x hx => h.hi x ((free_union ..).mp hx).1,
    fun hm => h.mem (Bool.or_eq_false_iff.mp hm).1⟩

theorem Stable.right (h : Stable b s t) (a : Foot) : Stable (a.union b) s t :=
  ⟨h.size,fun x hx => h.lo x ((free_union ..).mp hx).2,
    fun x hx => h.hi x ((free_union ..).mp hx).2,
    fun hm => h.mem (Bool.or_eq_false_iff.mp hm).2⟩

theorem Stable.trans (h : Stable a s t) (g : Stable a t u) : Stable a s u :=
  ⟨g.size.trans h.size,fun x hx => (g.lo x hx).trans (h.lo x hx),
    fun x hx => (g.hi x hx).trans (h.hi x hx),fun hm => (g.mem hm).trans (h.mem hm)⟩

theorem Stable.expr (h : Stable a s t) {e : Expr} (he : a.keeps e) :
    e.eval t = e.eval s := by
  cases e <;> simp [Foot.keeps,Expr.reads] at he <;> simp only [Expr.eval]
  case mov => rw [h.lo _ he,h.hi _ he]
  case bin => rw [h.lo _ he.1,h.lo _ he.2]
  case imm => rw [h.lo _ he]
  case cmp => rw [h.lo _ he.1,h.lo _ he.2]
  case mux =>
    rw [h.lo _ he.1]
    split <;> simp [h.lo _ he.2.1,h.lo _ he.2.2,h.hi _ he.2.1,h.hi _ he.2.2]
  case len => rw [h.mem he]

theorem readOther (r : Array UInt64) (v : UInt64) {x d : VReg} (h : x ≠ d) :
    rdReg (wrReg r d v) x = rdReg r x := by
  have ne : d.toNat ≠ x.toNat := fun he => h (UInt16.toNat_inj.mp he.symm)
  unfold wrReg
  split <;> simp [*,rdReg,Array.set!_eq_setIfInBounds,Array.setIfInBounds,Array.getElem_set]

theorem readHiOther (n : Nat) (r : Array UInt64) (v : UInt64) {x d : VReg} (h : x ≠ d) :
    rdReg (wrRegHi n r d v) x = rdReg r x := by
  let pad := if r.size < n then r ++ Array.replicate (n-r.size) 0 else r
  change rdReg (wrReg pad d v) x = _
  rw [readOther _ _ h]
  unfold pad
  split <;> try rfl
  by_cases hx : x.toNat < r.size
  · simp [rdReg,hx,Array.getElem_append_left,show x.toNat < r.size + (n-r.size) by omega]
  · simp [rdReg,hx,Array.getElem_append_right (Nat.le_of_not_gt hx)]

def writes (d : VReg) : Foot := {regs := [d]}
theorem free_write {x d : VReg} : (writes d).free x = true ↔ x ≠ d := by
  simp [Foot.free,writes]

theorem stable_put (s : ExecState) (d : VReg) (v : Value) :
    Stable (writes d) s (put s d v) := by
  refine ⟨wrReg_size ..,fun _ h => readOther _ _ (free_write.mp h),?_,fun _ => rfl⟩
  intro x h
  simp only [put]
  split
  · exact readHiOther _ _ _ (free_write.mp h)
  · rfl

theorem stable_edge (s : ExecState) (e : Edge) :
    Stable {regs := e.params.toList} s (e.bind s) := by
  suffices ∀ (ps : List VReg) (xs ys : List UInt64) (r q : Array UInt64),
      (bindParams r ps xs).size = r.size ∧
      ∀ i, i ∉ ps → rdReg (bindParams r ps xs) i = rdReg r i ∧
        rdReg (bindParamsHi s.regs.size q ps ys) i = rdReg q i by
    obtain ⟨sz,reads⟩ := this e.params.toList (e.args.toList.map (rdReg s.regs))
      (e.args.toList.map (rdReg s.regsHi)) s.regs s.regsHi
    exact ⟨sz,fun i h => (reads i (by simpa [Foot.free] using h)).1,
      fun i h => (reads i (by simpa [Foot.free] using h)).2,fun _ => rfl⟩
  intro ps
  induction ps with
  | nil => intros; simp [bindParams,bindParamsHi]
  | cons d ds ih =>
    intro xs ys r q
    cases xs <;> cases ys <;> simp only [bindParams,bindParamsHi,List.zip_cons_cons,
      List.zip_nil_right,List.foldl_cons,List.foldl_nil,List.mem_cons,not_or]
    all_goals
      constructor
      · first | trivial | rfl | exact (ih _ [] _ q).1.trans (wrReg_size ..)
      intro i hi
      constructor
      · first | trivial | rfl | exact ((ih _ [] _ q).2 i hi.2).1.trans (readOther _ _ hi.1)
      · first | trivial | rfl | exact ((ih [] _ r _).2 i hi.2).2.trans (readHiOther _ _ _ hi.1)

def effectFoot : SinterSlot → Foot
  | .wide _ lo hi .. => {regs := [lo,hi]}
  | .call _ d .. => {regs := [d], memory := true}
  | .observePt .. | .atomicFence .. | .ret .. | .tailCall .. | .trap .. => {}
  | .sliceLoad _ _ d .. | .atomicLoad64 d .. | .fpSimd _ d .. => writes d
  | .sliceStore .. | .atomicStore64 .. | .atomicOr64 .. => {memory := true}
  | .atomicRmw64 _ d .. | .atomicCas64 d .. => {regs := [d], memory := true}
  | _ => {allRegs := true, memory := true}

def atomFoot : Atom → Foot
  | .edge e => {regs := e.params.toList}
  | .set a => writes a.dst

def linearFoot : Linear → Foot
  | .atom a => atomFoot a
  | .append a b | .select _ a b => (linearFoot a).union (linearFoot b)

def footprint : SRegion → Foot
  | .step a => atomFoot a
  | .effect op => effectFoot op
  | .linear c => linearFoot c
  | .seq a b | .join _ a b | .branch _ a b _ => (footprint a).union (footprint b)
  | .switch _ xs d _ => (xs.map fun x => footprint x).toList.foldr Foot.union (footprint d)
  | .loop _ _ _ b _ | .letVal _ b => footprint b
  | .cfg => {}
  | .counted _ => {memory := true}
  | .packed p => (writes p.lo.dst).union (writes p.hi.dst)
termination_by r => sizeOf r

variable {m : SinterModule} {ρ : Cache} {n k : Nat}
theorem atom_stable {atc : Atom} (run : atomRun ρ atc n s = some (k,.next t)) :
    Stable (atomFoot atc) s t := by
  cases n <;> cases atc <;> simp only [atomRun] at run <;> try contradiction
  · split at run <;> cases run
    exact stable_put ..
  · cases run
    exact stable_edge ..

theorem stable_seq {x : Result} {go : Run}
    (l : ∀ {j u}, x = some (j,.next u) → Stable a s u)
    (r : ∀ {j u}, go j u = some (k,.next t) → Stable b u t)
    (h : thenRun x go = some (k,.next t)) : Stable (a.union b) s t := by
  unfold thenRun at h
  split at h
  next he => exact ((l rfl).left _).trans ((r h).right _)
  next hn => exact (hn _ _ h).elim

theorem linear_stable {c : Linear} (run : c.run ρ n s = some (k,.next t)) :
    Stable (linearFoot c) s t := by
  induction c generalizing n s k t with
  | atom => exact atom_stable run
  | append a b ia ib => exact stable_seq (fun h => ia h) (fun h => ib h) run
  | select c a b ia ib =>
    rw [Linear.run_select] at run
    split at run
    · exact (ia run).left _
    · exact (ib run).right _

theorem effect_stable {op : SinterSlot} (run : effectRun m op n s = some (k,.next t)) :
    Stable (effectFoot op) s t := by
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [effectRun] at run
    split at run <;> try contradiction
    next u eq =>
      unfold continueStep at run
      split at run
      next ty d out id off cnt tok =>
        have stack : u.frames = [] ++ frame s d :: s.frames := call_frame eq
        obtain ⟨_,ok⟩ := call_exit stack run
        obtain ⟨v,hv⟩ := ok.lo
        obtain ⟨w,hw⟩ := ok.hi
        simp only [frame] at hv hw
        constructor
        · rw [hv,wrReg_size]
        · intro x h
          rw [hv,readOther _ _ (by simpa [effectFoot,Foot.free] using h)]
        · intro x h
          rw [hw,readHiOther _ _ _ (by simpa [effectFoot,Foot.free] using h)]
        · intro h; contradiction
      split at run
      · simp only [Option.map_eq_some_iff] at run
        obtain ⟨o,ho,h⟩ := run
        cases h
        exact (noNext _ _ _ _ ho).elim
      next tr =>
        cases run
        cases op <;> try contradiction
        all_goals
          simp only [suppliedStep, stepWith] at eq
          repeat first | contradiction | split at eq
          all_goals cases eq
        all_goals
          constructor
          · simp [wrReg_size]
          · intro x hx
            first | rfl | exact readOther _ _ (free_write.mp hx) |
              (simp [effectFoot,Foot.free] at hx; rw [readOther _ _ hx.2,readOther _ _ hx.1]) |
              exact readOther _ _ (by simp [effectFoot,Foot.free] at hx) |
              simp [effectFoot,Foot.free] at hx
          · intro x hx
            first | rfl | exact readHiOther _ _ _ (free_write.mp hx) |
              simp [effectFoot,Foot.free] at hx
          · intro hx; first | rfl | contradiction
    next o hn =>
      cases run; exact (o _ rfl).elim

theorem Stable.foldl {xs : List Foot} (h : Stable a s t) :
    Stable (xs.foldr Foot.union a) s t := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact ih.right _

theorem Stable.foldMem {xs : List Foot} (h : Stable a s t) (ha : a ∈ xs) (d : Foot) :
    Stable (xs.foldr Foot.union d) s t := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl|ht
    · exact h.left _
    · exact (ih ht).right _

theorem stable {r : SRegion} (run : evalRegion m ρ r n s = some (k,.next t)) :
    Stable (footprint r) s t := by
  induction ρ,r using evalRegion.induct generalizing n s k t <;>
    simp only [footprint] <;> simp only [evalRegion] at run
  case case1 => exact atom_stable run
  case case2 => exact effect_stable run
  case case3 => exact linear_stable run
  case case4 ρ a b ia ib => exact stable_seq (fun h => ia h) (fun h => ib h) run
  case case5 ρ c a b os ia ib =>
    split at run
    · exact (ia run).left _
    · exact (ib run).right _
  case case6 ρ i xs d os ix id =>
    simp only [Array.getElem?_map] at run
    cases e : xs[(rdReg s.regs i).toNat]? <;> rw [e] at run
    · exact (id run).foldl
    · obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp e
      have mem := Array.getElem_mem ha
      exact (ix _ mem run).foldMem (by simpa using Array.mem_map.mpr ⟨_,mem,rfl⟩) _
  case case7 ρ i a b ia ib =>
    unfold thenRun at run
    split at run
    next he =>
      split at run
      · exact ((ia he).left _).trans ((ib run).right _)
      · cases run; exact (ia he).left _
    next hn => exact (hn _ _ run).elim
  case case8 ρ i ps xs b os ih =>
    generalize n = j at run -- separate the iteration bound from source fuel
    suffices ∀ l j s, iterate i (evalRegion m ρ b) l j s = some (k,.next t) →
        Stable (footprint b) s t from this _ _ _ run
    intro l
    induction l with
    | zero => simp [iterate]
    | succ l il =>
      intro j s h
      simp only [iterate,thenRun] at h
      split at h
      next he =>
        split at h
        · exact (ih he).trans (il _ _ h)
        · cases h; exact ih he
      next hn => exact (hn _ _ h).elim
  case case9 ρ e b ih => exact ih s run
  case case10 =>
    simp only [Option.map_eq_some_iff] at run
    obtain ⟨o,ho,h⟩ := run
    cases h
    exact (noNext _ _ _ _ ho).elim
  case case11 =>
    unfold Counted.run at run
    split at run <;> cases run
    exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,by simp⟩
  case case12 =>
    unfold Packed.Pair.run at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    split at run <;> cases run
    exact ((stable_put ..).left _).trans ((stable_put ..).right _)

structure Binding where
  e : Expr
  reg : Option VReg
  deriving DecidableEq

def Binding.valid (ρ : Cache) (s : ExecState) (b : Binding) : Prop :=
  b.e.eval s = match b.reg with
    | some r => some (rdReg s.regs r,none)
    | none => ρ b.e

def Binding.kept (a : Foot) (b : Binding) :=
  a.keeps b.e && (b.reg.map a.free).getD true

structure RegionFacts where
  bound : Nat
  available : List Binding := []

def RegionFacts.Holds (g : RegionFacts) (ρ : Cache) (s : ExecState) :=
  g.bound ≤ s.regs.size ∧ ∀ b ∈ g.available, b.valid ρ s

def retain (g : RegionFacts) (a : Foot) : RegionFacts :=
  ⟨g.bound,g.available.filter (Binding.kept a)⟩

variable {g : RegionFacts}
theorem retain_ok (hg : g.Holds ρ s) (h : Stable a s t) : (retain g a).Holds ρ t := by
  refine ⟨by simpa [retain,h.size] using hg.1,?_⟩
  intro v hv
  obtain ⟨mem,he⟩ := List.mem_filter.mp hv
  obtain ⟨ke,kr⟩ := Bool.and_eq_true_iff.mp he
  rw [Binding.valid,h.expr ke,hg.2 v mem]
  cases e : v.reg with
  | none => rfl
  | some r => simp [h.lo r (by simpa [e] using kr)]

def meet (g h : RegionFacts) : RegionFacts :=
  ⟨min g.bound h.bound,g.available.filter fun b => decide (b ∈ h.available)⟩

theorem meet_ok {h : RegionFacts} (ok : g.Holds ρ s ∨ h.Holds ρ s) :
    (meet g h).Holds ρ s := by
  rcases ok with l|r
  · exact ⟨Nat.le_trans (Nat.min_le_left ..) l.1,fun b hb => l.2 b (List.mem_filter.mp hb).1⟩
  · exact ⟨Nat.le_trans (Nat.min_le_right ..) r.1,
      fun b hb => r.2 b (of_decide_eq_true (List.mem_filter.mp hb).2)⟩

theorem readSelf {d : VReg} {r : Array UInt64} (h : d.toNat < r.size) (x : UInt64) :
    rdReg (wrReg r d x) d = x := by
  simp [rdReg,wrReg,h,Array.set!_eq_setIfInBounds,Array.setIfInBounds]

def Expr.numbered : Expr → Bool
  | .bin .. | .imm .. | .cmp .. => true
  | _ => false

theorem low_only {e : Expr} {v : Value} (num : e.numbered)
    (eq : e.eval s = some v) : v.2 = none := by
  cases e <;> try contradiction
  all_goals simp [Expr.eval] at eq <;> grind

/-- Bound the history of register definitions. Keep lexical preheader
bindings for their entire scope, including across long basic blocks. -/
def recent (xs : List Binding) :=
  xs.take 64 ++ (xs.drop 64).filter fun b => b.reg.isNone

theorem mem_recent {b : Binding} {xs : List Binding} (h : b ∈ recent xs) : b ∈ xs := by
  rcases List.mem_append.mp h with l|r
  · exact List.mem_of_mem_take l
  · exact List.mem_of_mem_drop (List.mem_filter.mp r).1

def gen (g : RegionFacts) (a : Assign) : RegionFacts :=
  let old := retain g (writes a.dst)
  match a.src with
  | .compute =>
    if a.expr.numbered && a.dst.toNat < g.bound && (writes a.dst).keeps a.expr then
      {old with available := recent (⟨a.expr,some a.dst⟩ :: old.available)}
    else old
  | _ => old

theorem gen_ok {a : Assign} {v : Value} (hg : g.Holds ρ s)
    (eq : a.value ρ s = some v) : (gen g a).Holds ρ (put s a.dst v) := by
  have st := stable_put s a.dst v
  have keep := retain_ok hg st
  unfold gen
  dsimp only
  split <;> try exact keep
  rename_i src
  split <;> try exact keep
  rename_i test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  refine ⟨keep.1,?_⟩
  intro b hb
  rcases List.mem_cons.mp (mem_recent hb) with rfl|h
  · have ev : a.expr.eval s = some v := by simpa [Assign.value,src] using eq
    simp only [Binding.valid,st.expr test.2,ev]
    simp only [put,readSelf (Nat.lt_of_lt_of_le test.1.2 hg.1),← low_only test.1.1 ev]
  · exact keep.2 b h

/-- Last writer of a parallel copy, including duplicate formal names.
All sources are read from the incoming banks. -/
def origin (d : VReg) : List VReg → List VReg → VReg → VReg
  | p::ps, x::xs, v => origin d ps xs (if d = p then x else v)
  | _, _, v => v

theorem origin_ok (d : VReg) (r : Array UInt64) (ps xs : List VReg)
    (a : Array UInt64) (v : VReg) (hd : d.toNat < a.size) (eq : rdReg a d = rdReg r v) :
    rdReg (bindParams a ps (xs.map (rdReg r))) d = rdReg r (origin d ps xs v) := by
  induction ps generalizing xs a v with
  | nil => simpa [bindParams,origin]
  | cons p ps ih =>
    cases xs with
    | nil => simpa [bindParams,origin]
    | cons x xs =>
      simp only [origin,bindParams,List.map_cons,List.zip_cons_cons,List.foldl_cons]
      apply ih xs (wrReg a p (rdReg r x)) _ (by simpa [wrReg_size])
      split
      · subst p; exact readSelf hd _
      · exact (readOther _ _ (by assumption)).trans eq

/-- Translate each available result through the edge's block parameters.
The two arms may compute an expression in different local registers. -/
def edgeGen (g : RegionFacts) (e : Edge) : RegionFacts :=
  let ps := e.params.toList
  let w : Foot := {regs := ps}
  let old := retain g w
  let fresh := ps.flatMap fun d =>
    if d.toNat < g.bound then
      let x := origin d ps e.args.toList d
      (g.available.filter (fun b => b.reg == some x && w.keeps b.e)).map
        fun b => Binding.mk b.e (some d)
    else []
  {old with available := recent (fresh ++ old.available)}

theorem edgeGen_ok (hg : g.Holds ρ s) (e : Edge) : (edgeGen g e).Holds ρ (e.bind s) := by
  have st := stable_edge s e
  have keep := retain_ok hg st
  refine ⟨keep.1,?_⟩
  intro b hb
  rcases List.mem_append.mp (mem_recent hb) with h|h
  · obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp h
    split at hd <;> try contradiction
    rename_i bound
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hm,eq⟩ := List.mem_filter.mp hv
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    have val := hg.2 v hm
    simp only [Binding.valid,eq.1] at val
    simp only [Binding.valid,st.expr eq.2,val]
    simp only [Edge.bind,
      origin_ok d _ _ _ _ d (Nat.lt_of_lt_of_le bound hg.1) rfl]
  · exact keep.2 b h

def post (g : RegionFacts) : SRegion → RegionFacts
  | .step (.set a) => gen g a
  | .step (.edge e) => edgeGen g e
  | .seq a b => post (post g a) b
  | .branch _ a b _ => meet (post g a) (post g b)
  | .join _ a b => let p := post g a; meet p (post p b)
  | r => retain g (footprint r)

theorem post_ok {r : SRegion} (hg : g.Holds ρ s) (run : evalRegion m ρ r n s = some (k,.next t)) :
    (post g r).Holds ρ t := by
  induction g,r using post.induct generalizing n s k t with
  | case1 g a =>
    cases n <;> simp only [evalRegion,atomRun] at run <;> try contradiction
    split at run <;> cases run
    exact gen_ok hg (by assumption)
  | case2 g e =>
    cases n <;> simp only [evalRegion,atomRun] at run <;> cases run
    exact edgeGen_ok hg e
  | case3 g a b ia ib =>
    simp only [evalRegion,thenRun] at run
    split at run
    next ha => exact ib (ia hg ha) run
    next hn => exact (hn _ _ run).elim
  | case4 g c a b os ia ib =>
    simp only [evalRegion] at run
    split at run
    · exact meet_ok (.inl (ia hg run))
    · exact meet_ok (.inr (ib hg run))
  | case5 g i a b _ ia ib =>
    simp only [evalRegion,thenRun] at run
    split at run
    next ha =>
      split at run
      · exact meet_ok (.inr (ib (ia hg ha) run))
      · cases run; exact meet_ok (.inl (ia hg ha))
    next hn => exact (hn _ _ run).elim
  | case6 => rw [post] <;> first | assumption | exact retain_ok hg (stable run)

def analysis : Analysis RegionFacts where
  Holds := RegionFacts.Holds
  post := post
  invariant g r := retain g (footprint r)
  enter g e := ⟨g.bound,⟨e,none⟩ :: g.available⟩
  post_ok hg run := post_ok hg run
  initial _ hg := ⟨hg.1,fun b hb => hg.2 b (List.mem_filter.mp hb).1⟩
  inductiveStep {m ρ s t n k g r} hg run := by
    have h := retain_ok hg (stable run)
    simpa [retain,List.filter_filter] using h
  enter_ok {g ρ s} e hg := by
    refine ⟨hg.1,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · simp [Binding.valid,Cache.push]
    · rw [Binding.valid]
      cases eq : b.reg with
      | some d => simpa [Binding.valid,eq] using hg.2 b mem
      | none =>
        simp only [Cache.push]
        split
        · subst e; rfl
        · simpa [Binding.valid,eq] using hg.2 b mem

namespace LoopFacts
open AlgebraicAnalysis AlgebraicAnalysis.Guarded

def bank (s : ExecState) : Registers := rdReg s.regs

def rhs : Expr → Term
  | .lit _ w => .lit w
  | .mov _ v => .reg v 0
  | .imm .add64 x n => .reg x (UInt64.ofBitVec (n.toBitVec.signExtend 64)).toNat
  | .cmp .ult false x y => .ult x y
  | _ => .top

def letter (n : Nat) : Action → Guarded.Map
  | .atom (.edge e) => fun d =>
    if d.toNat < n then .reg (origin d e.params.toList e.args.toList d) 0 else .top
  | .effect op => match instruction op with
    | .step (.set a) => fun d =>
      if d = a.dst then (if d.toNat < n then rhs a.expr else .top) else .reg d 0
    | _ => fun d => if (effectFoot op).free d then .reg d 0 else .top
  | _ => forget

theorem edge (e : Edge) : Tracks (letter s.regs.size (.atom (.edge e))) (bank s) (bank (e.bind s)) := by
  intro d
  by_cases h : d.toNat < s.regs.size
  · simpa [letter,bank,h,Edge.bind] using origin_ok d s.regs e.params.toList e.args.toList s.regs d h rfl
  · simp [letter,h]

private theorem rhs_ok {e : Expr} {v : Value} (h : e.eval s = some v) :
    match rhs e with
    | .reg x k => v.1 = bank s x + k.toUInt64
    | .lit w => v.1 = w
    | .ult x y => v.1 = evalCmp .ult false (bank s x) (bank s y)
    | .top => True := by
  cases e <;> try trivial
  case imm op x n => cases op <;> first | trivial | simp [Expr.eval,evalAlu] at h; subst v; simp [rhs,bank]
  case cmp cc w x y => cases cc <;> cases w <;> first | trivial | cases h; rfl
  all_goals simp [Expr.eval,evalAlu] at h; subst v; simp [rhs,bank]

theorem slot {m : SinterModule} {f : SinterFunc} {op : SinterSlot} (cur : Current f m s)
    (nt : transfer op = false) (run : suppliedStep op m s = some (.next t)) :
    Tracks (letter s.regs.size (.effect op)) (bank s) (bank t) ∧ t.regs.size = s.regs.size := by
  have ex : evalRegion m emptyCache (instruction op) 1 s = some (0,.next t) := by
    rw [instruction_eq _ cur,advance,run]
    cases op <;> first | contradiction | rfl
  have st := stable ex
  refine ⟨?_,st.size⟩
  by_cases set : ∃ a, instruction op = .step (.set a)
  · obtain ⟨a,eq⟩ := set
    have src : a.src = .compute := by cases op <;> cases eq <;> rfl
    simp only [eq,evalRegion,atomRun,Assign.value,src] at ex
    cases h : a.expr.eval s with
    | none => simp [h] at ex
    | some v =>
      rw [h] at ex
      cases ex
      intro d
      by_cases same : d = a.dst
      · subst d
        by_cases hd : a.dst.toNat < s.regs.size
        · have ok := rhs_ok h
          cases he : rhs a.expr <;> simp only [letter,eq,↓reduceIte,hd,bank,put,readSelf hd,he] at ok ⊢ <;> exact ok
        · simp [letter,eq,hd]
      · simp [letter,eq,same,bank,put,readOther _ _ same]
  · have eq : instruction op = .effect op := by
      cases op <;> first | rfl | exact (set ⟨_,rfl⟩).elim
    rw [eq,footprint] at st
    intro d
    by_cases h : (effectFoot op).free d
    · simpa [letter,eq,h,bank] using st.lo d h
    · simp [letter,eq,h]

/-- At the header the counter is on an arithmetic progression. The true
    edge also carries the materialized guard, available as the value one. -/
structure Loop where
  size : Nat
  header : UInt16
  body : UInt16
  index : VReg
  limit : VReg
  flag : VReg
  start : Nat
  stride : Nat
  cap : Nat

namespace Loop
variable (l : Loop)

def Head (r : Registers) :=
  (∃ k, (r l.index).toNat = l.start + k*l.stride) ∧ (r l.limit).toNat ≤ l.cap

def Hot (r : Registers) :=
  l.Head r ∧ r l.index < r l.limit ∧ r l.flag = 1

def Entry (j : UInt16) (r : Registers) :=
  (j = l.header → l.Head r) ∧ (j = l.body → l.Hot r)

abbrev A := domain (letter l.size) l.index l.cap
abbrev R := Guarded.paths (letter l.size) l.index l.cap

def Prefix (p : Summary) (x y : Registers) :=
  ∃ r, p = l.A.fold r ∧ l.R.fold r x y

def init := l.A.letter (.atom (.edge ⟨0,0,#[],#[]⟩))

theorem initial (x : Registers) : l.Prefix l.init x x := by
  refine ⟨.step (.edge ⟨0,0,#[],#[]⟩),by rw [KleeneSummary.fold]; rfl,?_⟩
  rw [KleeneSummary.fold]
  intro d
  by_cases h : d.toNat < l.size <;> simp [R,Guarded.paths,letter,h,origin]

variable {l} {x y z : Registers} {p : Summary}

theorem Prefix.tracks (h : l.Prefix p x y) : Tracks p.out x y := by
  obtain ⟨r,rfl,path⟩ := h
  exact (Guarded.sound _ _ _ r path).1

theorem Prefix.slot (h : l.Prefix p x y) {op : SinterSlot}
    (t : Tracks (letter l.size (.effect op)) y z) :
    l.Prefix (l.A.seq p (l.A.letter (.effect op))) x z := by
  obtain ⟨r,rfl,path⟩ := h
  exact ⟨.seq r (.effect op),by rw [KleeneSummary.fold,KleeneSummary.fold],by
    rw [KleeneSummary.fold,KleeneSummary.fold]; exact ⟨y,path,t⟩⟩

theorem Prefix.edge (h : l.Prefix p x y) {e : Edge}
    (t : Tracks (letter l.size (.atom (.edge e))) y z) :
    l.Prefix (l.A.seq p (l.A.letter (.atom (.edge e)))) x z := by
  obtain ⟨r,rfl,path⟩ := h
  exact ⟨.seq r (.step (.edge e)),by rw [KleeneSummary.fold,KleeneSummary.fold],by
    rw [KleeneSummary.fold,KleeneSummary.fold]; exact ⟨y,path,t⟩⟩

theorem Prefix.back (h : l.Prefix p x y) (hot : l.Hot x)
    (step : (l.A.star l.header p).stride = some l.stride)
    (lim : p.out l.limit = .reg l.limit 0) : l.Head y := by
  have same := h.tracks.keep lim
  obtain ⟨r,rfl,path⟩ := h
  let body := SRegion.loop l.header #[] #[] r #[]
  have key : (l.A.fold body).stride = some l.stride := by
    unfold body; rw [KleeneSummary.fold]; exact step
  have run : l.R.fold body x y := by
    unfold body
    rw [KleeneSummary.fold]
    exact ⟨1,.succ (.zero _) ⟨Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hot.2.1) hot.1.2,path⟩⟩
  obtain ⟨_,k,hk⟩ := Guarded.interval _ _ _ key run
  obtain ⟨j,hj⟩ := hot.1.1
  exact ⟨⟨j+k,by rw [hk,hj,Nat.add_mul,Nat.add_assoc]⟩,same.symm ▸ hot.1.2⟩

end Loop
end LoopFacts
end Sinter.Core
