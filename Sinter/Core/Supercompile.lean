-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.RepIso

/-! Online specialization of local control flow. The termination argument
uses Nash-Williams' minimal bad sequence construction, adapted from
Dsig.Compiler.Wqo to ranked binary configurations over machine words.
Empty subtrees embed everywhere. A list of actuals uses a right spine. -/
set_option autoImplicit false
namespace Sinter.Core

namespace Whistle
variable {α β : Type}

def Wqo (R : α → α → Prop) := ∀ f : Nat → α, ∃ i j, i < j ∧ R (f i) (f j)

private def Inc (u : Nat → Nat) := ∀ ⦃i j⦄, i < j → u i < u j

private theorem stream {p : Nat → Prop} (h : ∀ i, ∃ j, i < j ∧ p j) :
    ∃ u, Inc u ∧ ∀ i, p (u i) := by
  let next i := (h i).choose
  let u := Nat.rec (motive := fun _ => Nat) (next 0) (fun _ => next)
  refine ⟨u, ?_, ?_⟩
  · intro i j lt
    induction j with
    | zero => omega
    | succ j ih =>
      have step : u j < u (j+1) := (h (u j)).choose_spec.1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with a|rfl
      · exact Nat.lt_trans (ih a) step
      · exact step
  · intro i
    cases i
    · exact (h 0).choose_spec.2
    · exact (h (u _)).choose_spec.2

private theorem thin (p : Nat → Prop) : (∃ u, Inc u ∧ ∀ i, p (u i)) ∨
    ∃ u, Inc u ∧ ∀ i, ¬p (u i) := by
  classical
  by_cases h : ∀ i, ∃ j, i < j ∧ p j
  · obtain ⟨u,hu,hp⟩ := stream h
    exact .inl ⟨u,hu,hp⟩
  · simp only [Classical.not_forall, not_exists, not_and] at h
    obtain ⟨i,hi⟩ := h
    exact .inr (stream (p := fun j => ¬p j) (fun n => ⟨n+i+1,by omega,hi _ (by omega)⟩))

private theorem splitRow (p : Nat → Prop) :
    ∃ u, Inc u ∧ ∀ i, (p (u i) ↔ p (u 0)) := by
  obtain ⟨_,hu,h⟩ | ⟨_,hu,h⟩ := thin p
  · exact ⟨_,hu,fun i => iff_of_true (h i) (h 0)⟩
  · exact ⟨_,hu,fun i => iff_of_false (h i) (h 0)⟩

/-- Keep a good subsequence for the first coordinate before testing
the second. No transitivity assumption is needed. -/
private theorem subseq {R : α → α → Prop} (w : Wqo R) (f : Nat → α) :
    ∃ u, Inc u ∧ ∀ i j, i < j → R (f (u i)) (f (u j)) := by
  let row (s : Nat → Nat) := splitRow (fun k => R (f (s 0)) (f (s (k+1))))
  let tail (s : Nat → Nat) (k : Nat) := s ((row s).choose k + 1)
  let s : Nat → Nat → Nat := Nat.rec id (fun _ => tail)
  have inc (n) : Inc (s n) := by
    induction n with
    | zero => exact fun _ _ lt => lt
    | succ n ih => exact fun _ _ lt => ih (Nat.succ_lt_succ ((row (s n)).choose_spec.1 lt))
  let color i := R (f (s i 0)) (f (s (i+1) 0))
  have diag (i j) (lt : i < j) (k) :
      s i 0 < s j k ∧ (R (f (s i 0)) (f (s j k)) ↔ color i) := by
    induction j generalizing k with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with a|rfl
      · exact ih a ((row (s j)).choose k + 1)
      · exact ⟨inc i (Nat.zero_lt_succ _), (row (s i)).choose_spec.2 k⟩
  obtain ⟨u,hu,hc⟩ := splitRow color
  obtain ⟨i,j,lt,hij⟩ := w (fun k => f (s (u k) 0))
  have yes := (hc i).mp ((diag _ _ (hu lt) 0).2.mp hij)
  exact ⟨fun k => s (u k) 0, fun _ _ h => (diag _ _ (hu h) 0).1,
    fun a b h => (diag _ _ (hu h) 0).2.mpr ((hc a).mpr yes)⟩

theorem product {R : α → α → Prop} {S : β → β → Prop} (w : Wqo R) (v : Wqo S) :
    Wqo (fun a b : α × β => R a.1 b.1 ∧ S a.2 b.2) := by
  intro f
  obtain ⟨u,hu,hr⟩ := subseq w (fun i => (f i).1)
  obtain ⟨i,j,h,s⟩ := v (fun i => (f (u i)).2)
  exact ⟨_,_,hu h,hr i j h,s⟩

private theorem bounded (n : Nat) (f : Nat → Nat) (h : ∀ i, f i < n) :
    ∃ i j, i < j ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := h 0; omega
  | succ n ih =>
    obtain ⟨u,hu,hc⟩ := splitRow (fun k => f k = n)
    by_cases e : f (u 0) = n
    · exact ⟨_,_,hu (Nat.zero_lt_succ 0),e.trans ((hc 1).mpr e).symm⟩
    · obtain ⟨i,j,lt,r⟩ := ih (fun i => f (u i)) fun i =>
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h _)) (fun a => e ((hc i).mp a))
      exact ⟨_,_,hu lt,r⟩

private def Bad (R : α → α → Prop) (f : Nat → α) := ∀ i j, i < j → ¬ R (f i) (f j)

private theorem minimum (m : α → Nat) (a : α) :
    ∃ b, ∀ x, m b ≤ m x := by
  classical
  induction e : m a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases h : ∃ x, m x < n
    · obtain ⟨x,hx⟩ := h
      exact ih _ hx x rfl
    · exact ⟨a,fun x => e ▸ Nat.le_of_not_lt fun lt => h ⟨x,lt⟩⟩

/-- Choose a least extension at each position. Splicing a sequence
of smaller pieces into its first owner's position must create a pair. -/
private theorem minimalPool {R : α → α → Prop} (m : α → Nat) (child : α → α → Prop)
    (smaller : ∀ x y, child x y → m x < m y)
    (dive : ∀ x y z, R x y → child y z → R x z) (failure : ¬Wqo R) :
    ∃ f, Bad R f ∧ Wqo (fun x y : {x // ∃ i, child x (f i)} => R x.val y.val) := by
  classical
  unfold Wqo at failure
  simp only [Classical.not_forall,not_exists,not_and] at failure
  obtain ⟨b,hb⟩ := failure
  let Seq := {s // Bad R s}
  let Ext (i : Nat) (s : Seq) := {t : Seq // ∀ j, j < i → t.val j = s.val j}
  have pick (i : Nat) (s : Seq) :=
    minimum (fun t : Ext i s => m (t.val.val i)) ⟨s,fun _ _ => rfl⟩
  let rows : Nat → Seq := Nat.rec ⟨b,hb⟩ (fun i s => (pick i s).choose.val)
  let f i := (rows (i+1)).val i
  have fixed (i j) (lt : i < j) : (rows j).val i = f i := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
      · exact ((pick j (rows j)).choose.property i l).trans (ih l)
      · rfl
  have bad : Bad R f := by
    intro i j h
    rw [← fixed i (j+1) (by omega), ← fixed j (j+1) (by omega)]
    exact (rows (j+1)).property i j h
  refine ⟨f,bad,?_⟩
  intro seq
  let owner i := (seq i).property.choose
  obtain ⟨k,hk⟩ := minimum owner 0
  let n := owner k
  let g i := if i < n then f i else (seq (k + (i-n))).val
  apply Classical.byContradiction
  intro avoid
  have hg : Bad R g := by
    intro i j lt r
    by_cases hj : j < n
    · exact bad i j lt (by simpa [g,hj,Nat.lt_trans lt hj] using r)
    by_cases hi : i < n
    · simp only [g,ite_eq_left hi,ite_eq_right hj] at r
      exact bad i _ (Nat.lt_of_lt_of_le hi (hk _))
        (dive _ _ _ r (seq _).property.choose_spec)
    · exact avoid ⟨k+(i-n),k+(j-n),by omega,by simpa [g,hi,hj] using r⟩
  have le : m (f n) ≤ m (g n) := (pick n (rows n)).choose_spec
    ⟨⟨g,hg⟩,fun i hi => by simp only [g,ite_eq_left hi,fixed i n hi]⟩
  have lt : m (seq k).val < m (f n) := smaller _ _ (seq k).property.choose_spec
  exact (Nat.not_le_of_lt lt) (by simpa [g] using le)

/-- Higman's subsequence relation for variadic arguments. The executable
whistle below encodes spines as ranked trees to cache their summaries. -/
inductive Subword (R : α → α → Prop) : List α → List α → Prop
  | nil {ys} : Subword R [] ys
  | skip {xs y ys} : Subword R xs ys → Subword R xs (y :: ys)
  | pair {x y xs ys} : R x y → Subword R xs ys → Subword R (x :: xs) (y :: ys)

theorem higman {R : α → α → Prop} (w : Wqo R) : Wqo (Subword R) := by
  classical
  apply Classical.byContradiction
  intro fail
  obtain ⟨f,bad,pool⟩ := minimalPool List.length (fun xs ys => ∃ a, ys = a :: xs)
    (by rintro xs ys ⟨_,rfl⟩; simp)
    (by rintro xs ys zs h ⟨_,rfl⟩; exact .skip h) fail
  have nonempty (i) : ∃ a t, f i = a :: t := by
    cases h : f i with
    | nil => exact False.elim (bad i (i+1) (by omega) (by rw [h]; exact .nil))
    | cons => exact ⟨_,_,rfl⟩
  let hd i := (nonempty i).choose
  let tl i := (nonempty i).choose_spec.choose
  have shape (i) : f i = hd i :: tl i := (nonempty i).choose_spec.choose_spec
  obtain ⟨i,j,lt,heads,tails⟩ := product w pool fun i => (hd i,⟨tl i,i,_,shape i⟩)
  apply bad i j lt
  rw [shape,shape]
  exact .pair heads tails

inductive Tree where
  | tip
  | node (op : UInt64) (l r : Tree)
  deriving Inhabited, Repr

def homeoEmbed (a : Tree) : Tree → Bool
  | .tip => match a with | .tip => true | _ => false
  | .node op l r =>
    match a with
    | .tip => true
    | .node p x y => (p == op && homeoEmbed x l && homeoEmbed y r) ||
        homeoEmbed a l || homeoEmbed a r

private def child (x : Tree) : Tree → Prop
  | .tip => False
  | .node _ l r => x = l ∨ x = r

theorem homeoEmbed_wqo : Wqo (fun a b => homeoEmbed a b = true) := by
  classical
  apply Classical.byContradiction
  intro fail
  obtain ⟨f,bad,wp⟩ := minimalPool sizeOf child (by
    intro x y h
    cases y with
    | tip => contradiction
    | node => rcases h with rfl|rfl <;> simp <;> omega) (by
    intro x y z rel h
    cases z with
    | tip => contradiction
    | node => rcases h with rfl|rfl <;> cases x <;> simp [homeoEmbed,rel]) fail
  have node (i) : ∃ op l r, f i = .node op l r := by
    cases h : f i with
    | tip => exact False.elim (bad i (i+1) (by omega) (by rw [h]; cases f (i+1) <;> rfl))
    | node => exact ⟨_,_,_,rfl⟩
  let op i := (node i).choose
  let l i := (node i).choose_spec.choose
  let r i := (node i).choose_spec.choose_spec.choose
  have shape (i) : f i = .node (op i) (l i) (r i) :=
    (node i).choose_spec.choose_spec.choose_spec
  have labels : Wqo (fun x y : UInt64 => x = y) := by
    intro seq
    obtain ⟨i,j,h,e⟩ := bounded _ (fun i => (seq i).toNat) (fun i => (seq i).toNat_lt)
    exact ⟨i,j,h,UInt64.toNat_inj.mp e⟩
  obtain ⟨i,j,h,eq,hl,hr⟩ := product labels (product wp wp) fun i =>
    (op i, ⟨l i,i,by rw [shape]; exact Or.inl rfl⟩, ⟨r i,i,by rw [shape]; exact Or.inr rfl⟩)
  apply bad i j h
  rw [shape,shape]
  exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr
    (.inl (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr eq,hl⟩,hr⟩))))

def BadExt (R : α → α → Prop) (ys xs : List α) :=
  ∃ x, ys = x :: xs ∧ ∀ y ∈ xs, ¬ R y x

theorem badExt_wf {R : α → α → Prop} (w : Wqo R) : WellFounded (BadExt R) := by
  classical
  constructor
  intro start
  apply Classical.byContradiction
  intro h
  let St := {xs // ¬Acc (BadExt R) xs}
  have step (s : St) : ∃ x, ¬Acc (BadExt R) (x :: s.val) ∧ ∀ y ∈ s.val, ¬ R y x := by
    apply Classical.byContradiction
    intro stop
    apply s.property
    constructor
    rintro _ ⟨x,rfl,hx⟩
    exact Classical.byContradiction fun hh => stop ⟨x,hh,hx⟩
  let xs : Nat → St := Nat.rec ⟨start,h⟩ (fun _ s => ⟨(step s).choose :: s.val,(step s).choose_spec.1⟩)
  let x i := (step (xs i)).choose
  obtain ⟨i,j,lt,rel⟩ := w x
  apply (step (xs j)).choose_spec.2 (x i) _ rel
  clear rel
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
    · exact .tail _ (ih l)
    · exact .head _

end Whistle

/-- The word is the cache. Depth and node count saturate, never wrap. -/
structure CamSummary64 where
  word : UInt64
  deriving Inhabited, Repr

namespace CamSummary64
def pack (depth nodes : Nat) (mask : UInt32) : CamSummary64 :=
  ⟨(min depth 65535).toUInt64 + (min nodes 65535).toUInt64 * 65536 + mask.toUInt64 * 4294967296⟩

@[inline] def depth16 (s : CamSummary64) := s.word.toUInt16
@[inline] def nodeCount16 (s : CamSummary64) := (s.word >>> 16).toUInt16
@[inline] def opBitmask32 (s : CamSummary64) := (s.word >>> 32).toUInt32

@[inline] def possible (a b : CamSummary64) : Bool :=
  (a.opBitmask32 ||| b.opBitmask32) == b.opBitmask32 &&
  a.depth16 ≤ b.depth16 && a.nodeCount16 ≤ b.nodeCount16

theorem unpack (d n : Nat) (m : UInt32) :
    (pack d n m).depth16.toNat = min d 65535 ∧
    (pack d n m).nodeCount16.toNat = min n 65535 ∧
    (pack d n m).opBitmask32 = m := by
  have hm : m.toNat < 4294967296 := m.toNat_lt
  suffices (pack d n m).word.toNat = min d 65535 + min n 65535 * 65536 + m.toNat * 4294967296 by
    simp only [depth16,nodeCount16,opBitmask32,UInt64.toNat_toUInt16,
      ← UInt32.toNat_inj,UInt64.toNat_toUInt32,UInt64.toNat_shiftRight,this,Nat.shiftRight_eq_div_pow]
    change _ ∧ (_ / 65536) % 65536 = _ ∧ (_ / 4294967296) % 4294967296 = _
    omega
  simp only [pack,UInt64.toNat_add,UInt64.toNat_mul,UInt32.toNat_toUInt64,
    Nat.toUInt64_eq,UInt64.toNat_ofNat',show (65536 : UInt64).toNat = 65536 by rfl,
    show (4294967296 : UInt64).toNat = 4294967296 by rfl]
  omega
end CamSummary64

namespace Whistle

structure Stats where
  depth : Nat
  nodes : Nat
  mask : UInt32

def stats : Tree → Stats
  | .tip => ⟨0,0,0⟩
  | .node p x y =>
    let a := stats x
    let b := stats y
    ⟨max a.depth b.depth + 1, a.nodes + b.nodes + 1,
      a.mask ||| b.mask ||| (1 <<< p.toUInt32)⟩

def Stats.sub (a b : Stats) := a.depth ≤ b.depth ∧ a.nodes ≤ b.nodes ∧ a.mask ||| b.mask = b.mask

private theorem mono {x y : Tree} (h : homeoEmbed x y = true) : (stats x).sub (stats y) := by
  induction y generalizing x with
  | tip => cases x <;> simp_all [homeoEmbed,Stats.sub,stats]
  | node p l r ihl ihr =>
    cases x with
    | tip => simp [Stats.sub,stats]
    | node q a b =>
      simp only [homeoEmbed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
      rcases h with ((⟨⟨rfl,ha⟩,hb⟩|hl)|hr)
      · obtain ⟨d,n,u⟩ := ihl ha
        obtain ⟨e,k,v⟩ := ihr hb
        simp only [Stats.sub,stats]
        refine ⟨by omega,by omega,?_⟩
        generalize (1 : UInt32) <<< q.toUInt32 = t
        rw [show (stats a).mask ||| (stats b).mask ||| t ||| ((stats l).mask ||| (stats r).mask ||| t) =
          ((stats a).mask ||| (stats l).mask) ||| ((stats b).mask ||| (stats r).mask) ||| (t ||| t)
          by ac_rfl, u,v,UInt32.or_self]
      · obtain ⟨d,n,u⟩ := ihl hl
        unfold Stats.sub
        rw [stats.eq_2 p l r]
        exact ⟨by dsimp; omega,by dsimp; omega,by dsimp only; rw [← UInt32.or_assoc,← UInt32.or_assoc,u]⟩
      · obtain ⟨d,n,u⟩ := ihr hr
        unfold Stats.sub
        rw [stats.eq_2 p l r]
        exact ⟨by dsimp; omega,by dsimp; omega,by
          dsimp only
          rw [UInt32.or_comm (stats l).mask,← UInt32.or_assoc,← UInt32.or_assoc,u]⟩

def summary (t : Tree) : CamSummary64 :=
  let s := stats t
  .pack s.depth s.nodes s.mask

theorem filter_complete {x y : Tree} (h : homeoEmbed x y = true) :
    (summary x).possible (summary y) = true := by
  obtain ⟨d,n,m⟩ := mono h
  unfold summary CamSummary64.possible
  have a := CamSummary64.unpack (stats x).depth (stats x).nodes (stats x).mask
  have b := CamSummary64.unpack (stats y).depth (stats y).nodes (stats y).mask
  simp only [a.2.2,b.2.2,m,beq_self_eq_true,Bool.true_and,Bool.and_eq_true,
    decide_eq_true_eq,UInt16.le_iff_toNat_le,a.1,b.1,a.2.1,b.2.1]
  omega

end Whistle

open Perceus Perceus.CallArity
namespace Supercompile
open Whistle

def value (Γ : FactCtx) : AnfAtom → Option UInt64
  | .scalar u => some u
  | .var x => match Γ.lookup x with | some (.knownScalar u) => some u | _ => none

theorem value_ok {Γ : FactCtx} {ρ : PureEnv} (h : Γ.Holds ρ) {a : AnfAtom} {u : UInt64}
    (e : value Γ a = some u) : evalPureAtom ρ a = some (.scalar u) := by
  cases a with
  | scalar => cases e; rfl
  | var x =>
    simp only [value] at e
    split at e <;> try contradiction
    next _ he =>
      obtain ⟨_,hx,rfl⟩ := (h _ _ he).1
      cases e; exact hx

def foldPrim (Γ : FactCtx) (op : AnfPrimOp) (a b : AnfAtom) :
    Option (Pass.RhsEdit Γ (.prim op a b)) :=
  if (match op with | .fp _ => true | _ => false) then none else
  match ha : value Γ a, hb : value Γ b with
  | some u,some v => some ⟨.atom (.scalar (evalAnfPrim op u v)),by
      intro ds ρ h
      funext i; cases i <;> simp [R,evalPureRhs,value_ok h ha,value_ok h hb,evalPureAtom.eq_2]⟩
  | _,_ => none

def pap : Pass.Rule
  | Γ, .letVal y (.applyN (.var x) as) b rep =>
    match h : Γ.lookup x with
    | some (.knownPap f ar cap) =>
      if len : cap.toList.length + as.length = ar then
        some ⟨.letVal y (.directCall f (cap.toList ++ as)) b rep,by
          intro ds ρ js hg n
          obtain ⟨_,hx,cs,hc,rfl⟩ := (hg _ _ h).1
          rw [eLet,eLet]
          apply Rel.both
          apply Rel.seq
          · rw [rApply,rDirect,eTail,evalPureAtom,hx]
            cases hv : evalPureAtoms ρ as with
            | none => rw [appendNone hv]; exact (Rel.const _ _).both
            | some vs =>
              rw [evalAppend hc hv]
              simp only [Option.elim,exactCall ds f ar cs vs (by
                rw [List.length_append,← evalLength hc,← evalLength hv,len])]
              exact ((self ds n).2.1 _ _).both.left
          · intro; exact (self ds n).1 _ _ _⟩
      else none
    | _ => none
  | _,_ => none

def select : Pass.Rule
  | Γ, .letVal y (.projField x i) b rep =>
    match he : Γ.lookup x with
    | some (.knownCtor t fs) =>
      match hi : fs.toList[i]? with
      | some a => some (Pass.replace (rep := rep) (r := .projField x i) ⟨.atom a,by
          intro ds ρ h
          obtain ⟨_,hx,vs,hv,rfl⟩ := (h _ _ he).1
          funext n; cases n <;> simp [R,evalPureRhs,hx,Pass.project hv hi]⟩ y b)
      | none => none
    | _ => none
  | Γ, .ifScalar (.var x) t f =>
    match he : Γ.lookup x with
    | some (.knownScalar v) => some ⟨if v != 0 then t else f,by
        intro ds ρ js h n
        obtain ⟨_,hx,rfl⟩ := (h _ _ he).1
        rw [eIf,evalPureAtom,hx]; exact (Pass.refl _ _ _ _ n).left⟩
    | some .nonZero => some ⟨t,by
        intro ds ρ js h n
        obtain ⟨_,hx,u,rfl,hu⟩ := (h _ _ he).1
        simp only [eIf,evalPureAtom,hx,bne_iff_ne.mpr hu,ite_true]
        exact (Pass.refl _ _ _ _ n).left⟩
    | _ => none
  | Γ, .ifScalar (.scalar v) t f =>
    some ⟨if v != 0 then t else f,by
      intro ds ρ js _ n; rw [eIf,evalPureAtom]; exact (Pass.refl _ _ _ _ n).left⟩
  | Γ, .cases x as fb =>
    match he : Γ.lookup x with
    | some (.knownCtor t fs) =>
      match ha : UnboxContify.selectArm t fs.toList.length as with
      | some (ps,b) =>
        if hp : ps.length = fs.toList.length ∧ ∀ y ∈ ps, y ∉ fv fs.toList then
          some ⟨Pass.copies Γ.layout ps fs.toList b,by
            intro ds ρ js h n
            obtain ⟨_,hx,vs,hv,rfl⟩ := (h _ _ he).1
            rw [evalLength hv] at ha
            rw [Pass.selected hx ha]; exact (Pass.copies_ok Γ.layout hp.1 hp.2 hv n).left⟩
        else none
      | none => (match fb with
        | none => none
        | some b => some ⟨b,by
          intro ds ρ js h n
          obtain ⟨_,hx,vs,hv,rfl⟩ := (h _ _ he).1
          rw [evalLength hv] at ha
          simp only [eCases,hx,Option.elim,branches,UnboxContify.select_ok,ha,Option.map_none]
          exact (Pass.refl _ _ _ _ n).left⟩)
    | some (.knownScalar u) =>
      match ha : SpecConstr.scalarArm u as with
      | some b => some ⟨b,by
          intro ds ρ js h n
          obtain ⟨_,hx,rfl⟩ := (h _ _ he).1
          simp only [eCases,hx,Option.elim,branches,SpecConstr.scalar_ok,ha,Option.map_some]
          exact (Pass.refl _ _ _ _ n).left⟩
      | none => (match fb with
        | none => none
        | some b => some ⟨b,by
          intro ds ρ js h n
          obtain ⟨_,hx,rfl⟩ := (h _ _ he).1
          simp only [eCases,hx,Option.elim,branches,SpecConstr.scalar_ok,ha,Option.map_none]
          exact (Pass.refl _ _ _ _ n).left⟩)
    | _ => none
  | _, _ => none

def simplify : Pass.Rule
  | Γ,.letVal y (.prim op a b) e rep => (foldPrim Γ op a b).map (fun r => Pass.replace (rep := rep) r y e)
  | Γ,e => select Γ e <|> pap Γ e

/-- Record the environment closed over by the original join. The captured
names cannot be rebound on a path where we inline a jump. -/
structure Frame where
  j : Nat
  ps : Vars
  body : AnfExp
  code : Piece flat [] 0 body
  closed : code.info.exits = []

namespace Frame
variable {f : Frame} {ρ σ : PureEnv} {js : Stack} {Γ : FactCtx}

def protect (f : Frame) := minus f.code.info.free f.ps

def Installed (f : Frame) (ρ : PureEnv) (js : Stack) :=
  ∃ σ, findJ js f.j = some ⟨f.j,f.ps,σ,f.body⟩ ∧ Agree f.protect σ ρ

theorem Installed.extend (h : f.Installed ρ js) {ps : Vars}
    (safe : ∀ y ∈ ps, y ∉ f.protect) (vs : List PureVal) : f.Installed (ρ.bindMany ps vs) js := by
  obtain ⟨τ,hit,a⟩ := h
  refine ⟨τ,hit,fun y hy => ?_⟩
  rw [outside _ _ _ _ (fun hp => safe y hp hy),a y hy]

abbrev Result (f : Frame) (Γ : FactCtx) (e : AnfExp) :=
  {out : AnfExp // ∀ {ds ρ js}, Γ.Holds ρ → f.Installed ρ js →
    Same (E ds ρ js e) (E ds ρ js out)}

abbrev Driver (f : Frame) := ∀ Γ e, Result f Γ e

def keep (f : Frame) (Γ : FactCtx) (e : AnfExp) : Result f Γ e :=
  ⟨e,fun _ _ => Pass.refl _ _ _ _⟩

def unfoldJump (f : Frame) (Γ : FactCtx) (as : List AnfAtom)
    (len : f.ps.length = as.length) (fresh : Pass.sequential f.ps as = true)
    (total : (fv as).all (fun x => (Γ.lookup x).isSome) = true) :
    Result f Γ (.jmp f.j as) :=
  ⟨Pass.copies Γ.layout f.ps as f.code.out,by
    intro ds ρ js h installed n
    obtain ⟨σ,hj,ha⟩ := installed
    obtain ⟨vs,hv,hl⟩ := available (as := as) (Pass.bound h total) (fun _ h => h)
    have len' := len.trans hl
    have body : Same (E ds (σ.bindMany f.ps vs) js f.body)
        (E ds (ρ.bindMany f.ps vs) js f.code.out) := by
      intro k
      apply f.code.ok trivial (by simp [Bound])
      refine ⟨ha.more len',fun i _ ws => (stableJ ds k js i ws).both,?_⟩
      rw [f.closed]; trivial
    simp only [eJmp,hv,Option.elim,J,hj,len',beq_self_eq_true,ite_true]
    exact (body.trans (Pass.sequential_ok Γ.layout len fresh hv) n).left⟩

structure Arms (f : Frame) (Γ : FactCtx) (x : Nat) (as : List AnfAlt) (d : Option AnfExp) where
  alts : List AnfAlt
  other : Option AnfExp
  ok : ∀ {ds ρ js v}, Γ.Holds ρ → f.Installed ρ js → ρ.lookup? x = some v →
    Same (branches ds ρ js v as d) (branches ds ρ js v alts other)

def mapArms (f : Frame) (go : Driver f) (Γ : FactCtx) (x : Nat) :
    ∀ as d, Arms f Γ x as d
  | [],none => ⟨[],none,by intro _ _ _ _ _ _ _ n; exact Rel.const _ _⟩
  | [],some b =>
    let t := go Γ b
    ⟨[],some t.val,by intro _ _ _ _ h hj _; exact t.property h hj⟩
  | .mk t sc ps b :: as,d =>
    if safe : ∀ y ∈ ps, y ∉ f.protect then
      let u := go (Γ.arm x t sc ps) b
      let r := mapArms f go Γ x as d
      ⟨.mk t sc ps u.val :: r.alts,r.other,by
        intro ds ρ js v h hj hv
        have rest := r.ok (ds := ds) h hj hv
        unfold branches at rest ⊢
        cases sc <;> cases v <;> simp only [findMatchingPureAlt] <;> try exact rest
        · rename_i tag vs
          by_cases htest : (tag == t && ps.length == vs.length) = true
          · simp only [htest,ite_true]
            obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp htest
            cases eq_of_beq ht
            exact u.property (h.arm hv (eq_of_beq hl)) (hj.extend safe _)
          · simp only [htest]; exact rest
        · rename_i n
          by_cases htest : (n == t.toUInt64 && ps.isEmpty) = true
          · simp only [htest,ite_true]
            obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp htest
            cases List.isEmpty_iff.mp hl
            rw [eq_of_beq ht] at hv
            exact u.property (h.recorded (f := .knownScalar t.toUInt64) hv rfl) hj
          · simp only [htest]; exact rest⟩
    else ⟨.mk t sc ps b :: as,d,by
      intro ds ρ js v _ _ _ n
      unfold branches
      split
      · exact (self ds n).1 _ _ _
      · exact Rel.option _ ((self ds n).1 ρ js)⟩

/-- Depth is the size of this finite piece of syntax. Only the edge
callback may revisit the header. Nested joins get their own histories. -/
def region (f : Frame) (edge : ∀ Γ as, Result f Γ (.jmp f.j as)) : Nat → Driver f
  | 0 => f.keep
  | k+1 => fun Γ e =>
    let go := f.region edge k
    match e with
    | .jmp j as =>
      if hj : j = f.j then hj.symm ▸ edge Γ as else f.keep Γ _
    | .letVal x r b rep =>
      if hx : x ∉ f.protect then
        let u := go (Γ.bind x (Γ.infer r)) b
        ⟨.letVal x r u.val rep,by
          intro ds ρ js h hj
          apply Pass.letCongr rfl
          intro i v hv
          exact u.property (h.bind _ (h.infer hv))
            (hj.extend (ps := [x]) (by simpa using hx) [v])⟩
      else f.keep Γ _
    | .ifScalar c a b =>
      let l := go (Γ.test c true) a
      let r := go (Γ.test c false) b
      ⟨.ifScalar c l.val r.val,by
        intro ds ρ js h hj n
        rw [eIf,eIf]
        apply Rel.both
        split
        next v hv =>
          have ht := h.test hv
          cases he : v != 0 <;> rw [he] at ht
          · exact r.property ht hj n
          · exact l.property ht hj n
        · exact Rel.const _ _⟩
    | .cases x as d =>
      let a := f.mapArms go Γ x as d
      ⟨.cases x a.alts a.other,by
        intro ds ρ js h hj n
        rw [eCases,eCases]
        apply Rel.both
        cases hv : ρ.lookup? x with
        | none => exact Rel.const _ _
        | some v => exact a.ok h hj hv n⟩
    | _ => f.keep Γ _

end Frame

/-- Retain exact tags and function identities. Bucket numeric values to
avoid driving an arithmetic induction variable to its machine limit. -/
def leaf (op : UInt64) : Tree := .node op .tip .tip

def atomShape (Γ : FactCtx) (a : AnfAtom) : Tree :=
  match value Γ a with
  | some u => leaf (if u == 0 then 2 else 3 + (min 3 u.toNat.log2).toUInt64)
  | none => leaf 1

def spine (g : AnfAtom → Tree) (xs : List AnfAtom) :=
  xs.foldr (fun x ys => Tree.node 7 (g x) ys) Tree.tip

def argShape (Γ : FactCtx) (a : AnfAtom) : Tree :=
  match Γ.infer (.atom a) with
  | .knownCtor t xs => .node (32 + t.toUInt64) (spine (atomShape Γ) xs.toList) .tip
  | .knownPap g ar xs => .node (65568 + g.toUInt64) (leaf ar.toUInt64) (spine (atomShape Γ) xs.toList)
  | .nonZero => leaf 8
  | .smallNatBound b => .node 9 (leaf b.toUInt64) .tip
  | _ => atomShape Γ a

structure Config where
  tree : Tree
  cam : CamSummary64
  valid : cam = summary tree
  facts : List Fact

def config (Γ : FactCtx) (as : List AnfAtom) : Config :=
  let tree := spine (argShape Γ) as
  ⟨tree,summary tree,rfl,as.map fun a => Γ.infer (.atom a)⟩

def embeds (a b : Config) : Bool := a.cam.possible b.cam && homeoEmbed a.tree b.tree

theorem embeds_wqo : Wqo (fun a b => embeds a b = true) := by
  intro f
  obtain ⟨i,j,lt,h⟩ := homeoEmbed_wqo fun i => (f i).tree
  exact ⟨i,j,lt,by simp only [embeds,(f i).valid,(f j).valid,filter_complete h,h,Bool.and_self]⟩

structure History where
  path : List Config

local instance : WellFoundedRelation History where
  rel a b := BadExt (fun x y => embeds x y = true) a.path b.path
  wf := InvImage.wf History.path (badExt_wf embeds_wqo)

/-- Anti-unification in the flat binding domain. Retain common literals
and equal constructors or closures. A disagreement becomes a parameter.
The existing header is the generic worker, so a varying slot can always
use its original calling convention. -/
def msg (a b : Fact) : Fact :=
  match a,b with
  | .knownScalar u,.knownScalar v => if u == v then a else .bound
  | .knownCtor t xs,.knownCtor s ys => if t == s && xs == ys then a else .bound
  | .knownPap f n xs,.knownPap g m ys => if f == g && n == m && xs == ys then a else .bound
  | .smallNatBound x,.smallNatBound y => .smallNatBound (max x y)
  | .nonZero,.nonZero => .nonZero
  | _,_ => .bound

/-- With a stable constructor or PAP, the current formal can be
passed around the back edge in place of an equal rebuilt object. Both
facts have to be live *now*. The ancestor alone cannot justify equality
after shadowing a field. -/
def shared (Γ : FactCtx) (p x : Nat) (f : Fact) : Bool :=
  match f with
  | .knownCtor .. | .knownPap .. => decide (Γ.lookup p = some f ∧ Γ.lookup x = some f ∧ Γ.layout.rep p = Γ.layout.rep x)
  | _ => false

theorem shared_ok {Γ : FactCtx} {ρ : PureEnv} (h : Γ.Holds ρ) {p x : Nat}
    {f : Fact} (he : shared Γ p x f) : ρ.lookup? p = ρ.lookup? x := by
  cases f <;> try contradiction
  all_goals
    simp only [shared,decide_eq_true_eq] at he
    obtain ⟨_,hp,u,hu,rfl⟩ := (h _ _ he.1).1
    obtain ⟨_,hx,v,hv,rfl⟩ := (h _ _ he.2.1).1
    cases Option.some.inj (hu.symm.trans hv)
    rw [hp,hx]

def pin (Γ : FactCtx) (p : Nat) (old : Fact) (a : AnfAtom) : AnfAtom :=
  let common := msg old (Γ.infer (.atom a))
  match common with
  | .knownScalar u => if value Γ a = some u then .scalar u else a
  | _ => match a with
    | .var x => if shared Γ p x common then .var p else a
    | _ => a

def foldArgs (Γ : FactCtx) : Vars → List Fact → List AnfAtom → List AnfAtom
  | p::ps,o::os,a::as => pin Γ p o a :: foldArgs Γ ps os as
  | _,_,as => as

theorem foldArgs_ok {Γ : FactCtx} {ρ : PureEnv} (h : Γ.Holds ρ) (ps : Vars) (os : List Fact)
    (as : List AnfAtom) : evalPureAtoms ρ (foldArgs Γ ps os as) = evalPureAtoms ρ as := by
  induction ps generalizing os as with
  | nil => rfl
  | cons p ps ih =>
    cases os with
    | nil => rfl
    | cons o os =>
      cases as with
      | nil => rfl
      | cons a as =>
        have eq : evalPureAtom ρ (pin Γ p o a) = evalPureAtom ρ a := by
          unfold pin
          dsimp only
          split
          · split
            next hv => exact (value_ok h hv).symm
            · rfl
          · split <;> try rfl
            split
            next he => exact shared_ok h he
            · rfl
        rw [foldArgs,evalPureAtoms,eq,ih,evalPureAtoms]

def useful : Fact → Bool
  | .knownScalar _ | .knownCtor .. | .knownPap .. | .nonZero => true
  | _ => false

/- Count eliminations that driving can actually discharge. Knowing a
loop index alone is not a reason to clone a loop, especially when its
body contains several back edges. -/
mutual
def eliminators : AnfExp → Nat
  | .letVal _ (.projField ..) e _ | .letVal _ (.applyN ..) e _ => eliminators e + 1
  | .letVal _ _ e _ => eliminators e
  | .ifScalar _ a b => eliminators a + eliminators b + 1
  | .cases _ as d => armEliminators as + (match d with | some e => eliminators e | none => 0) + 1
  | _ => 0
def armEliminators : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ e :: as => eliminators e + armEliminators as
end

/-- Only recursive calls through a silent whistle are permitted. Each
arm receives a persistent history, independent of sibling early exits. -/
def drive (f : Frame) (hist : History) (Γ : FactCtx) (as : List AnfAtom) :
    f.Result Γ (.jmp f.j as) :=
  let c := config Γ as
  if ok : f.ps.length = as.length ∧ (Pass.sequential f.ps as = true) ∧
      (fv as).all (fun x => (Γ.lookup x).isSome) = true ∧ c.facts.any useful = true then
    match seen : hist.path.find? (fun a => embeds a c) with
    | some a =>
      ⟨.jmp f.j (foldArgs Γ f.ps a.facts as),by
        intro ds ρ js h _ n
        rw [eJmp,eJmp,foldArgs_ok h]
        exact (Rel.option _ (stableJ ds n js f.j)).both⟩
    | none =>
      let u := f.unfoldJump Γ as ok.1 ok.2.1 ok.2.2.1
      let v := Pass.walk {pre := simplify} (Inline.depth u.val + 1) Γ u.val
      if (eliminators v.out < eliminators f.body &&
          (f.code.info.edges.isEmpty || Inline.size v.out ≤ 32)) ||
          (f.code.info.edges.isEmpty && Inline.depth f.body ≤ 2 &&
            (match f.body with
             | .letVal _ _ (.tailCall ..) _ => true
             | _ => c.facts.any (fun | .knownCtor .. | .knownPap .. => true | _ => false))) then
        let w := f.region (fun Δ xs => drive f ⟨c :: hist.path⟩ Δ xs) (Inline.depth v.out + 1) Γ v.out
        ⟨w.val,fun h hj => ((u.property h hj).trans (v.ok h (Pass.fitsSelf ..))).trans (w.property h hj)⟩
      else f.keep Γ _
  else f.keep Γ _
termination_by hist
decreasing_by
  exact ⟨c,rfl,List.find?_eq_none.mp seen⟩

/-- A terminal region with no outgoing jumps can discard its frame.
If a different outer join can still call it through the dynamic stack,
keep a reachable back edge or decline this edit. This also avoids
introducing predecessor-free blocks in the SSA lowerer. -/
def finish (j : Nat) (ps : Vars) (b e : AnfExp) (Γ : FactCtx) (entryCost : Nat) :
    Option (Pass.Edit Γ (.jp j ps b e)) := do
  let a ← walk (p := flat) {} [] 0 e
  -- The original body pays for specialization on terminal paths. A
  -- residual loop must keep its body, so allow one extra entry test.
  let cost := eliminators e
  guard (cost ≤ entryCost + eliminators b)
  if h : a.info.edges = [] ∧ a.info.exits = [] then
    return ⟨a.out,by
      intro ds ρ js _ n
      rw [eJp]
      apply Rel.left
      apply a.ok trivial (by simp [Bound])
      exact ⟨fun _ _ => rfl,by simp [Edges,h.1],by rw [h.2]; trivial⟩⟩
  else if a.info.edges.contains j && cost ≤ entryCost + 1 then return Pass.stationary Γ _
  else none

def specialize (Γ : FactCtx) (j : Nat) (ps : Vars) (b e : AnfExp) :
    Option (Pass.Edit Γ (.jp j ps b e)) := do
  -- Charge the residual syntax as well as eliminators. Do not duplicate
  -- a large arm merely because some other arm removed a test.
  let size := Inline.size b
  guard (size ≤ 128 && ps.length ≤ 12)
  let p ← walk (p := flat) {} [] 0 b
  if closed : p.info.exits = [] then
    let f : Frame := ⟨j,ps,b,p,closed⟩
    let v := f.region (drive f ⟨[]⟩) (Inline.depth e + 1) Γ e
    let result ← finish j ps b v.val Γ (eliminators e)
    -- A tiny terminal continuation keeps the constructor adjacent to
    -- the tail call, where ownership lowering can reuse its storage.
    let tail := match b with
      | .letVal _ _ (.tailCall ..) _ => true
      | _ => false
    let before := size + ps.length + 1 + Inline.size e
    let after := Inline.size result.val
    guard (if tail then after ≤ before + 24 else
      if size ≤ 8 then after ≤ before else after + ps.length + 1 < before)
    return ⟨result.val,by
      intro ds ρ js h
      apply Same.trans _ (result.property h)
      rw [eJp,eJp]
      intro n
      exact (v.property h ⟨ρ,by simp [f,findJ],fun _ _ => rfl⟩ n).both⟩
  else none

def rule : Pass.Rule
  | Γ,.jp j ps b e => specialize Γ j ps b e
  | _,_ => none

end Supercompile

def supercompileJoins : VerifiedAnfPass := Pass.build {post := some Supercompile.rule}

end Sinter.Core
