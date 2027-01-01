-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenQuery
import Std.Data.TreeMap.Lemmas

/-! Persistent scoped search assignments. A slot names an unknown
implementation. A free variable in its solution is a rigid parameter
from the declaration telescope. Slot identities are local to a branch.
No new syntax for holes enters KExpr or the kernel environment.

These checks concern term scope. Constant lookup, universe validity,
typing, conversion and the rule authorizing a rewrite are separate. -/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Holes
open Frontend

/-- The allowed names are local identities. Binder display names never
    introduce or shadow an fvar. A let binder scopes only over its body. -/
def scopedAt (allowed : List KName) (depth : Nat) : KExpr → Bool
  | .bvar i => i < depth
  | .fvar n => allowed.contains n
  | .sort _ | .lit _ | .const .. => true
  | .proj _ _ e => scopedAt allowed depth e
  | .app f a => scopedAt allowed depth f && scopedAt allowed depth a
  | .lam _ a b | .forallE _ a b =>
    scopedAt allowed depth a && scopedAt allowed (depth+1) b
  | .letE _ a v b =>
    scopedAt allowed depth a && scopedAt allowed depth v && scopedAt allowed (depth+1) b

/-- Simultaneous substitution from a creation telescope into an
    occurrence. Depth counts binders traversed inside the solution, not
    the ambient depth of the occurrence. Supplied arguments are lifted
    and never substituted a second time. -/
def embed (σ : List (KName × KExpr)) (depth : Nat) : KExpr → KExpr
  | .fvar n =>
    match σ.lookup n with
    | some e => liftBVar 0 depth e
    | none => .fvar n
  | .app f a => .app (embed σ depth f) (embed σ depth a)
  | .proj n i e => .proj n i (embed σ depth e)
  | .lam n a b => .lam n (embed σ depth a) (embed σ (depth+1) b)
  | .forallE n a b => .forallE n (embed σ depth a) (embed σ (depth+1) b)
  | .letE n a v b => .letE n (embed σ depth a) (embed σ depth v) (embed σ (depth+1) b)
  | e => e

variable {allowed target : List KName} {e : KExpr} {n : Nat}
    {σ : List (KName × KExpr)}

/-- Weakening across nested binders leaves internally bound indices in
    range and moves outer indices up by exactly the inserted depth. -/
theorem scoped_lift (h : scopedAt allowed n e) (cutoff delta : Nat) :
    scopedAt allowed (n+delta) (liftBVar cutoff delta e) := by
  induction e generalizing n cutoff <;> simp only [scopedAt,liftBVar,Bool.and_eq_true] at *
  case bvar i =>
    split <;> simp only [scopedAt,decide_eq_true_eq] at * <;> omega
  all_goals
    try simp only [show n+delta+1 = n+1+delta by omega]
    grind

private theorem found {x : KName}
    (mem : (σ.map Prod.fst).contains x)
    (ok : σ.all fun a => scopedAt target n a.2) :
    ∃ t, σ.lookup x = some t ∧ scopedAt target n t := by
  induction σ with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨y,t⟩ := p
    simp only [List.map_cons,List.contains_cons] at mem
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [List.lookup_cons]
    cases eq : x == y with
    | true => exact ⟨_,rfl,ok.left⟩
    | false => exact ih (by simpa [eq] using mem) ok.right

/-- Scoped arguments substitute simultaneously. The result may refer
    to ambient binders as well as the original solution's own binders. -/
theorem scoped_embed {depth : Nat}
    (h : scopedAt (σ.map Prod.fst) n e)
    (args : σ.all fun a => scopedAt target depth a.2) :
    scopedAt target (depth+n) (embed σ n e) := by
  induction e generalizing n <;> simp only [scopedAt,embed,Bool.and_eq_true] at *
  case bvar => simp only [decide_eq_true_eq] at *; omega
  case fvar =>
    obtain ⟨t,eq,ht⟩ := found h args
    rw [eq]
    exact scoped_lift ht 0 n
  all_goals grind

private structure Cell where
  allowed : List KName
  distinct : allowed.Nodup
  solution : Option {e : KExpr // scopedAt allowed 0 e} := none

structure Store where
  private cells : Std.TreeMap Nat Cell := {}

namespace Store

def allowed? (s : Store) (id : Nat) : Option (List KName) :=
  s.cells[id]?.map Cell.allowed

def value? (s : Store) (id : Nat) : Option KExpr :=
  s.cells[id]?.bind fun c => c.solution.map Subtype.val

def declare (s : Store) (id : Nat) (allowed : List KName) : Option Store := do
  guard s.cells[id]?.isNone
  if h : allowed.Nodup then
    return ⟨s.cells.insert id ⟨allowed,h,none⟩⟩
  else none

def assign (s : Store) (id : Nat) (e : KExpr) : Option Store := do
  let cell ← s.cells[id]?
  guard cell.solution.isNone
  if h : scopedAt cell.allowed 0 e then
    return ⟨s.cells.insert id {cell with solution := some ⟨e,h⟩}⟩
  else none

/-- Check the complete occurrence telescope, including currently unused
    formals. This makes a stale occurrence fail instead of silently
    interpreting a missing argument as a local of the same name. -/
def instantiate? (s : Store) (id : Nat) (target : List KName) (depth : Nat)
    (σ : List (KName × KExpr)) : Option KExpr := do
  let cell ← s.cells[id]?
  let e ← cell.solution
  if σ.map Prod.fst == cell.allowed && σ.all (fun a => scopedAt target depth a.2) then
    return embed σ 0 e.val
  else none

variable {s out : Store} {id : Nat}

/-- Even arbitrary snapshots expose only closed-over-the-telescope values. -/
theorem value_scoped (hit : s.value? id = some e) :
    ∃ ns, s.allowed? id = some ns ∧ scopedAt ns 0 e := by
  unfold value? at hit
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_,by simp [allowed?,hc],v.property⟩

theorem instantiate_eq (hit : s.value? id = some e)
    (domain : s.allowed? id = some (σ.map Prod.fst))
    (ok : σ.all fun a => scopedAt target n a.2) :
    s.instantiate? id target n σ = some (embed σ 0 e) := by
  unfold value? at hit
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  have named : c.allowed = σ.map Prod.fst := by simpa [allowed?,hc] using domain
  simp [instantiate?,hc,hv,named.symm,ok]

theorem instantiate_scoped (hit : s.instantiate? id target n σ = some e) :
    scopedAt target n e := by
  cases hc : s.cells[id]? with
  | none => simp [instantiate?,hc] at hit
  | some c =>
    cases hv : c.solution with
    | none => simp [instantiate?,hc,hv] at hit
    | some v =>
      by_cases he : σ.map Prod.fst = c.allowed
      · by_cases ok : σ.all fun a => scopedAt target n a.2
        · have eq : embed σ 0 v.val = e := by simpa [instantiate?,hc,hv,he,ok] using hit
          rw [← eq]
          exact scoped_embed (by rw [he]; exact v.property) ok
        · simp [instantiate?,hc,he,ok] at hit
      · simp [instantiate?,hc,hv,he] at hit

private theorem assigned_shape (ok : s.assign id e = some out) :
    ∃ c, s.cells[id]? = some c ∧ c.solution = none ∧
      ∃ h : scopedAt c.allowed 0 e, out = ⟨s.cells.insert id {c with solution := some ⟨e,h⟩}⟩ := by
  cases hc : s.cells[id]? with
  | none => simp [assign,hc] at ok
  | some c =>
    cases hv : c.solution with
    | some v => simp [assign,guard,hc,hv] at ok; contradiction
    | none =>
      by_cases h : scopedAt c.allowed 0 e
      · simp [assign,hc,hv,h,guard] at ok
        exact ⟨c,rfl,hv,h,ok.symm⟩
      · simp [assign,hc,hv,h,guard] at ok

/-- An assignment fills exactly one empty cell and preserves its
    declaration. Keeping the initial snapshot is sufficient for rollback. -/
theorem assigned (ok : s.assign id e = some out) :
    s.value? id = none ∧ out.value? id = some e ∧
    out.allowed? id = s.allowed? id ∧ ∀ f, out.assign id f = none := by
  obtain ⟨c,hc,hv,_,rfl⟩ := assigned_shape ok
  simp [value?,allowed?,assign,hc,hv,guard]

/-- A different hole has the same meaning on both paths. -/
theorem unchanged {other : Nat} (ok : s.assign id e = some out) (ne : id ≠ other) :
    out.value? other = s.value? other ∧ out.allowed? other = s.allowed? other ∧
    out.instantiate? other target n σ = s.instantiate? other target n σ := by
  obtain ⟨c,_,_,_,rfl⟩ := assigned_shape ok
  simp [value?,allowed?,instantiate?,Std.TreeMap.getElem?_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq,ne]

end Store
end Sinter.Jit.OpenNbe.Holes
