-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenHoles

/-!
# Inverting a linear occurrence

The telescope of a search hole is a list of names in its declaration
context. At a use site each parameter is supplied by a distinct local
variable (free or bound). Given a rigid RHS, invert this renaming under
binders. The resulting open body lives in the declaration telescope and
can later be applied with a different occurrence substitution.

Only the new search language has flexible variables. Solving certifies a
syntactic reconstruction at this occurrence. Types and the surrounding
conversion judgment are separate obligations.
-/

set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Pattern
open Frontend Holes

structure Occurrence where
  id : Nat
  args : List KExpr
  deriving Repr, Inhabited

private def variableAt (target : List KName) (depth : Nat) : KExpr → Bool
  | .fvar name => target.contains name
  | .bvar i => i < depth
  | _ => false

/-- A partial inverse is unambiguous only for a linear spine. Check
    even unused positions, before a value can enter the store. -/
def Occurrence.renaming? (o : Occurrence) (s : Store) (target : List KName) (depth : Nat) :
    Option (List (KName × KExpr)) := do
  let ns ← s.allowed? o.id
  guard (ns.length == o.args.length && decide ns.Nodup && decide o.args.Nodup &&
    o.args.all (variableAt target depth))
  return ns.zip o.args

def Occurrence.read? (o : Occurrence) (s : Store) (target : List KName) (depth : Nat) :
    Option KExpr := do
  let σ ← o.renaming? s target depth
  s.instantiate? o.id target depth σ

private theorem lookup_mem {σ : List (KName × KExpr)} {n : KName} {v : KExpr}
    (unique : (σ.map Prod.fst).Nodup) (h : (n,v) ∈ σ) : σ.lookup n = some v := by
  induction σ with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨k,w⟩ := x
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp h with eq | h
    · cases eq; exact List.lookup_cons_self
    · have hn : n ≠ k := fun he =>
        unique.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) h)
      have hk : (n == k) = false := Bool.eq_false_iff.mpr fun b => hn (eq_of_beq b)
      simp [List.lookup_cons,hk,ih unique.2 h]

/-- A successful inversion carries its round-trip certificate. -/
abbrev Preimage (σ : List (KName × KExpr)) (d : Nat) (e : KExpr) :=
  {body : KExpr // embed σ d body = e}

private def abstractVar? (σ : List (KName × KExpr)) (unique : (σ.map Prod.fst).Nodup)
    (d : Nat) (e : KExpr) : Option (Preimage σ d e) :=
  match h : σ.find? (fun p => liftBVar 0 d p.2 == e) with
  | none => none
  | some (n,v) => some ⟨.fvar n,by
    have eq := List.find?_some h
    change (liftBVar 0 d v == e) = true at eq
    have hv := eq_of_beq eq
    have hn := lookup_mem unique (List.mem_of_find?_eq_some h)
    simp [embed,hn,hv]⟩

/-- d counts binders internal to the RHS. Variables below d belong to
    those binders. The references supplied at the occurrence site shift
    by d in a body but remain unchanged in its domain or let value. -/
def invert? (σ : List (KName × KExpr)) (unique : (σ.map Prod.fst).Nodup) :
    (d : Nat) → (e : KExpr) → Option (Preimage σ d e)
  | d, .bvar i => if i < d then some ⟨.bvar i,rfl⟩ else abstractVar? σ unique d (.bvar i)
  | d, .fvar n => abstractVar? σ unique d (.fvar n)
  | _, .sort u => some ⟨.sort u,rfl⟩
  | _, .const n us => some ⟨.const n us,rfl⟩
  | _, .lit l => some ⟨.lit l,rfl⟩
  | d, .app f x => do
    let a ← invert? σ unique d f
    let b ← invert? σ unique d x
    return ⟨.app a.val b.val, by rw [embed,a.property,b.property]⟩
  | d, .lam n t x => do
    let a ← invert? σ unique d t
    let b ← invert? σ unique (d+1) x
    return ⟨.lam n a.val b.val, by rw [embed,a.property,b.property]⟩
  | d, .forallE n t x => do
    let a ← invert? σ unique d t
    let b ← invert? σ unique (d+1) x
    return ⟨.forallE n a.val b.val, by rw [embed,a.property,b.property]⟩
  | d, .letE n t v x => do
    let a ← invert? σ unique d t
    let b ← invert? σ unique d v
    let c ← invert? σ unique (d+1) x
    return ⟨.letE n a.val b.val c.val, by rw [embed,a.property,b.property,c.property]⟩
  | d, .proj n i x => do
    let b ← invert? σ unique d x
    return ⟨.proj n i b.val, by rw [embed,b.property]⟩


/-- Index both the branch and the matched occurrence. The body uses the
    *formal* names of the hole, independent of this occurrence's depth. -/
structure Solution (s : Store) (target : List KName) (depth : Nat)
    (lhs : Occurrence) (rhs : KExpr) where
  body : KExpr
  store : Store
  assigned : s.assign lhs.id body = some store
  proof : lhs.read? store target depth = some rhs

private theorem zipped {ns : List KName} {xs : List KExpr} {t : List KName} {d : Nat}
    (length : ns.length = xs.length) (scope : xs.all (variableAt t d)) :
    (ns.zip xs).map Prod.fst = ns ∧ (ns.zip xs).all (fun a => scopedAt t d a.2) := by
  induction ns generalizing xs with
  | nil => simp
  | cons n ns ih =>
    cases xs with
    | nil => simp at length
    | cons x xs =>
      simp only [List.all_cons,Bool.and_eq_true] at scope
      obtain ⟨dom,atoms⟩ := ih (Nat.succ.inj length) scope.2
      have hx : scopedAt t d x := by
        have h := scope.1
        cases x <;> simp only [variableAt,scopedAt] at h ⊢ <;> first | assumption | contradiction
      simp [dom,atoms,hx]

private theorem spine {o : Occurrence} {s : Store} {t d σ}
    (eq : o.renaming? s t d = some σ) :
    s.allowed? o.id = some (σ.map Prod.fst) ∧ (σ.map Prod.fst).Nodup ∧
    σ.all (fun a => scopedAt t d a.2) := by
  unfold Occurrence.renaming? at eq
  obtain ⟨ns,hn,h⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨u,good,done⟩ := Option.bind_eq_some_iff.mp h
  have eqv : ns.zip o.args = σ := Option.some.inj done
  subst σ
  unfold guard at good
  split at good
  case isFalse => contradiction
  rename_i valid
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨l,uniq⟩,_⟩,scope⟩ := valid
  obtain ⟨dom,atoms⟩ := zipped l scope
  rw [dom]
  exact ⟨hn,uniq,atoms⟩

/-- Reconstruct the application by composing the inverse and store
    laws. Neither embedding nor comparing a second copy of the entire
    term is required at runtime. -/
def solve? (s : Store) (target : List KName) (depth : Nat)
    (lhs : Occurrence) (rhs : KExpr) : Option (Solution s target depth lhs rhs) := do
  guard (s.value? lhs.id).isNone
  match eq : lhs.renaming? s target depth with
  | none => none
  | some σ =>
    let body ← invert? σ (spine eq).2.1 0 rhs
    match h : s.assign lhs.id body.val with
    | none => none
    | some store =>
      return ⟨body.val,store,h,by
        obtain ⟨_,hit,domain,_⟩ := Store.assigned h
        have moved : lhs.renaming? store target depth = some σ := by
          unfold Occurrence.renaming?
          rw [domain]
          exact eq
        have ready := Store.instantiate_eq hit (domain.trans (spine eq).1) (spine eq).2.2
        unfold Occurrence.read?
        rw [moved]
        exact ready.trans (congrArg some body.property)⟩

theorem reapplied {s t d o rhs} (z : Solution s t d o rhs)
    {out : Store} (a : s.assign o.id z.body = some out) :
    o.read? out t d = some rhs := by
  rw [← Option.some.inj (z.assigned.symm.trans a)]
  exact z.proof

/-- Other search variables may occur inside an equation's RHS but never
    inside committed syntax. Embed an entire rigid fragment with term. -/
inductive Rhs where
  | term (e : KExpr)
  | hole (o : Occurrence)
  | app (fn arg : Rhs)
  | lam (n : KName) (ty body : Rhs)
  | forallE (n : KName) (ty body : Rhs)
  | letE (n : KName) (ty val body : Rhs)
  | proj (n : KName) (i : Nat) (e : Rhs)
  deriving Inhabited

private def Rhs.collect (s : Store) (target : List KName) :
    Nat → Rhs → List Nat → Option (List Nat)
  | d, .term e, acc => if scopedAt target d e then some acc else none
  | d, .hole o, acc => do
    let _ ← o.renaming? s target d
    return if (s.value? o.id).isSome || acc.contains o.id then acc else o.id :: acc
  | d, .app f x, acc => do
    let acc ← collect s target d f acc
    collect s target d x acc
  | d, .lam _ ty b, acc | d, .forallE _ ty b, acc => do
    let acc ← collect s target d ty acc
    collect s target (d+1) b acc
  | d, .letE _ ty v b, acc => do
    let acc ← collect s target d ty acc
    let acc ← collect s target d v acc
    collect s target (d+1) b acc
  | d, .proj _ _ e, acc => collect s target d e acc

/-- Visit only syntax and read previously committed assignments. No
    recursive descent into a second search problem is necessary. -/
def Rhs.read? (s : Store) (target : List KName) : Nat → Rhs → Option KExpr
  | d, .term e => if scopedAt target d e then some e else none
  | d, .hole o => o.read? s target d
  | d, .app f x => do return .app (← read? s target d f) (← read? s target d x)
  | d, .lam n ty b => do return .lam n (← read? s target d ty) (← read? s target (d+1) b)
  | d, .forallE n ty b => do return .forallE n (← read? s target d ty) (← read? s target (d+1) b)
  | d, .letE n ty v b => do
    return .letE n (← read? s target d ty) (← read? s target d v) (← read? s target (d+1) b)
  | d, .proj n i e => do return .proj n i (← read? s target d e)

inductive Probe (s : Store) (target : List KName) (depth : Nat) (lhs : Occurrence) (rhs : Rhs) where
  | rejected
  | occurs
  | blocked (pending : List Nat)
  | solved (value : KExpr) (eq : rhs.read? s target depth = some value)
      (solution : Solution s target depth lhs value)

/-- Flex-rigid search with explicit suspension. An occurs report rules out
    orienting this equation as an assignment. It does not refute equality
    (the equation could even be reflexive). Cycles between two pending
    equations remain blocked until a ground answer arrives. -/
def probe (s : Store) (target : List KName) (depth : Nat) (lhs : Occurrence)
    (rhs : Rhs) : Probe s target depth lhs rhs := Id.run do
  if (s.value? lhs.id).isSome || (lhs.renaming? s target depth).isNone then return .rejected
  let some keys := rhs.collect s target depth [] | return .rejected
  if keys.contains lhs.id then return .occurs
  if !keys.isEmpty then return .blocked keys.reverse
  match eq : rhs.read? s target depth with
  | none => return .rejected
  | some v =>
    let some solution := solve? s target depth lhs v | return .rejected
    return .solved v eq solution

end Sinter.Jit.OpenNbe.Pattern
