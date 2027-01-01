-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.TypedCore
import Sinter.Core.Deferred

/-!
Worker selection observes the binder spine before it needs the body.
A static binder stays in the spine as an erased placeholder. Consequently
each occurrence keeps its original de Bruijn index, even across a mixture
of dynamic and static binders. A closed replacement can be shared as is.
-/
set_option autoImplicit false
namespace Sinter.Frontend.WorkerRequest
open TypedCore

abbrev Fixed := {a : KExpr // closedAt 0 a = true}
abbrev Slot := Option Fixed
abbrev Slots := List Slot

private theorem liftClosed {e : KExpr} {k : Nat} (h : closedAt k e = true) (n : Nat) :
    liftBVar k n e = e := by
  induction e generalizing k <;> simp_all [closedAt, liftBVar]
  omega

private theorem weaken {e : KExpr} {k : Nat} (h : closedAt k e = true) {d : Nat} (le : k ≤ d) :
    closedAt d e = true := by
  induction e generalizing k d <;> simp only [closedAt, Bool.and_eq_true] at *
  case bvar i => exact decide_eq_true (by have := of_decide_eq_true h; omega)
  case app f a ih ia => exact ⟨ih h.1 le, ia h.2 le⟩
  case lam _ _ _ it ib | forallE _ _ _ it ib =>
    exact ⟨it h.1 le, ib h.2 (Nat.succ_le_succ le)⟩
  case letE _ _ _ _ it iv ib =>
    exact ⟨⟨it h.1.1 le,iv h.1.2 le⟩,ib h.2 (Nat.succ_le_succ le)⟩
  case proj _ _ _ ih => exact ih h le
  all_goals exact h

private theorem substClosed {e : KExpr} {d : Nat} (h : closedAt d e = true) (a : KExpr) :
    substBVar0 d a e = e := by
  induction e generalizing d <;> simp_all [closedAt, substBVar0]
  split <;> simp_all <;> grind

private def fixAt (s : Slot) (d : Nat) (e : KExpr) : KExpr :=
  match s with
  | none => e
  | some a => liftBVar d 1 (substBVar0 d a.val e)

theorem read_fixed_slot (a : Fixed) (body : KExpr) :
    fixAt (some a) 0 body = fixArgument a.val body := rfl

/-- Simultaneous substitution beneath d local binders. Slots are
    stored innermost first. A missing slot leaves its variable intact. -/
private def fill (ss : Slots) (d : Nat) : KExpr → KExpr
  | .bvar i =>
    if i < d then .bvar i else
      match ss[i-d]?.join with
      | some a => a.val
      | none => .bvar i
  | .app f a => .app (fill ss d f) (fill ss d a)
  | .lam n t b => .lam n (fill ss d t) (fill ss (d+1) b)
  | .forallE n t b => .forallE n (fill ss d t) (fill ss (d+1) b)
  | .letE n t v b => .letE n (fill ss d t) (fill ss d v) (fill ss (d+1) b)
  | .proj n i e => .proj n i (fill ss d e)
  | e => e

private theorem fill_empty (e : KExpr) (d : Nat) : fill [] d e = e := by
  induction e generalizing d <;> simp_all [fill]

private theorem fixAt_other {i d : Nat} (ne : i ≠ d) (s : Slot) :
    fixAt s d (.bvar i) = .bvar i := by
  cases s with
  | none => rfl
  | some a =>
    by_cases h : i > d
    · simp [fixAt, substBVar0, ne, h, liftBVar, show i-1 ≥ d by omega, show i-1+1 = i by omega]
    · simp [fixAt, substBVar0, ne, h, liftBVar, show ¬ i ≥ d by omega]

private theorem push_var (ss : Slots) (s : Slot) (d i : Nat) :
    fill (s::ss) d (.bvar i) = fixAt s d (fill ss (d+1) (.bvar i)) := by
  rcases Nat.lt_trichotomy i d with h|rfl|h
  · simp [fill,h,show i < d+1 by omega,fixAt_other (Nat.ne_of_lt h)]
  · cases s with
    | none => simp [fill,fixAt]
    | some a =>
      have clo := weaken a.property (Nat.zero_le i)
      cases i <;> simp [fill,fixAt,substBVar0,liftClosed a.property,liftClosed clo]
  · have sub : i-d = (i-(d+1))+1 := by omega
    simp only [fill,ite_eq_right (show ¬ i < d by omega),ite_eq_right (show ¬ i < d+1 by omega),
      sub,List.getElem?_cons_succ]
    cases ss[i-(d+1)]?.join with
    | none => exact (fixAt_other (by omega : i ≠ d) s).symm
    | some a =>
      have clo := weaken a.property (Nat.zero_le d)
      cases s <;> simp [fixAt,substClosed clo,liftClosed clo]

private theorem push (ss : Slots) (s : Slot) (d : Nat) (e : KExpr) :
    fill (s::ss) d e = fixAt s d (fill ss (d+1) e) := by
  induction e generalizing d
  case bvar i => exact push_var ss s d i
  all_goals cases s <;> simp_all [fixAt,fill,liftBVar,substBVar0]

/-- A term and the substitutions that would have reached it in the
    eager traversal. Keep the environment even when the head is known. -/
structure Cursor where
  raw : KExpr
  slots : Slots := []

def Cursor.read (c : Cursor) (d := 0) :=
  if c.slots.isEmpty then c.raw else fill c.slots d c.raw

private theorem read_eq (c : Cursor) (d : Nat) : c.read d = fill c.slots d c.raw := by
  unfold Cursor.read
  split
  · rename_i h; simp [List.isEmpty_iff.mp h,fill_empty]
  · rfl

def Cursor.bind (c : Cursor) (s : Slot) : Cursor :=
  ⟨c.raw, if s.isNone && c.slots.isEmpty then [] else s::c.slots⟩

theorem read_bind (c : Cursor) (s : Slot) :
    (c.bind s).read = fixAt s 0 (c.read 1) := by
  rw [read_eq,read_eq]
  unfold Cursor.bind
  split
  · rename_i h
    obtain ⟨hs,h⟩ := Bool.and_eq_true_iff.mp h
    rw [Option.isNone_iff_eq_none.mp hs]
    simp [fixAt,List.isEmpty_iff.mp h,fill_empty]
  · exact push ..

inductive Part | signature | body
  deriving Inhabited

private def Part.wrap : Part → KName → KExpr → KExpr → KExpr
  | .signature => KExpr.forallE
  | .body => KExpr.lam

private def Part.open? : Part → KExpr → Option (KName × KExpr × KExpr)
  | .signature,.forallE n t b | .body,.lam n t b => some (n,t,b)
  | _,_ => none

/-- A fixed variable can itself supply the next binder. No other head
    changes shape when these substitutions are performed. -/
def Cursor.open? (c : Cursor) (k : Part) : Option (KName × Cursor × Cursor) := do
  let u : Cursor := match c.raw with
    | .bvar .. => ⟨c.read,[]⟩
    | _ => c
  let (n,t,b) ← k.open? u.raw
  return (n,⟨t,u.slots⟩,⟨b,u.slots⟩)

private theorem opened (c : Cursor) (k : Part) :
    k.open? c.read = (c.open? k).map (fun (n,t,b) => (n,t.read 0,b.read 1)) := by
  obtain ⟨e,ss⟩ := c
  cases e
  case bvar i =>
    simp only [Cursor.open?]
    cases k.open? (Cursor.read ⟨.bvar i,ss⟩ 0) with
    | none => rfl
    | some p => obtain ⟨n,t,b⟩ := p; rfl
  all_goals cases k <;> simp [Cursor.open?,read_eq,fill,Part.open?]

private def domain (s : Slot) (t : KExpr) := if s.isSome then KExpr.sort .zero else t

/-- Specification with sequential substitution at every fixed slot. -/
def replay (k : Part) : Slots → KExpr → KExpr
  | [], e => e
  | s::ss, e =>
    match k.open? e with
    | none => e
    | some (n,t,b) => k.wrap n (domain s t) (replay k ss (fixAt s 0 b))

def emit (k : Part) : Slots → Cursor → KExpr
  | [], c => c.read
  | s::ss, c =>
    match c.open? k with
    | none => c.read
    | some (n,t,b) =>
      k.wrap n (if s.isSome then .sort .zero else t.read) (emit k ss (b.bind s))

theorem emit_eq (k : Part) (ss : Slots) (c : Cursor) : emit k ss c = replay k ss c.read := by
  induction ss generalizing c with
  | nil => rfl
  | cons s ss ih =>
    rw [emit,replay,opened]
    cases c.open? k with
    | none => rfl
    | some p =>
      obtain ⟨n,t,b⟩ := p
      simp [ih,read_bind,domain]

/-- The tail of the type is only needed by policies such as array
    representation selection. Method dispatch usually needs just the domain. -/
abbrev Policy := KExpr → (Unit → KExpr) → KExpr → Bool

private def choose (policy : Policy) (a : KExpr) (t rest : Unit → KExpr) : Slot :=
  if h : closedAt 0 a then
    if policy (t ()) rest a then some ⟨a,h⟩ else none
  else none

private def extend (s : Slot) (ss : Slots) : Slots :=
  if s.isNone && ss.isEmpty then [] else s::ss

def select (policy : Policy) : List KExpr → Cursor → Cursor → Slots
  | [], _, _ => []
  | a::as, ty, v =>
    match ty.open? .signature, v.open? .body with
    | some (_,dom,t), some (_,_,b) =>
      let s := choose policy a (fun _ => dom.read) (fun _ => t.read 1)
      extend s (select policy as (t.bind s) (b.bind s))
    | _, _ => []

def eager (policy : Policy) : List KExpr → KExpr → KExpr → Slots
  | [], _, _ => []
  | a::as, ty, v =>
    match Part.signature.open? ty, Part.body.open? v with
    | some (_,dom,t), some (_,_,b) =>
      let s := choose policy a (fun _ => dom) (fun _ => t)
      extend s (eager policy as (fixAt s 0 t) (fixAt s 0 b))
    | _, _ => []

theorem select_eq (policy : Policy) (args : List KExpr) (ty v : Cursor) :
    select policy args ty v = eager policy args ty.read v.read := by
  induction args generalizing ty v with
  | nil => rfl
  | cons a as ih =>
    rw [select,eager,opened,opened]
    cases ty.open? .signature with
    | none => rfl
    | some p =>
      obtain ⟨_,dom,t⟩ := p
      cases v.open? .body with
      | none => rfl
      | some p =>
        obtain ⟨_,_,b⟩ := p
        simp [ih, read_bind]

/-- Public worker identity keeps both position and full closed value. -/
def key : Slots → Nat → List (Nat × KExpr)
  | [], _ => []
  | none::ss, i => key ss (i+1)
  | some a::ss, i => (i,a.val) :: key ss (i+1)

structure Call where
  args : List KExpr
  type : KExpr
  value : KExpr

def original (ty v : KExpr) : Part → KExpr
  | .signature => ty
  | .body => v

def plan (policy : Policy) (c : Call) := select policy c.args ⟨c.type,[]⟩ ⟨c.value,[]⟩

/-- The worker lookup sees the choices. Only an actual request for a
    new worker needs the signature and body. Dynamic arguments are absent
    from the saved state. -/
def deferred (policy : Policy) :
    Core.Observation.Deferred (plan policy) (fun _ => Part)
      (fun c k => replay k (eager policy c.args c.type c.value) (original c.type c.value k))
      (KExpr × KExpr) where
  save c := (c.type,c.value)
  read ss saved k := emit k ss ⟨original saved.1 saved.2 k,[]⟩
  correct c k := by
    rw [emit_eq, plan, select_eq]
    rfl

end Sinter.Frontend.WorkerRequest
