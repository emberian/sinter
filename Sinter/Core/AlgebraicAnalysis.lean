/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionIR

/-! Algebraic path analysis, following Cyphert, Breck, Kincaid and Reps,
    POPL 2019, §3.2. The transfer for an opaque escape must account for
    its whole execution. A loop parameter counts body invocations, including
    a final visit that leaves via an exit. No fixed point is computed. -/
set_option autoImplicit false
namespace Sinter.Core

inductive Action where
  | atom (a : Atom)
  | effect (s : Ir.SinterSlot)
  | cfg
  | counted (kernel : Counted.Loop)
  | packed (p : Packed.Pair)

/-- Interpret a structured path expression directly. Labelled stars let
    nested loops have independent symbolic trip counts. -/
structure KleeneSummary (α : Type) where
  zero : α
  one : α
  letter : Action → α
  seq : α → α → α
  alt : α → α → α
  star : UInt16 → α → α

namespace KleeneSummary
variable {α β : Type} (A : KleeneSummary α) (B : KleeneSummary β)

def linear : Linear → α
  | .atom a => A.letter (.atom a)
  | .append x y => A.seq (linear x) (linear y)
  | .select _ x y => A.alt (linear x) (linear y)

def fold : SRegion → α
  | .step a => A.letter (.atom a)
  | .effect s => A.letter (.effect s)
  | .cfg => A.letter .cfg
  | .linear c => A.linear c
  | .seq x y => A.seq (fold x) (fold y)
  | .branch _ x y _ => A.alt (fold x) (fold y)
  | .switch _ xs d _ =>
    (xs.map fun x => fold x).toList.foldr A.alt (fold d)
  | .join _ x y => A.seq (fold x) (A.alt A.one (fold y))
  | .loop h _ _ body _ => A.star h (fold body)
  | .letVal _ body => fold body
  | .counted l => A.letter (.counted l)
  | .packed p => A.letter (.packed p)
termination_by r => sizeOf r

/-- The local simulation obligations of the two interpretations. -/
structure Sim (R : α → β → Prop) : Prop where
  zero : R A.zero B.zero
  one : R A.one B.one
  letter : ∀ a, R (A.letter a) (B.letter a)
  seq : ∀ {a b x y}, R a x → R b y → R (A.seq a b) (B.seq x y)
  alt : ∀ {a b x y}, R a x → R b y → R (A.alt a b) (B.alt x y)
  star : ∀ h {a x}, R a x → R (A.star h a) (B.star h x)

variable {A B} {R : α → β → Prop}

private theorem simLinear (s : A.Sim B R) (c : Linear) : R (A.linear c) (B.linear c) := by
  induction c with
  | atom => exact s.letter _
  | append _ _ x y => exact s.seq x y
  | select _ _ _ x y => exact s.alt x y

private theorem simArms (s : A.Sim B R) (xs : List SRegion)
    (ih : ∀ x ∈ xs, R (A.fold x) (B.fold x)) {a b} (d : R a b) :
    R ((xs.map A.fold).foldr A.alt a) ((xs.map B.fold).foldr B.alt b) := by
  induction xs with
  | nil => exact d
  | cons x xs rec => exact s.alt (ih x (by simp)) (rec fun y hy => ih y (by simp [hy]))

/-- An interpretation sound on individual operators covers the entire
    region, including predicated streams and every switch alternative. -/
theorem fold_sound (s : A.Sim B R) (r : SRegion) : R (A.fold r) (B.fold r) := by
  induction r using fold.induct <;> rw [fold,fold]
  case case1 | case2 | case3 => exact s.letter _
  case case4 => exact simLinear s _
  case case5 _ _ x y => exact s.seq x y
  case case6 _ _ _ _ x y => exact s.alt x y
  case case7 _ xs _ _ d arms =>
    rw [Array.toList_map,Array.toList_map]
    exact simArms s _ (fun x hx => arms x (by simpa using hx)) d
  case case8 _ _ _ x y => exact s.seq x (s.alt s.one y)
  case case9 _ _ _ _ _ body => exact s.star _ body
  case case10 _ _ body => exact body
  case case11 | case12 => exact s.letter _

/-- Relational concretization. Cache scope is quantified at every leaf,
    so a saved read never silently becomes a fresh computation. -/
structure Sound (A : KleeneSummary α) (γ : α → Ir.ExecState → Ir.ExecState → Prop)
    (m : Ir.SinterModule) : Prop where
  one : ∀ x, γ A.one x x
  atom : ∀ {a ρ n s k t}, atomRun ρ a n s = some (k,.next t) → γ (A.letter (.atom a)) s t
  effect : ∀ {op n s k t}, effectRun m op n s = some (k,.next t) → γ (A.letter (.effect op)) s t
  counted : ∀ {l n s k t}, Counted.run l n s = some (k,.next t) → γ (A.letter (.counted l)) s t
  packed : ∀ {p : Packed.Pair} {n s k t}, p.run m n s = some (k,.next t) → γ (A.letter (.packed p)) s t
  cfg : ∀ {n s t}, Ir.runSteps n m s = some (.next t) → γ (A.letter .cfg) s t
  seq : ∀ {a b x y z}, γ a x y → γ b y z → γ (A.seq a b) x z
  left : ∀ {a b x y}, γ a x y → γ (A.alt a b) x y
  right : ∀ {a b x y}, γ b x y → γ (A.alt a b) x y
  refl : ∀ h a x, γ (A.star h a) x x
  more : ∀ {h a x y z}, γ a x y → γ (A.star h a) y z → γ (A.star h a) x z

variable {γ : α → Ir.ExecState → Ir.ExecState → Prop} {m : Ir.SinterModule}
  {n k : Nat} {s t : Ir.ExecState} {ρ : Cache}

private theorem splitRun {x : Result} {f : Run} (h : thenRun x f = some (k,.next t)) :
    ∃ i u, x = some (i,.next u) ∧ f i u = some (k,.next t) := by
  match x with
  | none => contradiction
  | some (i,.next u) => exact ⟨i,u,rfl,h⟩
  | some (_, .trapped ..) | some (_, .returned ..) => simp [thenRun] at h

private theorem linear_sound (g : A.Sound γ m) (c : Linear)
    (h : c.run ρ n s = some (k,.next t)) : γ (A.linear c) s t := by
  induction c generalizing n k s t with
  | atom a => exact g.atom h
  | append x y ix iy =>
    rw [Linear.run_append] at h
    obtain ⟨_,_,a,b⟩ := splitRun h
    exact g.seq (ix a) (iy b)
  | select v x y ix iy =>
    rw [Linear.run_select] at h
    split at h
    · exact g.left (ix h)
    · exact g.right (iy h)

private theorem arm_sound (g : A.Sound γ m) (xs : List α) (d : α)
    (h : γ d s t ∨ ∃ a ∈ xs, γ a s t) : γ (xs.foldr A.alt d) s t := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih =>
    rcases h with h | ⟨a,ha,h⟩
    · exact g.right (ih (.inl h))
    rcases List.mem_cons.mp ha with rfl | ha
    · exact g.left h
    · exact g.right (ih (.inr ⟨a,ha,h⟩))

/-- Every normally returning fuelled machine execution is covered. -/
theorem eval_sound (g : A.Sound γ m) (r : SRegion)
    (h : evalRegion m ρ r n s = some (k,.next t)) : γ (A.fold r) s t := by
  induction ρ,r using evalRegion.induct generalizing n k s t <;> rw [evalRegion] at h <;> rw [fold]
  case case1 => exact g.atom h
  case case2 => exact g.effect h
  case case3 => exact linear_sound g _ h
  case case4 _ _ _ ia ib =>
    obtain ⟨_,_,a,b⟩ := splitRun h
    exact g.seq (ia a) (ib b)
  case case5 _ _ _ _ _ ia ib =>
    dsimp only at h
    split at h
    · exact g.left (ia h)
    · exact g.right (ib h)
  case case6 _ i xs _ _ ix id =>
    apply arm_sound g
    simp only [Array.getElem?_map] at h
    cases e : xs[(Ir.rdReg s.regs i).toNat]? with
    | none => rw [e] at h; exact .inl (id h)
    | some a =>
      rw [e] at h
      obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp e
      have mem := Array.getElem_mem ha
      exact .inr ⟨_,by rw [Array.toList_map]; exact List.mem_map_of_mem (by simp),ix _ mem h⟩
  case case7 _ _ _ _ ia ib =>
    obtain ⟨_,u,a,b⟩ := splitRun h
    refine g.seq (ia a) ?_
    split at b
    · exact g.right (ib b)
    · cases b; exact g.left (g.one _)
  case case8 ρ l _ _ body _ ih =>
    suffices ∀ j i u, iterate l (evalRegion m ρ body) j i u = some (k,.next t) →
        γ (A.star l (A.fold body)) u t from this _ _ _ h
    intro j
    induction j with
    | zero => intros; contradiction
    | succ j rec =>
      intro i u h'
      rw [iterate] at h'
      obtain ⟨_,_,a,b⟩ := splitRun h'
      refine g.more (ih a) ?_
      split at b
      · exact rec _ _ b
      · cases b; exact g.refl _ _ _
  case case9 _ _ _ ih => exact ih s h
  case case10 =>
    cases e : Ir.runSteps n m s <;> simp [e] at h
    obtain ⟨_,rfl⟩ := h
    exact g.cfg e
  case case11 => exact g.counted h
  case case12 => exact g.packed h

end KleeneSummary

namespace AlgebraicAnalysis

/-- Nonnegative polynomials in header parameters, stored in factored form. -/
inductive Poly where
  | const (n : Nat)
  | trips (h : UInt16)
  | plus (x y : Poly)
  | times (x y : Poly)
  deriving DecidableEq, Repr

abbrev Counts := UInt16 → Nat

def Poly.eval (n : Counts) : Poly → Nat
  | .const k => k
  | .trips h => n h
  | .plus x y => x.eval n + y.eval n
  | .times x y => x.eval n * y.eval n

structure Cost (α : Type) where
  steps : α
  allocs : α
  deriving Repr

def Cost.eval (n : Counts) (p : Cost Poly) : Cost Nat :=
  ⟨p.steps.eval n,p.allocs.eval n⟩

def Cost.add (a b : Cost Nat) : Cost Nat := ⟨a.steps+b.steps,a.allocs+b.allocs⟩

def Cost.bound (x y : Cost Nat) := x.steps ≤ y.steps ∧ x.allocs ≤ y.allocs

/-- The sum of the two nonnegative arm bounds majorizes either arm.
    A call or cfg escape can be assigned its own polynomial contract. -/
def costs (charge : Action → Cost Poly) : KleeneSummary (Cost Poly) where
  zero := ⟨.const 0,.const 0⟩
  one := ⟨.const 0,.const 0⟩
  letter := charge
  seq a b := ⟨.plus a.steps b.steps,.plus a.allocs b.allocs⟩
  alt a b := ⟨.plus a.steps b.steps,.plus a.allocs b.allocs⟩
  star h a := ⟨.times (.trips h) a.steps,.times (.trips h) a.allocs⟩

abbrev Spectrum := Cost Nat → Prop

inductive Repeat (body : Spectrum) : Nat → Cost Nat → Prop where
  | nil : Repeat body 0 ⟨0,0⟩
  | cons {k a b} : body a → Repeat body k b → Repeat body (k+1) (a.add b)

/-- All possible charges when any invocation of header h is allowed at
    most n h visits. Different invocations may take different paths. -/
def paths (n : Counts) (actual : Action → Spectrum) : KleeneSummary Spectrum where
  zero _ := False
  one c := c = ⟨0,0⟩
  letter := actual
  seq a b c := ∃ x y, a x ∧ b y ∧ c = x.add y
  alt a b c := a c ∨ b c
  star h a c := ∃ k ≤ n h, Repeat a k c

def Covers (n : Counts) (a : Spectrum) (p : Cost Poly) :=
  ∀ x, a x → x.bound (p.eval n)

private theorem repeat_bound {a : Spectrum} {p : Cost Poly} {n : Counts}
    (h : Covers n a p) {k : Nat} {c : Cost Nat} (r : Repeat a k c) :
    c.steps ≤ k * p.steps.eval n ∧ c.allocs ≤ k * p.allocs.eval n := by
  induction r with
  | nil => simp
  | cons u _ ih =>
    have hh := h _ u
    simp only [Cost.bound,Cost.eval] at hh
    simp only [Cost.add,Nat.succ_mul]
    omega

theorem costs_sound {n : Counts} {actual : Action → Spectrum} {charge : Action → Cost Poly}
    (h : ∀ a, Covers n (actual a) (charge a)) (r : SRegion) :
    Covers n ((paths n actual).fold r) ((costs charge).fold r) := by
  apply KleeneSummary.fold_sound
  constructor
  · intro _ hf; exact False.elim hf
  · intro c hc; change c = _ at hc; subst c; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact h
  · intro a b x y ax by' c hc
    obtain ⟨u,v,hu,hv,rfl⟩ := hc
    exact ⟨Nat.add_le_add (ax u hu).1 (by' v hv).1,Nat.add_le_add (ax u hu).2 (by' v hv).2⟩
  · intro a b x y ax by' c hc
    rcases hc with ha | hb
    · exact ⟨Nat.le_add_right_of_le (ax c ha).1,Nat.le_add_right_of_le (ax c ha).2⟩
    · exact ⟨Nat.le_add_left_of_le (by' c hb).1,Nat.le_add_left_of_le (by' c hb).2⟩
  · intro l a x ax c hc
    obtain ⟨k,hk,hr⟩ := hc
    have hh := repeat_bound ax hr
    exact ⟨Nat.le_trans hh.1 (Nat.mul_le_mul_right _ hk),Nat.le_trans hh.2 (Nat.mul_le_mul_right _ hk)⟩

/-- Relative to a selected counter. No path, exact translation, or an
    unknown update. Different increments must not be conflated at a join. -/
inductive Delta where
  | empty
  | shift (byAmount : Nat)
  | unknown
  deriving DecidableEq, Repr

def Delta.seq : Delta → Delta → Delta
  | .empty, _ | _, .empty => .empty
  | .shift x, .shift y => .shift (x+y)
  | _,_ => .unknown

def Delta.alt : Delta → Delta → Delta
  | .empty,a | a,.empty => a
  | .shift x,.shift y => if x == y then .shift x else .unknown
  | _,_ => .unknown

def Delta.close (h : UInt16) : Delta → Option Poly
  | .empty => some (.const 0)
  | .shift c => some (.times (.trips h) (.const c))
  | .unknown => none

/-- A recurrence is evaluated at a symbolic visit k. Only a constant
    body translation is required, even for very large visit counts. -/
def value (start step k : Nat) := start + k * step

inductive Advance (step start : Nat) : Nat → Nat → Prop where
  | initial : Advance step start 0 start
  | next {k i} : Advance step start k i → Advance step start (k+1) (i+step)

theorem advance_iff (step start k i : Nat) :
    Advance step start k i ↔ i = value start step k := by
  constructor
  · intro h
    induction h <;> simp_all [value,Nat.succ_mul,Nat.add_assoc]
  · rintro rfl
    induction k with
    | zero => simpa [value] using (Advance.initial (step := step) (start := start))
    | succ k ih =>
      rw [show value start step (k+1) = value start step k + step by
        simp [value,Nat.succ_mul,Nat.add_assoc]]
      exact .next ih

theorem close_exact (n : Counts) (h : UInt16) (start step i : Nat) :
    Advance step start (n h) i ↔
      i = start + (((Delta.shift step).close h).getD (.const 0)).eval n :=
  advance_iff ..

/-- Half-open induction interval. No cardinality argument uses the
    value of an index after exit. -/
theorem interval {start step k trips stop len i : Nat}
    (run : Advance step start k i) (inside : k < trips)
    (last : value start step (trips-1) < stop) (fits : stop ≤ len) :
    start ≤ i ∧ i < stop ∧ i < len := by
  rw [advance_iff] at run
  unfold value at *
  have := Nat.mul_le_mul_right step (show k ≤ trips-1 by omega)
  omega

/-- A query for register d returns a source register and a symbolic
    increment. Substitution through a parallel edge uses only the
    predecessor bank. A missing answer means no translation is known. -/
abbrev Translation := Ir.VReg → Option (Ir.VReg × Poly)

def identity : Translation := fun x => some (x,.const 0)

def transfer : Action → Translation
  | .atom (.set a) => fun d =>
    if a.dst != d then identity d else
    match a.src, a.expr with
    | .low v, _ => identity v
    | .compute, .mov _ x => identity x
    | .compute, .imm .add64 x k =>
      if k < 0x80000000 then some (x,.const k.toNat) else none
    | _,_ => none
  | .atom (.edge e) => fun d =>
    match (e.params.toList.zip e.args.toList).reverse.lookup d with
    | some v => identity v
    | none => identity d
  | .cfg | .effect _ | .counted _ | .packed _ => fun _ => none

def compose (a b : Translation) : Translation := fun x => do
  let (y,k) ← b x
  let (z,j) ← a y
  return (z,.plus j k)

/-- For the raw SSA interpretation increments are modulo 2^64. To use
    this answer for Nat arithmetic the client must also prove no wrap.
    A symbolic count in this interpretation denotes an exact visit count. -/
def affine : KleeneSummary (Option Translation) where
  zero := none
  one := some identity
  letter a := some (transfer a)
  seq a b := do return compose (← a) (← b)
  alt a b := match a,b with
    | none,y | y,none => y
    | some f,some g => some fun d =>
      let x := f d
      if x = g d then x else none
  star h a := some fun d => do
    let (src,k) ← (a.getD identity) d
    guard (src == d)
    return (d,.times (.trips h) k)

theorem affine_counter (h : UInt16) (a : Translation) (i : Ir.VReg) (step : Poly)
    (back : a i = some (i,step)) :
    (affine.star h (some a)).bind (· i) = some (i,.times (.trips h) step) := by
  simp [affine,back,guard]

/-- Local charges count one supplied instruction at a time. Pass a
    target-specific table for calls, allocation sites and cfg escapes. -/
def localCost (opaqueCost : Option Ir.SinterSlot → Cost Poly) : Action → Cost Poly
  | .atom _ => ⟨.const 1,.const 0⟩
  | .effect op => opaqueCost (some op)
  | .cfg | .counted _ | .packed _ => opaqueCost none

/-- Both analyses can share a traversal. -/
def product {α β : Type} (a : KleeneSummary α) (b : KleeneSummary β) :
    KleeneSummary (α × β) where
  zero := (a.zero,b.zero)
  one := (a.one,b.one)
  letter x := (a.letter x,b.letter x)
  seq x y := (a.seq x.1 y.1,b.seq x.2 y.2)
  alt x y := (a.alt x.1 y.1,b.alt x.2 y.2)
  star h x := (a.star h x.1,b.star h x.2)

/-- The least k with start + k*step ≥ stop, including empty ranges. -/
def trips (start step stop : Nat) :=
  if start < stop then (stop-start-1) / step + 1 else 0

theorem before_stop {start step stop k i : Nat} (pos : 0 < step)
    (run : Advance step start k i) : i < stop ↔ k < trips start step stop := by
  rw [advance_iff] at run
  unfold value at run
  unfold trips
  split
  · have := Nat.div_lt_iff_lt_mul (x := stop-start-1) (y := k) pos
    omega
  · omega

/-- Exact-count register relations. Every invocation of an inner star
    uses the supplied count. For non-uniform counts use a bound for costs
    and only specialize counters with a constant body translation. -/
abbrev Registers := Ir.VReg → UInt64
abbrev Relation := Registers → Registers → Prop

inductive Power (r : Relation) : Nat → Relation where
  | zero (x) : Power r 0 x x
  | succ {k x y z} : Power r k x y → r y z → Power r (k+1) x z

def relations (n : Counts) (act : Action → Relation) : KleeneSummary Relation where
  zero _ _ := False
  one := Eq
  letter := act
  seq a b x z := ∃ y, a x y ∧ b y z
  alt a b x y := a x y ∨ b x y
  star h r := Power r (n h)

def Translates (n : Counts) (r : Relation) (a : Option Translation) :=
  ∀ ⦃x y⦄, r x y → ∃ f, a = some f ∧
    ∀ ⦃d s p⦄, f d = some (s,p) → y d = x s + (p.eval n).toUInt64

private theorem power_add {r : Relation} {d : Ir.VReg} {m k : Nat} {x y : Registers}
    (move : ∀ ⦃u v⦄, r u v → v d = u d + m.toUInt64)
    (run : Power r k x y) : y d = x d + (k*m).toUInt64 := by
  induction run with
  | zero => simp
  | succ _ step ih =>
    rw [move step,ih,Nat.succ_mul]
    simp [Nat.toUInt64,UInt64.ofNat_add,UInt64.add_assoc]

/-- Composition, choice and star preserve all reported affine facts
    modulo word size. Only letter contracts are required from the IR. -/
theorem affine_sound {n : Counts} {act : Action → Relation}
    (localOk : ∀ a, Translates n (act a) (some (transfer a))) (r : SRegion) :
    Translates n ((relations n act).fold r) (affine.fold r) := by
  apply KleeneSummary.fold_sound
  constructor
  · intro _ _ h; contradiction
  · intro x y h
    change x = y at h
    subst y
    refine ⟨identity,rfl,?_⟩
    intro d s p eq
    cases eq
    simp [Poly.eval]
  · exact localOk
  · intro a b f g ha hb x z run
    obtain ⟨y,u,v⟩ := run
    obtain ⟨f,rfl,hf⟩ := ha u
    obtain ⟨g,rfl,hg⟩ := hb v
    refine ⟨compose f g,rfl,?_⟩
    intro d s p h
    simp [compose,Option.bind_eq_some_iff] at h
    obtain ⟨i,k,hk,j,l,hl,rfl,rfl⟩ := h
    rw [hg hk,hf hl]
    simp [Poly.eval,Nat.toUInt64,UInt64.ofNat_add,UInt64.add_assoc]
  · intro a b f g ha hb x y run
    rcases run with h | h
    · obtain ⟨f,rfl,hf⟩ := ha h
      cases g with
      | none => exact ⟨f,rfl,hf⟩
      | some g =>
        refine ⟨_,rfl,?_⟩
        intro d s p hp
        apply hf
        dsimp only at hp
        split at hp <;> grind
    · obtain ⟨g,rfl,hg⟩ := hb h
      cases f with
      | none => exact ⟨g,rfl,hg⟩
      | some f =>
        refine ⟨_,rfl,?_⟩
        intro d s p hp
        apply hg
        dsimp only at hp
        split at hp <;> grind
  · intro l a f ha x y run
    refine ⟨_,rfl,?_⟩
    intro d s p hp
    simp [guard,Option.bind_eq_some_iff] at hp
    obtain ⟨src,k,back,rfl,rfl,rfl⟩ := hp
    apply power_add (r := a) (m := k.eval n) (k := n l) _ run
    intro u v step
    obtain ⟨g,rfl,hg⟩ := ha step
    exact hg back

/-! Guarded natural recurrences. The incoming edge must establish the
    half-open guard on *each* traversal. A modular ADD alone does not
    imply a lower bound. Unrecognized paths lose all register facts. -/
namespace Guarded
open Sinter.Ir

inductive Term where
  | reg (v : VReg) (k : Nat)
  | lit (w : UInt64)
  | ult (x y : VReg)
  | top
  deriving DecidableEq, Inhabited

abbrev Map := VReg → Term

def Term.add (n : Nat) : Term → Term
  | .reg x k => .reg x (k+n)
  | .lit w => .lit (w + n.toUInt64)
  | .ult x y => if n = 0 then .ult x y else .top
  | .top => .top

def subst (a : Map) : Term → Term
  | .reg x n => (a x).add n
  | .ult x y => if a x = .reg x 0 ∧ a y = .reg y 0 then .ult x y else .top
  | t => t

def idMap : Map := fun x => .reg x 0
def forget : Map := fun _ => .top

def Tracks (a : Map) (x y : Registers) : Prop :=
  ∀ d, match a d with
    | .reg v k => y d = x v + k.toUInt64
    | .lit w => y d = w
    | .ult v w => y d = evalCmp .ult false (x v) (x w)
    | .top => True

theorem id_ok (x : Registers) : Tracks idMap x x := by
  intro d
  simp [idMap]

theorem Tracks.reg {a x y d v k} (t : Tracks a x y) (h : a d = .reg v k) :
    y d = x v + k.toUInt64 := by simpa only [h] using t d

theorem Tracks.lit {a x y d w} (t : Tracks a x y) (h : a d = .lit w) :
    y d = w := by simpa only [h] using t d

theorem Tracks.keep {a x y d} (t : Tracks a x y) (h : a d = .reg d 0) :
    y d = x d := by simpa using t.reg h

theorem Tracks.ult {a x y d v w} (t : Tracks a x y) (h : a d = .ult v w) :
    y d = evalCmp .ult false (x v) (x w) := by simpa only [h] using t d

theorem Tracks.seq {a b x y z} (s : Tracks a x y) (t : Tracks b y z) :
    Tracks (fun d => subst a (b d)) x z := by
  intro d
  dsimp only
  cases e : b d with
  | top => trivial
  | lit => exact t.lit e
  | ult u v =>
    by_cases h : a u = .reg u 0 ∧ a v = .reg v 0
    · simp [subst,h,t.ult e,s.keep h.1,s.keep h.2]
    · simp [subst,h]
  | reg v k =>
    have r := s v
    rw [t.reg e]
    cases f : a v <;> simp [subst,Term.add,f,Nat.toUInt64,UInt64.ofNat_add,UInt64.add_assoc] at r ⊢
    all_goals first | simp [r,UInt64.add_assoc]; done | by_cases z : k = 0 <;> simp [z,r]

structure Summary where
  out : Map
  stride : Option Nat := none

def close (i : VReg) (cap : Nat) (a : Summary) : Option Nat :=
  match a.out i with
  | .reg v k => if v = i ∧ cap + k ≤ 2^64 then some k else none
  | _ => none

variable (letter : Action → Map) (i : VReg) (cap : Nat)

def domain : KleeneSummary Summary where
  zero := ⟨forget,none⟩
  one := ⟨idMap,none⟩
  letter a := ⟨letter a,none⟩
  seq a b := ⟨fun d => subst a.out (b.out d),none⟩
  alt a b := ⟨fun d => if a.out d = b.out d then a.out d else .top,none⟩
  star _ a := ⟨forget,close i cap a⟩

def paths : KleeneSummary Relation where
  zero _ _ := False
  one := Eq
  letter a := Tracks (letter a)
  seq a b x z := ∃ y, a x y ∧ b y z
  alt a b x y := a x y ∨ b x y
  star _ a x y := ∃ k, Power (fun u v => (u i).toNat < cap ∧ a u v) k x y

def Covers (j : VReg) (r : Relation) (a : Summary) :=
  ∀ ⦃x y⦄, r x y → Tracks a.out x y ∧ ∀ c, a.stride = some c →
    ∃ k, Advance c (x j).toNat k (y j).toNat

theorem sound (r : SRegion) :
    Covers i ((paths letter i cap).fold r) ((domain letter i cap).fold r) := by
  apply KleeneSummary.fold_sound
  constructor
  · intro x y h; contradiction
  · intro x y h
    change x = y at h
    subst y
    exact ⟨id_ok _,fun _ e => by contradiction⟩
  · intro a x y h; exact ⟨h,fun _ e => by contradiction⟩
  · intro a b f g ha hb x z run
    obtain ⟨y,l,r⟩ := run
    exact ⟨(ha l).1.seq (hb r).1,fun _ e => by contradiction⟩
  · intro a b f g ha hb x y run
    refine ⟨?_,fun _ e => by contradiction⟩
    intro d
    dsimp only [domain]
    by_cases eq : f.out d = g.out d
    · rw [ite_eq_left eq]
      rcases run with h|h
      · exact (ha h).1 d
      · rw [eq]; exact (hb h).1 d
    · rw [ite_eq_right eq]; trivial
  · intro h a f ha x y run
    refine ⟨fun _ => trivial,?_⟩
    intro c eq
    change close i cap f = some c at eq
    unfold close at eq
    split at eq <;> try contradiction
    rename_i v k e
    split at eq <;> try contradiction
    rename_i test
    obtain ⟨rfl,bound⟩ := test
    cases eq
    obtain ⟨count,hk⟩ := run
    refine ⟨count,?_⟩
    induction hk with
    | zero => exact .initial
    | @succ j x y z _ step ih =>
      obtain ⟨inside,act⟩ := step
      rw [(ha act).1.reg e,UInt64.toNat_add]
      have small : c < 2^64 := by omega
      rw [show c.toUInt64.toNat = c by simp [Nat.toUInt64, Nat.mod_eq_of_lt small],
        Nat.mod_eq_of_lt (by omega)]
      exact .next ih

theorem interval {x y : Registers} {r : SRegion} {c : Nat}
    (h : ((domain letter i cap).fold r).stride = some c)
    (path : (paths letter i cap).fold r x y) :
    (x i).toNat ≤ (y i).toNat ∧ ∃ k, (y i).toNat = (x i).toNat + k*c := by
  obtain ⟨k,run⟩ := (sound letter i cap r path).2 c h
  have eq := (advance_iff ..).mp run
  unfold value at eq
  exact ⟨by omega,k,eq⟩

end Guarded
end AlgebraicAnalysis
end Sinter.Core
