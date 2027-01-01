-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenResume

/-! Backwards queries over suspended conversion tasks. Asking for a
particular result filters the forward alternatives at a cut. A successful
match returns a *sufficient premise*, never a substitution for a free
variable. A failed match or a budget miss proves nothing. -/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe
open Frontend

variable {env : KEnv} {source target : KExpr}

/-- A suspended proof of a particular conversion, indexed by the exact
    declaration table. Only the remaining subgoal survives at runtime. -/
structure Demand (env : KEnv) (source target : KExpr) where
  need : KExpr
  expected : KExpr
  close : CicDefEq env need expected → CicDefEq env source target

def Offer.forTarget? (o : Offer env source) (target : KExpr) (fuel : Nat) :
    Option (Demand env source target) := do
  let result ← checkDefEq env fuel (plug o.outer o.answer) target
  return ⟨o.need,o.expected,fun h => .trans (o.justify h) result.down⟩

/-- Try just one cut. Fuel bounds depth per comparison, not total
    allocations. The current frame grammar has at most two alternatives. -/
def Task.ask (t : Task env source) (target : KExpr) (cut fuel : Nat) :
    List (Demand env source target) :=
  (t.offers cut).filterMap (·.forTarget? target fuel)

/-- Refine a demand by another proved implication. The type prevents
    reusing a subgoal from a different caller or environment by mistake. -/
def Demand.refine (d : Demand env source target) (inner : Demand env d.need d.expected) :
    Demand env source target :=
  ⟨inner.need,inner.expected,fun h => d.close (inner.close h)⟩

/-- One step of backward chaining. The caller controls repeated steps. -/
def Demand.expand (d : Demand env source target) (cut fuel : Nat) :
    List (Demand env source target) :=
  match inspect env fuel d.need with
  | none => []
  | some t => (t.ask d.expected cut fuel).map d.refine

def Demand.try? (d : Demand env source target) (fuel : Nat) :
    Option (PLift (CicDefEq env source target)) := do
  let h ← checkDefEq env fuel d.need d.expected
  return ⟨d.close h.down⟩

end Sinter.Jit.OpenNbe

namespace Sinter.Jit.OpenNbe
open Frontend Term

/-- A future input may vary only when the derivation is uniform in that
    input. This differs from converting a fixed term in a rigid context.
    Only the residual program is computational content. -/
structure Family (env : KEnv) (I : Type) (src : I → KExpr) where
  residual : I → KExpr
  correct : ∀ i, CicDefEq env (src i) (residual i)

variable {env : KEnv} {I : Type} {src : I → KExpr}

def Family.extend (p : Family env I src) (outer : Frames) :
    Family env I (fun i => plug outer (src i)) :=
  ⟨fun i => plug outer (p.residual i), fun i => plug_congr outer (p.correct i)⟩

def Family.supply (p : Family env I src) (fuel : Nat) (i : I) : Result env (src i) :=
  .via (p.correct i) (eval env fuel (p.residual i))

/-- A checked dependency cut. Only the ordered keys and the residual
    reader are needed by the scheduler. The caller may retain an input
    of an arbitrary type, provided its projection matches the actual
    values of those keys. No independence is inferred by sampling. -/
structure Family.Support (p : Family env I src) where
  keys : List Nat
  project : I → List KExpr
  read : List KExpr → KExpr
  enough : ∀ i, p.residual i = read (project i)

namespace Family.Support
variable {p : Family env I src}

theorem agree (a : Support p) {i j : I} (same : a.project i = a.project j) :
    p.residual i = p.residual j := by
  rw [a.enough i, a.enough j, same]

/-- Additional outer frames are fixed independently of the input. -/
def extend (a : Support p) (outer : Frames) : Support (p.extend outer) where
  keys := a.keys
  project := a.project
  read vs := plug outer (a.read vs)
  enough i := congrArg (plug outer) (a.enough i)

end Family.Support

/-- Ordinary unary clients keep the original slot. -/
def Family.live {f : KExpr → KExpr} (p : Family env KExpr f) (id : Nat) :
    Family.Support p where
  keys := [id]
  project x := [x]
  read xs := p.residual (xs.headD default)
  enough _ := rfl

/-- Discard all dependencies only with a proof for every possible input. -/
def Family.constant (p : Family env I src) (v : KExpr)
    (h : ∀ i, p.residual i = v) : Family.Support p where
  keys := []
  project _ := []
  read _ := v
  enough := h

namespace NatPrefix

private theorem staged (lo : Nat) (xs : List Nat) (tail : Neutral) :
    run lo tail xs = if xs.all (Nat.ble lo) then
      .inr (.push tail (.all .zero ty (predicate lo))) else .inl (.scalar false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : Nat.ble lo x <;> simp [run, h, ih]

/-- Inspect a fixed prefix once. No applied query scans that prefix,
    even when successive calls supply different tails. -/
def prepare (env : KEnv) (lo : Nat) (xs : List Nat) :
    Family env KExpr (fun e => source xs lo (.head (.blocked e))) :=
  if h : xs.all (Nat.ble lo) then
    ⟨fun e => all .zero ty e (predicate lo), fun e => by
      have ok := run_sound env lo (.head (.blocked e)) xs
      rw [staged,ite_eq_left h] at ok
      exact ok⟩
  else
    ⟨fun _ => bool false, fun e => by
      have ok := run_sound env lo (.head (.blocked e)) xs
      rw [staged,ite_eq_right h] at ok
      exact ok⟩

/-- Compute the dependency at the same static prefix test as prepare.
    A rejecting prefix determines the answer for every future suffix.
    A passing prefix retains exactly the suffix key. -/
def schedule (env : KEnv) (lo : Nat) (xs : List Nat) (suffix : Nat) :
    Family.Support (prepare env lo xs) :=
  if h : xs.all (Nat.ble lo) then
    { keys := [suffix]
      project := fun e => [e]
      read := fun vs => all .zero ty (vs.headD default) (predicate lo)
      enough := fun _ => by rw [prepare, dite_eq_left h]; rfl }
  else
    (prepare env lo xs).constant (bool false) (fun _ => by rw [prepare, dite_eq_right h])

theorem schedule_keys (env : KEnv) (lo : Nat) (xs : List Nat) (suffix : Nat) :
    (schedule env lo xs suffix).keys =
      if xs.all (Nat.ble lo) then [suffix] else [] := by
  unfold schedule
  split <;> rfl

end NatPrefix
end Sinter.Jit.OpenNbe
