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

private def familyOfTest (env : KEnv) (lo : Nat) (xs : List Nat) (ok : Bool)
    (checked : ok = xs.all (Nat.ble lo)) :
    Family env KExpr (fun e => source xs lo (.head (.blocked e))) :=
  if h : ok then
    ⟨fun e => all .zero ty e (predicate lo), fun e => by
      have proof := run_sound env lo (.head (.blocked e)) xs
      rw [staged, ← checked, ite_eq_left h] at proof
      exact proof⟩
  else
    ⟨fun _ => bool false, fun e => by
      have proof := run_sound env lo (.head (.blocked e)) xs
      rw [staged, ← checked, ite_eq_right h] at proof
      exact proof⟩

private def supportOfTest (env : KEnv) (lo : Nat) (xs : List Nat) (suffix : Nat)
    (ok : Bool) (checked : ok = xs.all (Nat.ble lo)) :
    Family.Support (familyOfTest env lo xs ok checked) :=
  if h : ok then
    { keys := [suffix]
      project := fun e => [e]
      read := fun vs => all .zero ty (vs.headD default) (predicate lo)
      enough := fun _ => by rw [familyOfTest, dite_eq_left h]; rfl }
  else
    (familyOfTest env lo xs ok checked).constant (bool false)
      (fun _ => by rw [familyOfTest, dite_eq_right h])

/-- With just one known threshold, stop at the first failure. -/
def prepare (env : KEnv) (lo : Nat) (xs : List Nat) :
    Family env KExpr (fun e => source xs lo (.head (.blocked e))) :=
  familyOfTest env lo xs (xs.all (Nat.ble lo)) rfl

def schedule (env : KEnv) (lo : Nat) (xs : List Nat) (suffix : Nat) :
    Family.Support (prepare env lo xs) :=
  supportOfTest env lo xs suffix (xs.all (Nat.ble lo)) rfl

theorem schedule_keys (env : KEnv) (lo : Nat) (xs : List Nat) (suffix : Nat) :
    (schedule env lo xs suffix).keys =
      if xs.all (Nat.ble lo) then [suffix] else [] := by
  unfold schedule supportOfTest
  split <;> rfl

namespace Prepared
variable {xs : List Nat}

/-- Choose a threshold after preparation. The tail remains open. -/
def family (p : Prepared xs) (env : KEnv) (lo : Nat) :
    Family env KExpr (fun e => source xs lo (.head (.blocked e))) :=
  familyOfTest env lo xs (p.passes lo) (p.passes_eq lo)

/-- Zero still retains the tail when the prefix passes. A proof by list
induction that every natural is nonnegative would not convert a neutral. -/
def schedule (p : Prepared xs) (env : KEnv) (lo suffix : Nat) :
    Family.Support (p.family env lo) :=
  supportOfTest env lo xs suffix (p.passes lo) (p.passes_eq lo)

theorem schedule_keys (p : Prepared xs) (env : KEnv) (lo suffix : Nat) :
    (p.schedule env lo suffix).keys =
      if xs.all (Nat.ble lo) then [suffix] else [] := by
  unfold schedule supportOfTest
  rw [← p.passes_eq]
  split <;> rfl

end Prepared

end NatPrefix
end Sinter.Jit.OpenNbe
