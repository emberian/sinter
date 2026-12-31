/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionIR

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sinter.Core
open Sinter.Ir

/-- An analysis provides a postcondition, an inductive subset of the
incoming facts at a loop, and a scope extension for preheader bindings. -/
structure Analysis (F : Type) where
  Holds : F → Cache → ExecState → Prop
  post : F → SRegion → F
  invariant : F → SRegion → F
  enter : F → Expr → F
  post_ok : ∀ {m ρ s t n k f r}, Holds f ρ s →
    evalRegion m ρ r n s = some (k,.next t) → Holds (post f r) ρ t
  initial : ∀ {f ρ s} r, Holds f ρ s → Holds (invariant f r) ρ s
  inductiveStep : ∀ {m ρ s t n k f r}, Holds (invariant f r) ρ s →
    evalRegion m ρ r n s = some (k,.next t) → Holds (invariant f r) ρ t
  enter_ok : ∀ {f ρ s} e, Holds f ρ s → Holds (enter f e) (ρ.push e s) s

def trivialAnalysis : Analysis Unit where
  Holds _ _ _ := True
  post _ _ := ()
  invariant _ _ := ()
  enter _ _ := ()
  post_ok _ _ := trivial
  initial _ _ := trivial
  inductiveStep _ _ := trivial
  enter_ok _ _ := trivial

variable {F : Type}
structure RegionPass (A : Analysis F) where
  rule : F → SRegion → Option SRegion
  sound : ∀ {f ρ s r r'}, rule f r = some r' → A.Holds f ρ s →
    ∀ m n, evalRegion m ρ r' n s = evalRegion m ρ r n s

namespace RegionPass
variable {A : Analysis F} (p : RegionPass A)

def applyAt (f : F) (r : SRegion) := (p.rule f r).getD r

theorem applyAt_ok {f : F} {s : ExecState} {ρ : Cache}
    (h : A.Holds f ρ s) (m : SinterModule) (n : Nat) (r : SRegion) :
    evalRegion m ρ (p.applyAt f r) n s = evalRegion m ρ r n s := by
  unfold applyAt
  cases e : p.rule f r with
  | none => rfl
  | some r' => exact p.sound e h m n

/-- Bottom up for rewrites, forward for facts. In particular a sibling
sees the postcondition of the original subtree. -/
def visit (f : F) : SRegion → SRegion
  | .seq a b => p.applyAt f (.seq (visit f a) (visit (A.post f a) b))
  | .join h a b => p.applyAt f (.join h (visit f a) (visit (A.post f a) b))
  | .branch c y z os => p.applyAt f (.branch c (visit f y) (visit f z) os)
  | .switch i xs d os =>
    p.applyAt f (.switch i (xs.map fun x => visit f x) (visit f d) os)
  | .loop h ps xs b os =>
    p.applyAt f (.loop h ps xs (visit (A.invariant f b) b) os)
  | .letVal e b => p.applyAt f (.letVal e (visit (A.enter f e) b))
  | .step a => p.applyAt f (.step a)
  | .linear c => p.applyAt f (.linear c)
  | .effect op => p.applyAt f (.effect op)
  | .cfg => p.applyAt f .cfg
  | .counted l => p.applyAt f (.counted l)
  | .packed pair => p.applyAt f (.packed pair)
termination_by r => sizeOf r

theorem bind_congr {x : Result} {u v : Run}
    (h : ∀ k s, x = some (k,.next s) → u k s = v k s) :
    thenRun x u = thenRun x v := by
  match x with
  | none | some (_,.returned ..) | some (_,.trapped ..) => rfl
  | some (k,.next s) => exact h k s rfl

theorem visit_sound (m : SinterModule) (r : SRegion) (f : F) (ρ : Cache)
    (n : Nat) (s : ExecState) (h : A.Holds f ρ s) :
    evalRegion m ρ (p.visit f r) n s = evalRegion m ρ r n s := by
  induction ρ, r using evalRegion.induct generalizing f n s <;>
    rw [visit,applyAt_ok _ h]
  case case4 ρ a b ia ib =>
    simp only [evalRegion,ia _ _ _ h]
    exact bind_congr fun k t ht => ib _ _ _ (A.post_ok h ht)
  case case5 ρ c y z os iy iz =>
    simp only [evalRegion,iy _ _ _ h,iz _ _ _ h]
  case case6 ρ i xs d os ix id =>
    simp only [evalRegion,Array.getElem?_map]
    cases e : xs[(rdReg s.regs i).toNat]? with
    | none => exact id _ _ _ h
    | some a =>
      obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp e
      exact ix _ (Array.getElem_mem ha) _ _ _ h
  case case7 ρ l a b ia ib =>
    simp only [evalRegion,ia _ _ _ h]
    apply bind_congr
    intro k t ht
    simp only [ib _ _ _ (A.post_ok h ht)]
  case case8 ρ l ps xs b os ih =>
    rw [evalRegion,evalRegion]
    suffices ∀ j k t, A.Holds (A.invariant f b) ρ t →
        iterate l (evalRegion m ρ (p.visit (A.invariant f b) b)) j k t =
        iterate l (evalRegion m ρ b) j k t from this _ _ _ (A.initial _ h)
    intro j
    induction j with
    | zero => intros; rfl
    | succ j ij =>
      intro k t ht
      simp only [iterate,ih _ _ _ ht]
      apply bind_congr
      intro k' u hu
      simp only [ij _ _ (A.inductiveStep ht hu)]
  case case9 ρ e b ih =>
    rw [evalRegion,evalRegion]
    exact ih s _ _ _ (A.enter_ok e h)

end RegionPass
end Sinter.Core
