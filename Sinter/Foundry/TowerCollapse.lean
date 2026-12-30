/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.FutamuraSpecialize

/-! Staging across a language boundary. Substitute the lower
interpreter under *each* quote, including under suspended meta
continuations. A lower stage need not define a binary encoding. -/
set_option autoImplicit false
namespace Sinter.Foundry
open Core

variable {P A B : Type}

def Staged.splice (low : A → Staged B) : Staged A → Staged B
  | .quote a => low a
  | .metaLet v f => .metaLet v fun k => (f k).splice low
  | .metaIf b y n => .metaIf b (y.splice low) (n.splice low)
  | .seq a b => .seq (a.splice low) (b.splice low)
  | .branch r a b => .branch r (a.splice low) (b.splice low)
  | .join h env a b => .join h env (a.splice low) (b.splice low)
  | .loop h ps b => .loop h ps (b.splice low)

theorem Staged.splice_sound (low : A → Staged B) (sem : B → Run) (t : Staged A) :
    (t.splice low).run sem = t.run (fun a => (low a).run sem) := by
  induction t <;> simp only [splice,run, *]

def compose (high : P → Staged A) (low : A → Staged B) : P → Staged B :=
  fun p => (high p).splice low

def towerCollapse (high : P → Staged A) (low : Interpreter A) (p : P) : SRegion :=
  futamuraSpecialize (compose high low) p

/-- The reference runs one lower interpreter per high-level instruction.
The residual type contains neither the high signature nor the middle one. -/
theorem towerCollapse_sound (high : P → Staged A) (low : Interpreter A) (p : P) :
    Pure (towerCollapse high low p) ∧ ∀ i : Input,
      evalObject (towerCollapse high low p) i =
        (high p).run (fun a => (low a).run (Op.run i.mod)) i.fuel i.state := by
  refine ⟨zeroResidue (compose high low) p,fun i => ?_⟩
  rw [towerCollapse,futamura1_sound,evalInterp,compose,Staged.splice_sound]

theorem threeLevels_sound (high : P → Staged A) (mid : A → Staged B)
    (low : Interpreter B) (p : P) (i : Input) :
    evalObject (towerCollapse (compose high mid) low p) i =
      (high p).run (fun a => (mid a).run (fun b => (low b).run (Op.run i.mod))) i.fuel i.state := by
  rw [(towerCollapse_sound _ _ _).2,compose,Staged.splice_sound]

end Sinter.Foundry
