-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Observation
import tests.observations.Client

set_option autoImplicit false
namespace Sinter.Core.Observation.Test
open Sinter.Core.Omni

abbrev Args := Nat × Nat × Nat

def batch (i : Args) : OmniTree ObservePtE (List Nat) :=
  .ret (keepBatch i.1 i.2.1 i.2.2)

/-- The source command generated this one-argument implementation and
    its equality. Use them at a boundary with effectful clients. -/
def count : Plan batch List.length where
  Input := Nat
  project := Prod.fst
  run n := .ret (directCount_core n)
  correct i := Answers.pure
    (congrFun (congrFun (congrFun directCount_correct i.1) i.2.1) i.2.2)

def mark (n : Nat) : OmniTree ObservePtE Nat := .vis n fun _ => .ret (n+1)

def markedCount : Plan (fun i => (batch i).bind (fun xs => mark xs.length)) id :=
  count.through (v := mark) (fun xs => Answers.id (mark xs.length))

theorem late_client (n x y x' y' : Nat) {R : Type} (k : Nat → OmniTree ObservePtE R) :
    (mark (keepBatch n x y).length).bind k =
      (mark (keepBatch n x' y').length).bind k :=
  markedCount.frame (i := (n,x,y)) (j := (n,x',y')) rfl k

/-- Either strategy supplies the same client. Only the direct arm
    projects away the seed and shift. -/
def dispatch (useCount : Args → Bool) :=
  Plan.select useCount count (Plan.fallback batch List.length)

theorem branches :
    (dispatch (fun i => i.1 > 0)).project (3,8,1) = .inl (3 : Nat) ∧
    (dispatch (fun i => i.1 > 0)).project (0,8,1) = .inr ((0,8,1) : Args) := by
  exact ⟨rfl,rfl⟩

theorem dispatch_correct (useCount : Args → Bool) (i : Args) :
    Refines (observe (S := Unit)) Eq ((batch i).bind fun xs => mark xs.length)
      (((dispatch useCount).run ((dispatch useCount).project i)).bind mark) :=
  ((dispatch useCount).correct i |>.supplies observe).client mark

/-- Under the cost handler a free answer refines the charged one.
    Exact Answers deliberately distinguishes the trees. -/
def priced (n : Nat) : OmniTree CostCreditE Nat := .vis n fun _ => .ret 9

theorem free (n : Nat) : Supplies (charge (S := Unit)) (priced n) id (.ret 9) := by
  intro s P Q imp wp
  have e : Exec (charge (S := Unit)) (priced n) s 9 s ((⟨[],n⟩ : Bill).seq .idle) :=
    Exec.vis (h := charge (S := Unit)) (e := n) (k := fun _ => .ret (9 : Nat)) (a := ()) (v := s) (g := ⟨[],n⟩) (b := .idle)
      ⟨rfl,rfl⟩ (.ret 9 s)
  exact .ret (imp 9 9 s ((⟨[],n⟩ : Bill).seq .idle) .idle rfl ⟨rfl,Nat.zero_le _⟩ (wp.sound e))

theorem not_exact (n : Nat) : ¬ Answers (priced n) id (.ret 9) := by
  intro h
  have impossible := h Nat .ret
  simp [priced,OmniTree.bind] at impossible

/- A later callback can ask for either of two independent flags. -/
abbrev Flags := Bool × Bool

def flag (x : Flags) (right : Bool) := if right then x.2 else x.1

/-- For a question already known, one retained bit always suffices. -/
theorem early_choice (q : Bool) :
    ∃ save : Flags → Bool, ∀ x, save x = flag x q :=
  ⟨fun x => flag x q,fun _ => rfl⟩

/-- Without any early information, one bit cannot support both later
    choices. Any two inputs that collide must agree on both flags. -/
theorem late_choice :
    ¬ Nonempty (Deferred (fun _ : Flags => ()) (fun _ => Bool) flag Bool) := by
  rintro ⟨d⟩
  have inj : Function.Injective d.save := by
    intro x y eq
    have agree (q : Bool) : flag x q = flag y q :=
      (d.correct x q).symm.trans ((congrArg (fun b => d.read () b q) eq).trans (d.correct y q))
    exact Prod.ext (agree false) (agree true)
  have collide : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rcases collide (d.save (false,false)) (d.save (true,false)) (d.save (false,true))
    with h | h | h <;> cases inj h

/-- If the public answer already says whether the flags differ, the
    same one-bit private budget works. -/
def different (x : Flags) := xor x.1 x.2

def keepFirst : Deferred different (fun _ => Bool) flag Bool where
  save := Prod.fst
  read diff first right := if right then xor diff first else first
  correct := by rintro ⟨a,b⟩ q; cases a <;> cases b <;> cases q <;> rfl

abbrev SelectE : EffectSig := ⟨Bool, fun _ => Bool⟩
def deliver : Plan (E := SelectE) (fun x : Flags => .ret x) keepFirst.pack where
  Input := Flags
  project := keepFirst.pack
  run := .ret
  correct _ := Answers.pure rfl

theorem callback (x : Flags) {R : Type} (k : Bool → Bool → Bool → OmniTree SelectE R) :
    Answers (E := SelectE) (.vis (different x) fun q => k (different x) q (flag x q)) id
      (.vis (different x) fun q => k (different x) q (if q then xor (different x) x.1 else x.1)) :=
  (keepFirst.serve deliver (trigger (E := SelectE)) k).correct x

end Sinter.Core.Observation.Test
