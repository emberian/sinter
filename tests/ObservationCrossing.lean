-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationCrossing

/-! A saturating counter can be observed on even counts and started
    on odd counts. Both crossings are available at exhaustion. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.CrossingTest
open Sinter.Core.Omni Sinter.Towers Trjitt.SkewSpan Crossing

abbrev attempts : Comp where
  State := Nat
  Run x y := {n : Nat // x - n = y}
  stay _ := ⟨0,rfl⟩
  seq p q := ⟨p.val+q.val,by rw [← Nat.sub_sub,p.property,q.property]⟩
  stay_seq p := Subtype.ext (Nat.zero_add _)
  seq_stay p := rfl
  assoc _ _ _ := Subtype.ext (Nat.add_assoc ..)

def bill : Effect attempts Bill where
  none := .idle
  add := Grade.seq
  none_add := Grade.idle_seq
  add_none := Grade.seq_idle
  of p := ⟨[],p.val⟩
  of_seq _ _ := rfl

def phased : Skew attempts attempts where
  B := attempts
  up := ⟨id,id,fun _ => rfl,fun _ _ => rfl⟩
  down := ⟨id,id,fun _ => rfl,fun _ _ => rfl⟩
  RealizePt := {n : Nat // n % 2 = 1 ∨ n = 0}
  ObservePt := {n : Nat // n % 2 = 0}
  realizeAt := Subtype.val
  observeAt := Subtype.val

abbrev free : Test attempts := anyRun attempts
abbrev remaining : attempts.State → Nat := id

/-- A successful advance must be distinguished from an unsuccessful
    attempt at exhaustion, even though both have the same bill. -/
def bit : History attempts remaining remaining Bool where
  kept := fun {x _} p b => p.val ≤ 1 ∧ b = decide (0 < x ∧ p.val = 1)
  read b y := if b then y + 1 else y
  correct := by
    rintro x y p _ ⟨h,rfl⟩
    have eq : x - p.val = y := p.property
    change (if decide (0 < x ∧ p.val = 1) then y + 1 else y) = x
    split <;> simp_all <;> omega

theorem observes : phased.Observes (permit (fun k => free k ∧ bit.ready k) bill 1) := by
  intro _ z f
  change Nat at z
  by_cases h : z % 2 = 0
  · exact ⟨⟨z,h⟩,f,attempts.stay z,⟨⟨trivial,_,Nat.zero_le _,rfl⟩,rfl,Nat.zero_le _⟩,rfl⟩
  let k : attempts.Run z (z-1) := ⟨1,rfl⟩
  exact ⟨⟨z-1,by omega⟩,attempts.seq f k,k,⟨⟨trivial,_,Nat.le_refl _,rfl⟩,rfl,Nat.le_refl _⟩,rfl⟩

theorem realizes : phased.Realizes (permit free bill 1) := by
  intro _ z f
  change Nat at z
  by_cases h : z % 2 = 1 ∨ z = 0
  · exact ⟨⟨z,h⟩,f,attempts.stay z,⟨trivial,rfl,Nat.zero_le _⟩,rfl⟩
  let k : attempts.Run z (z-1) := ⟨1,rfl⟩
  exact ⟨⟨z-1,by omega⟩,attempts.seq f k,k,⟨trivial,rfl,Nat.le_refl _⟩,rfl⟩

abbrev later : Deferred (fun n : Nat => n % 2) (fun _ => Nat)
    (fun n q => n + q) Nat :=
  ⟨id,fun _ n q => n + q,fun _ _ => rfl⟩

abbrev original (n : Nat) : OmniTree NondetE Nat := .ret n
abbrev choose (v : Nat) : OmniTree NondetE Nat := trigger (v+1)
abbrev finish (_ _ a : Nat) : OmniTree NondetE Nat := .ret a
abbrev adaptive := later.serve (Plan.fallback original later.pack) choose finish

/-- The nondeterministic query is selected using the historic parity.
    Its reply remains available to an unrestricted continuation. -/
theorem historic (r : phased.RealizePt) {z : Nat} (f : attempts.Run r.val z) :
    ∃ (c : Cut phased (permit free bill 1) r f) (h : Bool), bit.kept c.suffix h ∧
      (bill.of c.path).trace = (bill.of f).trace ∧
      (bill.of c.path).cost ≤ (bill.of f).cost + 1 ∧
      Answers ((choose (z % 2)).bind fun q => .ret (z + q)) id
        (adaptive.run (bit.read h c.point.val)) :=
  report (I := phased) (P := free) (e := bill) (i := 1) adaptive bit remaining
    (fun _ => rfl) rfl observes r f

/-- A successful report does not authorize an immediate resumption.
    At two the machine must run at least one more charged step. -/
theorem cannotResumeNow : ¬ phased.Realizes (permit free bill 0) := by
  intro sim
  obtain ⟨r,_,k,ok,_⟩ := sim ⟨2,rfl⟩ (attempts.stay 2)
  have eq : 2 - k.val = r.val := k.property
  have le : k.val ≤ 0 := ok.2.2
  have odd : r.val % 2 = 1 ∨ r.val = 0 := r.property
  omega

/-- Recovering a previous count of one leaves the cursor at zero.
    No run from that cut restores the old state. -/
theorem cannotRewind (c : Cut phased (permit free bill 1) ⟨1,.inl rfl⟩ (attempts.stay 1))
    {h} (saved : bit.kept c.suffix h) :
    bit.read h c.point.val = 1 ∧ ¬ Nonempty (attempts.Run c.point.val 1) := by
  refine ⟨bit.correct saved,?_⟩
  rintro ⟨n,p⟩
  have eq : 1 - c.suffix.val = c.point.val := c.suffix.property
  have even : c.point.val % 2 = 0 := c.point.property
  change c.point.val - n = 1 at p
  omega

/-- Identical final states, equal bills and equal public traces still
    need different answers. The one-bit history is doing essential work. -/
theorem finalStateInsufficient :
    ¬ ∃ a : History attempts remaining remaining Unit,
      ∀ {x y} (p : attempts.Run x y), permit free bill 1 p → a.ready p := by
  rintro ⟨a,usable⟩
  obtain ⟨⟨⟩,h⟩ := usable (x := 0) (y := 0) ⟨1,rfl⟩ ⟨trivial,rfl,Nat.le_refl _⟩
  obtain ⟨⟨⟩,k⟩ := usable (x := 1) (y := 0) ⟨1,rfl⟩ ⟨trivial,rfl,Nat.le_refl _⟩
  have zero : a.read () 0 = 0 := a.correct h
  have one : a.read () 0 = 1 := a.correct k
  exact Nat.zero_ne_one (zero.symm.trans one)

/-- Even with both requested runs empty, both advances can be necessary.
    Observation from three reaches two, and resumption then reaches one. -/
theorem twoCharges :
    ∃ (c : Cut phased (permit free bill 1) ⟨3,.inl rfl⟩ (attempts.stay 3))
      (d : Cut (converse phased) (permit free bill 1) c.point (attempts.stay c.point.val)),
      c.point.val = 2 ∧ d.point.val = 1 ∧
      (bill.of (attempts.seq c.path d.path)).cost = 2 := by
  obtain ⟨c,_,_,_,_,_⟩ := historic ⟨3,.inl rfl⟩ (attempts.stay 3)
  obtain ⟨d,_,upper⟩ := c.resume_bill (t := bill) (j := 1) (Q := free)
    rfl rfl realizes (fun _ _ _ => ⟨rfl,Nat.le_refl _⟩) (attempts.stay c.point.val)
  have even : c.point.val % 2 = 0 := c.point.property
  have odd : d.point.val % 2 = 1 ∨ d.point.val = 0 := d.point.property
  have fst : 3 - c.path.val = c.point.val := c.path.property
  have snd : c.point.val - d.path.val = d.point.val := d.path.property
  change c.path.val + d.path.val ≤ 0 + 0 + (1+1) at upper
  refine ⟨c,d,?_,?_,?_⟩
  · omega
  · omega
  · change c.path.val + d.path.val = 2
    omega

/-- Two binary records can be summarized by the number of successful
    decrements. Their product has four symbols. Three suffice. -/
def successes : Bool × Bool → Fin 3
  | (true,true) => 2
  | (false,false) => 0
  | _ => 1

def twice : History attempts remaining remaining (Fin 3) :=
  (bit.comp bit).recode successes (fun n y => y + n.val) (by
    rintro _ y _ ⟨b,c⟩ _
    change y + (successes (b,c)).val =
      (if b then (if c then y+1 else y)+1 else if c then y+1 else y)
    cases b <;> cases c <;> rfl)

theorem twiceReady :
    ComposableTests (permit (fun k => free k ∧ bit.ready k) bill 1)
      (permit (fun k => free k ∧ bit.ready k) bill 1)
      (permit (fun k => free k ∧ twice.ready k) bill 2) := by
  intro x y z f g hf hg
  obtain ⟨⟨ok,h,saved⟩,sil,cost⟩ := History.permit_comp bit bit
    (P := free) (Q := free) (W := free) (e := bill) rfl
    (fun _ _ _ _ => trivial) f g hf hg
  exact ⟨⟨ok,successes h,h,saved,rfl⟩,sil,cost⟩

theorem threeSymbolsSuffice {x y} (p : attempts.Run x y) (ok : permit free bill 2 p) :
    twice.ready p := by
  have bound : p.val ≤ 2 := ok.2.2
  have eq : x - p.val = y := p.property
  let f : attempts.Run x (x - p.val / 2) := ⟨p.val / 2,rfl⟩
  let g : attempts.Run (x - p.val / 2) y := ⟨p.val - p.val / 2,by
    change x - p.val / 2 - (p.val - p.val / 2) = y
    rw [Nat.sub_sub, Nat.add_sub_of_le (Nat.div_le_self _ _), eq]⟩
  have hf : f.val ≤ 1 := by change p.val / 2 ≤ 1; omega
  have hg : g.val ≤ 1 := by change p.val - p.val / 2 ≤ 1; omega
  have whole : attempts.seq f g = p := Subtype.ext (by
    change p.val / 2 + (p.val - p.val / 2) = p.val
    exact Nat.add_sub_of_le (Nat.div_le_self _ _))
  rw [← whole]
  exact (twiceReady f g ⟨⟨trivial,_,hf,rfl⟩,rfl,hf⟩ ⟨⟨trivial,_,hg,rfl⟩,rfl,hg⟩).1.2

/-- One bit cannot cover two attempts. All three origins 0, 1 and 2
    can reach the same final count via the same number of attempts. -/
theorem twoSymbolsFail :
    ¬ ∃ a : History attempts remaining remaining Bool,
      ∀ {x y} (p : attempts.Run x y), permit free bill 2 p → a.ready p := by
  rintro ⟨a,usable⟩
  obtain ⟨b,h⟩ := usable (x := 0) (y := 0) ⟨2,rfl⟩ ⟨trivial,rfl,Nat.le_refl _⟩
  obtain ⟨c,k⟩ := usable (x := 1) (y := 0) ⟨2,rfl⟩ ⟨trivial,rfl,Nat.le_refl _⟩
  obtain ⟨d,l⟩ := usable (x := 2) (y := 0) ⟨2,rfl⟩ ⟨trivial,rfl,Nat.le_refl _⟩
  have zero : a.read b 0 = 0 := a.correct h
  have one : a.read c 0 = 1 := a.correct k
  have two : a.read d 0 = 2 := a.correct l
  cases b <;> cases c <;> cases d <;> omega

end Sinter.Core.Observation.CrossingTest
