-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationFanout

set_option autoImplicit false
namespace Sinter.Core.Observation.FanoutTest
open Sinter.Core.Omni

-- Commands have different reply types. The first reply determines the
-- second command and must be shared by both observers.
inductive Port where
  | ask
  | fetch (index : Bool)

abbrev E : EffectSig := ⟨Port,fun | .ask => Bool | .fetch _ => Nat⟩
def source (offset : Nat) : OmniTree E (Bool × Nat) :=
  .vis .ask fun i => .tau (.vis (.fetch i) fun v => .ret (i,v+offset))

def branch : Plan source Prod.fst where
  Input := Unit
  project _ := ()
  run _ := .vis .ask fun i => .tau (.vis (.fetch i) fun _ => .ret i)
  correct _ := answers_iff.mpr rfl

def value : Plan source Prod.snd where
  Input := Nat
  project := id
  run n := .vis .ask fun i => .tau (.vis (.fetch i) fun v => .ret (v+n))
  correct _ := answers_iff.mpr rfl

-- The paired tree issues one ask and one fetch, not one of each per plan.
theorem same_run (n : Nat) :
    (branch.pair value).run ((branch.pair value).project n) = source n := by
  exact (answers_iff.mp ((branch.pair value).correct n)).symm.trans (bind_ret _)

-- Emit actual code for the dependent zipper and exercise both reply paths.
def simulate (i : Bool) (v n : Nat) : Option (Bool × Nat) :=
  match (branch.pair value).run ((branch.pair value).project n) with
  | .vis .ask k =>
    match k i with
    | .tau (.vis (.fetch j) next) =>
      if j == i then
        match next v with
        | .ret x => some x
        | _ => none
      else none
    | _ => none
  | _ => none

#guard simulate true 38 4 == some (true,42)
#guard simulate false 11 9 == some (false,20)

abbrev h : Handler NondetE Unit := demonic
def pick := trigger (E := NondetE) 2

theorem resolve (n : Nat) (hn : n < 2) : Supplies h pick id (.ret n) := by
  intro s P Q imp ok
  have e : Exec h pick s n s .idle :=
    .vis (h := h) (e := 2) (a := n) (v := s) (g := .idle) (b := .idle)
      ⟨hn,rfl,rfl⟩ (.ret n s)
  exact .ret (imp n n s .idle .idle rfl ⟨rfl,Nat.le_refl _⟩ (ok.sound e))

/-- Both constants are valid refinements in isolation. They even
    have equal shapes, but they cannot come from one execution. -/
theorem incompatible :
    Supplies h pick id (.ret 0) ∧ Supplies h pick id (.ret 1) ∧
    ¬ Supplies h pick (fun x => (x,x)) (.ret (0,1)) := by
  refine ⟨resolve 0 (by decide),resolve 1 (by decide),?_⟩
  intro bad
  have safe : OmniWP h pick () (fun _ _ _ => True) := by
    exact .vis ⟨0,(),.idle,by decide,rfl,rfl⟩ (fun _ _ _ _ => .ret trivial)
  have cert := supplies_pair_iff.mp bad () safe
  obtain ⟨x,_,_,hx,hy,_⟩ := cert.sound (.ret ..)
  exact Nat.zero_ne_one (hx.symm.trans hy)

theorem compatible (n : Nat) (hn : n < 2) :
    Supplies h pick (fun x => (x,x+1)) (.ret (n,n+1)) :=
  (resolve n hn).fanout (a := id) (b := fun x => x+1)
    (Answers.pure rfl) (Answers.pure rfl)


-- Two neighboring windows overlap on the middle bit. A turn asks
-- whether to flip that bit. Both machines must use the same reply.
abbrev Bits := Bool × Bool × Bool
def left (x : Bits) := (x.1,x.2.1)
def right (x : Bits) := x.2

def flags : AgentMod Unit Bits E where
  State := Bits
  start := (false,false,true)
  turn x _ := .vis .ask fun b => .ret (x, x.1, xor x.2.1 b, x.2.2)

def lo : Feedback flags left left where
  turn x _ := .vis .ask fun b => .ret (x,x.1,xor x.2 b)
  correct _ _ := answers_iff.mpr rfl

def hi : Feedback flags right right where
  turn x _ := .vis .ask fun b => .ret (x,xor x.1 b,x.2)
  correct _ _ := answers_iff.mpr rfl

theorem overlap (x : (lo.pair hi).machine.State) :
    x.val.1.2 = x.val.2.1 := by
  obtain ⟨_,y,rfl⟩ := x
  rfl

theorem open_pair {S : Type} (h : Handler E S) :
    OpenRefines h (wrapMod id (fun x => (left x,right x)) flags) (lo.pair hi).machine :=
  (lo.pair hi).openRefines h

def advance (s : (lo.pair hi).machine.State) (b : Bool) : Option (lo.pair hi).machine.State :=
  match (lo.pair hi).turn s () with
  | .vis .ask k =>
    match k b with
    | .ret (_,next) => some next
    | _ => none
  | _ => none

#guard (advance (lo.pair hi).machine.start true).map Subtype.val ==
  some ((false,true),(true,true))
#guard ((advance (lo.pair hi).machine.start true).bind fun x => advance x true).map Subtype.val ==
  some ((false,false),(false,true))

end Sinter.Core.Observation.FanoutTest
