/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringSteps

/-! A single physical execution suffices for every terminating budget.
The final result alone does not give a bound on the length of the safe
prefix. Replay that prefix with the second budget to recover the bound
and, on exhaustion, retain the actual predecessor of the trap. -/
set_option autoImplicit false
set_option warningAsError true

namespace Sinter.Assurance
open Ir Perceus Cert Cert.LogicalRelation

variable {m : SinterModule} {w : World} {args : AbiWords} {v : RcVal} {h : RcHeap}

theorem SafeSteps.remaining {base k s t fuel o}
    (steps : SafeSteps m base k s t) (run : runSteps fuel m s = some o) :
    ∃ n, fuel = k + n ∧ runSteps n m t = some o := by
  induction steps generalizing fuel with
  | zero => exact ⟨fuel,(Nat.zero_add _).symm,run⟩
  | step edge _ _ ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [runSteps,edge] at run
      obtain ⟨n,eq,last⟩ := ih run
      exact ⟨n,by omega,last⟩

/-- Transport safety and decoding to a run which may use less fuel.
This works for any number of guest arenas and for either terminal path. -/
theorem Run.replay {r t : Run} (safe : r.safe m) (decoded : r.decoded v h)
    (args : r.args = t.args) (world : r.initial = t.initial) (exec : t.exec m) :
    t.safe m ∧ t.decoded v h := by
  obtain ⟨s,init,trace⟩ := safe
  unfold Run.exec at exec
  rw [← args,← world,Run.entered init] at exec
  unfold Run.safe Run.safeWith Run.decoded
  rw [← args,← world]
  unfold Run.decoded at decoded
  cases a : r.result <;> rw [a] at trace decoded
  · obtain ⟨k,u,_,steps,ret⟩ := trace
    obtain ⟨n,eq,last⟩ := steps.remaining exec
    cases n with
    | zero => contradiction
    | succ n =>
      rw [runSteps,ret] at last
      cases b : t.result <;> rw [b] at last
      · obtain ⟨word,views,log⟩ := StepOutcome.returned.inj (Option.some.inj last)
        rw [← word,← views,← log]
        exact ⟨⟨s,init,k,u,by omega,steps,ret⟩,decoded⟩
      · cases last
  · obtain ⟨k,u,z,_,steps,edge,oom,trap⟩ := trace
    obtain ⟨n,eq,last⟩ := steps.remaining exec
    cases n with
    | zero => contradiction
    | succ n =>
      rw [runSteps,edge] at last
      cases n with
      | zero => contradiction
      | succ n =>
        simp only [runSteps,trap] at last
        cases b : t.result <;> rw [b] at last
        · cases last
        · obtain ⟨_,views,log⟩ := StepOutcome.trapped.inj (Option.some.inj last)
          rw [← views,← log]
          exact ⟨⟨s,init,k,u,z,by omega,steps,edge,oom,trap⟩,decoded⟩

/-- At a fixed call the two dynamic obligations are equivalent to one
physical run. Execution follows from the safe trace itself. -/
theorem Run.physical_iff :
    (∃ r : Run, r.args = args ∧ r.initial = w ∧ r.safe m ∧ r.decoded v h) ↔
    (∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec m) ∧
      ∀ t : Run, t.args = args → t.initial = w → t.exec m → t.safe m ∧ t.decoded v h := by
  constructor
  · rintro ⟨r,a,b,safe,dec⟩
    exact ⟨⟨r,a,b,Run.exec_of_safe safe⟩,fun t c d =>
      Run.replay safe dec (a.trans c.symm) (b.trans d.symm)⟩
  · rintro ⟨⟨r,a,b,exec⟩,all⟩
    exact ⟨r,a,b,all r a b exec⟩

end Sinter.Assurance
