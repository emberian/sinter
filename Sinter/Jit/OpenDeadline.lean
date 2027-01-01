-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenNetwork
import Sinter.Core.ObservationCrossing

/-! A conversion answer may outlive an opportunity to act on it. Index
the request by the machine state at issue. The host supplies the actual
machine run since then, including any waiting or publication. Network
turns count search work only. A use permission is not a linear resource
and does not implement the runtime's atomic commit or its scheduler. -/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Deadline
open Frontend Sinter.Core.Omni Sinter.Core.Observation Trjitt.SkewSpan

variable {env : KEnv} {M : Comp} {x y z : M.State}

structure Request (M : Comp) (x : M.State) where
  id : Nat
  source : M.State → KExpr
  target : KExpr
  bill : Effect M Bill
  authority : ∀ {u v}, M.Run u v → Bool
  budget : Nat

variable (q : Request M x)

/-- A matching ordinal alone cannot justify reusing a different goal
from another branch. Require the actual instantiated conversion. -/
def receipt? (s : Network env) :
    Option (PLift (CicDefEq env (q.source x) q.target)) := do
  let c ← s.certificate? q.id
  if a : c.slot.job.source c.values = q.source x then
    if b : c.slot.job.target = q.target then
      return ⟨by rw [← a,← b]; exact c.proof⟩
  none

def Allowed (p : M.Run x y) :=
  Crossing.permit (fun f => q.authority f) q.bill q.budget p

/-- Authority includes the legal lifetime of the requested operation.
No visible event may intervene and the elapsed bill must fit. -/
def admission? (s : Network env) (p : M.Run x y) :
    Option (PLift (CicDefEq env (q.source x) q.target ∧ Allowed q p)) := do
  let cert ← receipt? q s
  if a : q.authority p then
    if t : (q.bill.of p).trace = [] then
      if c : (q.bill.of p).cost ≤ q.budget then
        return ⟨cert.down,a,t,c⟩
  none

theorem admission_iff (s : Network env) (p : M.Run x y) :
    (admission? q s p).isSome ↔ (receipt? q s).isSome ∧ Allowed q p := by
  unfold admission? Allowed Crossing.permit
  cases receipt? q s <;> simp
  split <;> simp_all
  split <;> simp_all

/-- No resetting the deadline by keeping an old network snapshot. -/
theorem expired (s : Network env) (p : M.Run x y) (r : M.Run y z)
    (account : q.bill.add = Grade.seq)
    (late : q.budget < (q.bill.of p).cost) :
    admission? q s (M.seq p r) = none := by
  cases h : admission? q s (M.seq p r) with
  | none => rfl
  | some a =>
    have ok := a.down.2.2.2
    rw [q.bill.of_seq,account] at ok
    exact False.elim (Nat.not_le_of_gt late (Nat.le_trans (Nat.le_add_right _ _) ok))

/-- Report a reconstructed earlier value. No use permission follows.
The following run starts at y, even if the history recovers x exactly. -/
theorem report {H Y : Type} {late : M.State → Y}
    (history : Crossing.History M q.source late H) (p : M.Run x y)
    (h : H) (kept : history.kept p h)
    (s : Network env) (ready : (receipt? q s).isSome)
    (r : M.Run y z) (account : q.bill.add = Grade.seq) :
    CicDefEq env (history.read h (late y)) q.target ∧
      q.bill.of (M.seq p r) = Grade.seq (q.bill.of p) (q.bill.of r) := by
  rw [history.correct kept, q.bill.of_seq,account]
  exact ⟨((receipt? q s).get ready).down,rfl⟩

end Sinter.Jit.OpenNbe.Deadline
