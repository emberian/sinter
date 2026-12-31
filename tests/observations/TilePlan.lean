-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Gpu.TilePlan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Sinter.Gpu.TilePlan.Tests
open Sinter.Ui Sinter.Ui.Compositor Sinter.Core.Omni Sinter.Core.Observation

-- An order-sensitive client and a differently initialized client.
private def digits : Client 2 Nat Nat := ⟨fun x h => 10*x + h.2,0⟩
private def sum : Client 2 Nat Nat := ⟨fun x h => x + h.2,100⟩
private def stream : AtomicBins.Hits 2 Nat :=
  [(0,3),(1,9),(1,8),(1,7),(0,4),(1,6),(1,2),(1,5)]

private def sparse : Batch 2 Nat Nat :=
  ⟨⟨stream,0,[digits,sum,digits]⟩,8,2,3,rfl,by decide +kernel,rfl⟩

-- A third request reuses the same two stored hits. One fewer slot
-- forces the slower strategy without changing the observations.
theorem capacity :
    sparse.useShared 2 = true ∧ sparse.useShared 1 = false ∧
    sparse.run 2 = ⟨[34,107,34],⟨8,2,6⟩⟩ ∧
    sparse.run 1 = ⟨[34,107,34],⟨24,0,0⟩⟩ := by decide +kernel

private def dense : Batch 2 Nat Nat :=
  ⟨⟨stream,1,[digits,sum,digits]⟩,8,6,3,rfl,by decide +kernel,rfl⟩

-- Identical stream and request count, different occupancy.
theorem occupancy :
    dense.useShared 100 = false ∧ (dense.run 100).work.total = 24 ∧
    (share dense.task).work.total = 32 := by decide +kernel

private def tie : Batch 2 Nat Nat :=
  ⟨⟨stream.take 6,0,[digits,sum]⟩,6,2,2,by decide +kernel,by decide +kernel,rfl⟩

theorem breakEven :
    (share tie.task).work.total = (scan tie.task).work.total ∧
    tie.useShared 2 = false := by decide +kernel

example : (scan (σ := Nat) {sparse.task with clients := []}).work.total = 0 := by decide +kernel

-- The actual continuation contract, including any later visible commands.
example {E : EffectSig} {R : Type} (b : Batch 2 Nat Nat) (budget : Nat)
    (k : List Nat → OmniTree E R) :
    k b.task.answers = k (b.execute budget) := by
  have h := (Batch.plan (E := E) budget).correct b R k
  rw [b.plan_run] at h
  exact h


-- A device may advertise its temporary capacity only when work is
-- submitted. The same threshold must answer every capacity query.
theorem delayed_policy :
    sparse.threshold = some 2 ∧ dense.threshold = none ∧ tie.threshold = none ∧
    (∀ cap, dense.useShared cap = tie.useShared cap) ∧
    ¬ (∀ cap, sparse.useShared cap = dense.useShared cap) := by
  exact ⟨rfl,rfl,rfl,(dense.threshold_iff tie).mp rfl,
    fun h => absurd ((sparse.threshold_iff dense).mpr h) (by decide +kernel)⟩

example {E : EffectSig} (cap : Nat) :
    let p := (Batch.dispatch (E := E) (n := 2) (α := Nat) (σ := Nat) cap).delayed
    p.run (p.project sparse) = .ret [34,107,34] := by
  dsimp only
  rw [sparse.delayed_eq, sparse.execute_eq, sparse.result]
  rfl

private def rect (x0 x1 color : UInt32) : DrawCmd32 :=
  {kind := .solidRect,x0,y0 := 0,x1,y1 := 16,rgba := color}

private def frame : Frame :=
  {width := 32,height := 16,chromeHeight := 1,banner := 0,background := 0
   tape := #[rect 0 16 0xFF000011, rect 16 32 1, rect 16 32 2, rect 16 32 3,
             rect 0 8 0xFF000022, rect 16 32 4, rect 16 32 5, rect 16 32 6]}

private theorem valid : Valid frame := by constructor <;> decide +kernel
private def tile : Fin frame.tiles := ⟨0,by decide +kernel⟩
private def pixels : Pixels frame tile :=
  {queries := [
      ⟨2,2,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
      ⟨9,2,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
      ⟨2,2,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩]
   total := 8, occupancy := 2, total_eq := by decide +kernel, occupancy_eq := by decide +kernel}

-- Later paint covers only the left half of the first tile.
example : (pixels.batch valid).useShared 2 = true ∧
    pixels.render valid 2 = [some 0xFF000022,some 0xFF000011,some 0xFF000022] ∧
    pixels.render valid 0 = pixels.render valid 2 := by decide +kernel

#print axioms share_spec
#print axioms Batch.optimal
#print axioms Pixels.render_eq
end Sinter.Gpu.TilePlan.Tests
