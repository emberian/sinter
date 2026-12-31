-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Ui.ComputeRaster
import Sinter.Gpu.BinObservation

set_option autoImplicit false
namespace Sinter.Ui.Compositor
open Sinter.Gpu.AtomicBins

/-- A direct alternative for one requested pixel. This is a logical cost
    tradeoff. It scans the hit stream for each requested pixel. -/
def Frame.directPixel (f : Frame) (x y : Nat) : Option UInt32 :=
  if x < f.width.toNat ∧ y < f.height.toNat then
    if y < f.chromeHeight.toNat then some (f.banner ||| 0xFF000000)
    else
      let t := y/16 * f.cols + x/16
      if ht : t < f.tiles then
        some (UInt32.ofBitVec (direct f.hits ⟨t,ht⟩
          (f.shade (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)) f.background.toBitVec))
      else none
  else none

theorem direct_pixel {f : Frame} (valid : Valid f) {co : List (Fin f.tiles)}
    (order : co.Perm (List.finRange f.tiles)) (x y : Nat) :
    f.finePixel co x y = f.directPixel x y := by
  unfold Frame.finePixel Frame.directPixel
  split
  · split
    · rfl
    · dsimp only
      split
      · rw [read_fold (hits_fit valid) order]
      · rfl
  · rfl

open Sinter.Core.Omni Sinter.Core.Observation

/-- The caller may inspect a pixel of this frame. Placement is legal,
    but is not itself part of the answer. -/
structure PixelQuery where
  frame : Frame
  valid : Valid frame
  order : List (Fin frame.tiles)
  complete : order.Perm (List.finRange frame.tiles)
  x : Nat
  y : Nat

namespace PixelQuery

def read (i : PixelQuery) : Option UInt32 :=
  i.frame.finePixel i.order i.x i.y

variable {E : EffectSig}

/-- The alternate procedure receives the frame and pixel coordinates.
    It has no slot for the order of atomic reservations. -/
def directPlan : Plan (E := E) (fun i : PixelQuery => .ret i) read where
  Input := Frame × Nat × Nat
  project i := (i.frame,i.x,i.y)
  run i := .ret (i.1.directPixel i.2.1 i.2.2)
  correct i := Answers.pure (direct_pixel i.valid i.complete i.x i.y)

/-- A client can branch on the color or issue further commands. -/
theorem placement_irrelevant {R : Type} (i : PixelQuery)
    (o : List (Fin i.frame.tiles)) (p : o.Perm (List.finRange i.frame.tiles))
    (k : Option UInt32 → OmniTree E R) :
    k i.read = k (read {i with order := o, complete := p}) :=
  (directPlan (E := E)).frame (i := i) (j := {i with order := o, complete := p}) rfl k

end PixelQuery
end Sinter.Ui.Compositor
