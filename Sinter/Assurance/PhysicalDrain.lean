/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalDrop

/-! One bounded drain iteration for a leaf returned to an active local
lease. Neither the mark word nor the ownership word is modified. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.HeapSim.Drain
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (rd wr depth domainRow atomicRead invoke observe)
variable (v u : ArenaView)

def top := rd u ((depth v u - 1) <<< 3) ReturnABI.dropBase
def pop := wr v (domainRow u) (depth v u - 1) offWorkHead
def seg :=
  let base := top v u &&& IncineratorGc.segBaseMask
  if base != 0 then base else 256
def index :=
  let s := seg v u
  let h := pop v u
  (top v u - (s + rd h s offPayload)) >>> (rd h s offShift &&& 63)
def bit := (1 : UInt64) <<< (index v u &&& 63)
def recycle :=
  let s := seg v u
  let h := pop v u
  wr h s (rd h s offLease ||| bit v u) offLease
def finish :=
  let h := recycle v u
  wr h (domainRow u) (rd h (domainRow u) offDropSteps + 1) offDropSteps

def ready :=
  let s := seg v u
  let h := pop v u
  let header := rd h (top v u)
  let cursor := rd h s offCursor
  let addr := s + (cursor >>> 3)
  let same := evalCmp .ult false (index v u - cursor) 64
  let bits := rd h addr offOwned &&& (atomicRead h addr offMarks ^^^ IncineratorGc.allOnes)
  ((evalCmp .ult false 0 1 &&& evalCmp .ugt false (depth v u) 0) != 0) = true ∧
  (((header >>> 48) &&& 255) != 0) = false ∧
  (evalCmp .eq false (header >>> 32) arrayObjTag.toUInt64 != 0) = false ∧
  (evalCmp .eq false (rd h s offOwnerDomain <<< 8) (domainRow u) != 0) = true ∧
  ((if same != 0 then rd h s offLease else 0) != 0) = true ∧
  ((bits &&& bit v u) != 0) = true ∧
  ((evalCmp .ult false 1 1 &&& evalCmp .ugt false (depth (finish v u) u) 0) != 0) = false ∧
  (evalCmp .eq false 1 IncineratorGc.allOnes != 0) = false ∧ True

set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

theorem leaf_path :
    Allocator.trace procDrainDropsIdx [1] v u [true,false,false,true,true,true,false,false] =
      (ready v u,.ok 1 #[finish v u,u]) := by path_refl

theorem leaf {w : World} {h : RcHeap} {ρ : HeapInjection.Injection}
    (im : Physical h ρ w) (run : ready w.heap u)
    (head : Control w (domainRow u) offWorkHead)
    (lease : Control w (seg w.heap u) offLease)
    (counter : Control w (domainRow u) offDropSteps) :
    observe (invoke procDrainDropsIdx [1] w.heap u) = .ok 1 #[finish w.heap u,u] ∧
    Physical h ρ (update w (finish w.heap u)) ∧
    Preserved w.views (update w (finish w.heap u)).views := by
  have popped : Intact w (pop w.heap u) := (Intact.refl w).write _ _ _ head
  have returned : Intact w (recycle w.heap u) := popped.write _ _ _ lease
  have done : Intact w (finish w.heap u) := returned.write _ _ _ counter
  exact ⟨Allocator.replayObs (leaf_path ..) run,done.physical im⟩

end Sinter.Assurance.HeapSim.Drain
