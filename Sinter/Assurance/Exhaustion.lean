/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LeasePaths

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Sinter.Runtime Perceus

variable (h w : ArenaView) (t l : UInt64)
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

def atomicRead (h : ArenaView) (x : UInt64) (d : UInt32) :=
  rd h (ArenaView.atomicIndex x d)
def remote (h w : ArenaView) := atomicRead h (domainRow w) offRemote
def compactAvailable (h : ArenaView) :=
  ((evalCmp .eq false (atomicRead h 0 offBumpPtr) heapDataStart |||
    evalCmp .eq false (rd h 0 offFreeSegPool) 256) &&& evalCmp .ule false (limit h) h.byteLen) != 0
def draining (h w : ArenaView) :=
  (evalCmp .ult false 0 64 &&& evalCmp .ugt false (depth h w) 0) != 0

def exhausted (h w : ArenaView) (l : UInt64) (compact : Bool) :=
  (evalCmp .ule false l 65535 != 0) = true ∧ (segment h w l != 0) = false ∧
  (depth h w != 0) = false ∧ (remote h w != 0) = false ∧ (segment h w l != 0) = false ∧
  (small h != 0) = compact ∧
  (if compact then compactAvailable h = false ∧ draining h w = false ∧
    (evalCmp .eq false 64 IncineratorGc.allOnes != 0) = false ∧
    (segment h w l != 0) = false ∧ True else
    let old := atomicRead h 0 offBumpPtr
    let base := (old + 32767) &&& IncineratorGc.segBaseMask
    let stop := base + 32768
    (((evalCmp .ule false (limit h) h.byteLen &&& evalCmp .ule false 32768 (limit h)) &&&
       evalCmp .eq false 0 0) != 0) = true ∧
    (evalCmp .eq false (atomicRead h 0 offFreeSegPool) 0 != 0) = true ∧
    (((evalCmp .uge false old heapDataStart &&& evalCmp .uge false base old) &&&
      (evalCmp .ult false old stop &&& evalCmp .ule false stop (limit h))) != 0) = false ∧
    ((0 : UInt64) != 0) = false ∧ draining h w = false ∧
    (evalCmp .eq false 64 IncineratorGc.allOnes != 0) = false ∧
    (segment h w l != 0) = false ∧ True)

/-- Branch choices of the two exhausted allocations, through the bounded
drain and the failed retry. Every replay of these paths reads this list. -/
def oomPath (compact : Bool) : Path.Path :=
  if compact then [true,false,false,false,false,true,false,false,false,false]
  else [true,false,false,false,false,false,true,true,false,false,false,false,false]

theorem compactOOMTrace :
    trace procAllocIdx [t,l] h w (oomPath true) =
      (exhausted h w l true, .trap 10 #[h,w]) := by path_refl

theorem regularOOMTrace :
    trace procAllocIdx [t,l] h w (oomPath false) =
      (exhausted h w l false, .trap 10 #[h,w]) := by path_refl

end Sinter.Assurance.Allocator
