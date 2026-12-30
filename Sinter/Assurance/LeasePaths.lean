/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.AllocatorPaths

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Sinter.Runtime Perceus

def limit (h : ArenaView) := rd h 0 offHeapLimit
def small (h : ArenaView) := evalCmp .ult false (limit h) 65536
def shift (h : ArenaView) (layout : UInt64) : UInt64 :=
  let normal := 67 - evalBitClz64 (total layout ||| 1)
  if (small h &&& evalCmp .ult false normal 6) != 0 then 6 else normal
def headAddr (h w : ArenaView) (l : UInt64) : UInt64 :=
  domainRow w + ((shift h l <<< 3) + 16)
def segment (h w : ArenaView) (l : UInt64) := rd h (headAddr h w l)
def lease (h w : ArenaView) (l : UInt64) := rd h (segment h w l) offLease
def rest (m : UInt64) : UInt64 := m &&& (m - 1)
def slot (h w : ArenaView) (l : UInt64) : UInt64 :=
  rd h (segment h w l) offCursor ||| evalBitCtz64 (lease h w l)
def popped (h w : ArenaView) (l : UInt64) :=
  wr h (segment h w l) (rest (lease h w l)) offLease
def address (h w : ArenaView) (l : UInt64) : UInt64 :=
  let seg := segment h w l
  (seg + rd (popped h w l) seg offPayload) + (slot h w l <<< (shift h l &&& 63))
def retire (h w : ArenaView) (l : UInt64) :=
  (evalCmp .eq false (rd (popped h w l) (segment h w l) offSummary) fullSummary &&&
    evalCmp .eq false (rest (lease h w l)) 0) != 0
def unlink (h w : ArenaView) (l : UInt64) :=
  let v := popped h w l
  wr v (headAddr h w l) (rd v (segment h w l) offNext)
def install (v w : ArenaView) (p t l : UInt64) :=
  let row := domainRow w
  wr (wr v row (rd v row offAllocCount + 1) offAllocCount) p (installed t l)

def active (h w : ArenaView) (l : UInt64) (last : Bool) :=
  (evalCmp .ule false l 65535 != 0) = true ∧ (segment h w l != 0) = true ∧
  (lease h w l != 0) = true ∧ retire h w l = last ∧ True

def afterPop (h w : ArenaView) (t l : UInt64) (last : Bool) :=
  install (if last then unlink h w l else popped h w l) w (address h w l) t l

variable (h w : ArenaView) (t l : UInt64)
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

theorem popTrace :
    trace procAllocIdx [t,l] h w [true,true,true,false] =
      (active h w l false, .ok (address h w l) #[afterPop h w t l false,w]) := by path_refl

theorem unlinkTrace :
    trace procAllocIdx [t,l] h w [true,true,true,true] =
      (active h w l true, .ok (address h w l) #[afterPop h w t l true,w]) := by path_refl

theorem fallbackTrace :
    trace procReuseAllocIdx [0,t,l] h w [false,true,true,true,false] =
      (boxedTest 0 = false ∧ active h w l false,
        .ok (address h w l) #[afterPop h w t l false,w]) := by path_refl

theorem fallbackUnlinkTrace :
    trace procReuseAllocIdx [0,t,l] h w [false,true,true,true,true] =
      (boxedTest 0 = false ∧ active h w l true,
        .ok (address h w l) #[afterPop h w t l true,w]) := by path_refl

end Sinter.Assurance.Allocator
