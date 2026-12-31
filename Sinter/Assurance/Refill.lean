/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LeaseRefinement

/-! Replenishing an empty lease from the first non-full bitmap word. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Sinter.Runtime Perceus Cert.HeapInjection IncineratorFastInline
namespace Refill

def wordIndex (h : ArenaView) (seg : UInt64) := evalBitCtz64 (rd h seg offNonFullSummary)
def wordPtr (h : ArenaView) (seg : UInt64) := seg + (wordIndex h seg <<< 3)
def free (h : ArenaView) (seg : UInt64) := rd h (wordPtr h seg) ^^^ IncineratorGc.allOnes
def nextSummary (h : ArenaView) (seg : UInt64) :=
  rd h seg offSummary ||| ((1 : UInt64) <<< (wordIndex h seg &&& 63))
def claim (h : ArenaView) (seg : UInt64) :=
  let ptr := wordPtr h seg
  let taken := wr h ptr IncineratorGc.allOnes
  let owned := wr taken ptr (rd taken ptr offOwned ||| free h seg) offOwned
  let summary := nextSummary h seg
  let marked := wr (wr owned seg summary offSummary) seg (summary ^^^ fullSummary) offNonFullSummary
  let cursor := wr marked seg (wordIndex h seg <<< 6) offCursor
  wr cursor seg (rest (free h seg)) offLease

def atSlot (h : ArenaView) (seg bits : UInt64) :=
  let index := (wordIndex h seg <<< 6) ||| evalBitCtz64 (free h seg)
  (seg + rd (claim h seg) seg offPayload) + (index <<< (bits &&& 63))

def finished (h : ArenaView) (seg : UInt64) :=
  (evalCmp .eq false (rd (claim h seg) seg offSummary) fullSummary &&&
    evalCmp .eq false (rest (free h seg)) 0) != 0

/-- No local or remote releases intervene. The second head test is the
    reload after the remote poll, before the first summary read. -/
def available (h w : ArenaView) (l : UInt64) (last : Bool) :=
  let s := segment h w l
  (evalCmp .ule false l 65535 != 0) = true ∧ (s != 0) = true ∧ (lease h w l != 0) = false ∧
    (depth h w != 0) = false ∧ (remote h w != 0) = false ∧ (s != 0) = true ∧
    ((evalCmp .ult false (rd h s offSummary) fullSummary &&&
      evalCmp .ne false (free h s) 0) != 0) = true ∧ finished h s = last ∧ True

def before (h w : ArenaView) (l : UInt64) (last : Bool) :=
  let s := segment h w l
  let v := claim h s
  let v := if last then wr v (headAddr h w l) (rd v s offNext) else v
  wr v (domainRow w) (rd v (domainRow w) offAllocCount + 1) offAllocCount

def result (h w : ArenaView) (t l : UInt64) (last : Bool) :=
  let p := atSlot h (segment h w l) (shift h l)
  Result.ok p #[wr (before h w l last) p (installed t l),w]

variable (h w : ArenaView) (t l : UInt64)
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

theorem refillTrace :
    trace procAllocIdx [t,l] h w [true,true,false,false,false,true,true,false] =
      (available h w l false,result h w t l false) := by path_refl

theorem retireTrace :
    trace procAllocIdx [t,l] h w [true,true,false,false,false,true,true,true] =
      (available h w l true,result h w t l true) := by path_refl

theorem run {last : Bool} (ok : available h w l last) :
    observe (invoke procAllocIdx [t,l] h w) = result h w t l last := by
  cases last
  · exact replayObs (refillTrace h w t l) ok
  · exact replayObs (retireTrace h w t l) ok

/-- Both CTZs hit present bits. The second free set is preserved at
every other position while the chosen bit changes ownership. -/
theorem firstFree (s : UInt64) (someWord : rd h s offNonFullSummary ≠ 0)
    (someSlot : free h s ≠ 0) :
    let i := (wordIndex h s).toNat
    let j := (evalBitCtz64 (free h s)).toNat
    testBit (rd h s offNonFullSummary) i ∧
    (∀ k, k < i → testBit (rd h s offNonFullSummary) k = false) ∧
    testBit (free h s) j ∧ testBit (rest (free h s)) j = false ∧
    (∀ k, k < j → testBit (free h s) k = false) ∧
    ∀ k, k ≠ j → k < 64 → testBit (rest (free h s)) k = testBit (free h s) k := by
  obtain ⟨_,hit,_,earlier,_⟩ := pop_bit someWord
  exact ⟨hit,earlier,(pop_bit someSlot).2⟩

end Refill
end Sinter.Assurance.Allocator
