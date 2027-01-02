-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenDecision

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Sinter.Jit.OpenSpineBudgetTest
open Frontend Term OpenNbe NatPrefix

private def one := quoteList [1]
private def join := append .zero ty
private def len := listLen .zero ty
private def left : Nat → KExpr
  | 0 => one
  | n+1 => join (left n) one
private def right (chunk : KExpr) : Nat → KExpr
  | 0 => chunk
  | n+1 => join chunk (right chunk n)
private def balanced : Nat → KExpr
  | 0 => one
  | n+1 => let x := balanced n; join x x
private def visit := Spine.visit {} .zero
private def exposed (fuel : Nat) (x : KExpr) (count : Nat) :=
  (Spine.prove? {} fuel (len x) (nat count)).isSome

-- 511 forks and 512 constructor runs fit in 1023 visits in all
-- three shapes. At 1022 visits none can justify the whole count.
#guard [left 511,right one 511,balanced 9].all fun x =>
  (visit 1024 x).spent == 1023 && exposed 1023 x 512 &&
   !(exposed 1022 x 512) && !(exposed 1024 x 511)
#guard !(exposed 1024 (right one 512) 513)

-- The first unknown suffix prevents observation of the right subtree.
private def tail := KExpr.fvar (.mkSimple "tail")
private def other := KExpr.fvar (.mkSimple "other")
private def blocked := join tail (left 511)
#guard (visit 1024 blocked).spent == 2 && (visit 1024 blocked).rest == some blocked
#guard (visit 1024 (join (left 10) tail)).count == 11 &&
  (visit 1024 (join (left 10) tail)).rest == some tail
#guard !(exposed 1024 (join (left 10) tail) 11)
#guard (Spine.prove? {} 1024 (len (join (left 10) tail)) (len (join (right one 10) tail))).isSome
#guard (Spine.prove? {} 1024 (len (join (left 10) tail)) (len (join (right one 10) other))).isNone

-- At the pair worker's actual fuel, general evaluation can mask a missed
-- fast path on short lists. Eleven 128-cell runs exhaust that fallback.
private def blocks := right (quoteList (List.replicate 128 1)) 10
private def counter := KExpr.lam .anonymous ty (.lam .anonymous ty (succ (.bvar 1)))
private def count := listFold .zero .zero ty ty counter (nat 3) blocks
private def compare := OpenDecision.compareValues {} 1024

#guard !(openNbeEq {} 1024 (len blocks) (nat 1408))
#guard compare (len blocks) (nat 1408) == some true
#guard compare (len blocks) (nat 1407) != some true
#guard compare count (nat 1411) == some true
#guard compare count (nat 1408) != some true
#guard (visit 1024 blocks).spent == 21

theorem counted : CicDefEq {} (len (left 10)) (nat 11) :=
  OpenDecision.compareValues_sound {} 21 _ _ (by decide +kernel)
end Sinter.Jit.OpenSpineBudgetTest
