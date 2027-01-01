-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenInvalidation

set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Invalidation.Tests
open Wake Sinter.Core.Observation.World Sinter.Splice

-- Same concrete arena as Splice.FootprintTest. The first fact observes
-- bytes [12,32) and the second [12,36) of the same allocated slot.
private def layout : ArenaLayout := ⟨8,64,#[⟨0,"data",8,64,4⟩]⟩
private def ref : SliceRef := ⟨0,4,28⟩
private def facts : FactCtx := [(ref,.canonicalBbLimbs 5),(ref,.nonZeroBytes 24)]
private def short : Window := ⟨layout,facts,ref,.canonicalBbLimbs 5,12,rfl,by simp [facts]⟩
private def long : Window := ⟨layout,facts,ref,.nonZeroBytes 24,12,rfl,by simp [facts]⟩
private def zero : Window :=
  ⟨layout,[(ref,.canonicalBbLimbs 0)],ref,.canonicalBbLimbs 0,12,rfl,by simp⟩
private def index := watch (watch {} 2 short) 8 long
private theorem indexedShort : Tracks index 2 short :=
  other (registered {} 2 short) (by decide) long
private theorem indexedLong : Tracks index 8 long := registered _ _ _

-- Probe both edges of each window. The event key denotes the beginning
-- of a word, including stores that start before the observed bytes.
#guard (offsets zero).isEmpty
#guard index.watchers 4 == [] && index.watchers 5 == [2,8]
#guard index.watchers 31 == [2,8] && index.watchers 32 == [8]
#guard index.watchers 35 == [8] && index.watchers 36 == []
#guard (notify index [⟨32,0⟩,⟨35,7⟩,⟨6,0⟩]).1 == [8,2]
#guard (notify index [⟨6,0⟩,⟨32,0⟩]).1 == [2,8]

private def ws : List Store := [⟨32,7⟩,⟨40,0⟩,⟨32,7⟩]
private def out := notify index ws
#guard out.1 == [8] && out.2.keys 8 == [] && out.2.keys 2 == index.keys 2
#guard post layout ws facts == [(ref,.canonicalBbLimbs 5)]
#guard (notify out.2 ws).1.isEmpty
#guard (notify (watch out.2 8 long) ws).1 == [8]
-- Independent plans from the same initial snapshot remain valid.
#guard (notify index [⟨31,0⟩]).1 == [2,8]

-- One answer subscribes to both aliases. Other answers observing the
-- same bytes remain independent. No intersection with an empty footprint.
private def many := watchAll index 3 [short,long,short]
#guard (notify many ws).1 == [3,8]
#guard (notify many [⟨31,3⟩,⟨33,4⟩]).1 == [2,3,8]
#guard (notify (watchAll many 3 []) ws).1 == [8]
#guard (notify (watch many 3 zero) ws).1 == [8]

theorem shortSurvives : Tracks out.2 2 short :=
  kept indexedShort ws ((live_iff indexedShort ws).mp (by decide +kernel))

private def old : ByteArray := (ByteArray.mk (Array.replicate 72 0)).set! 32 3
private def prior : long.Input := by
  refine ⟨old,?_⟩
  intro r inv mem
  change (r,inv) ∈ facts at mem
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨12,rfl,by decide,by decide,?_⟩
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · exact ⟨12,rfl,by decide,by decide,20,by decide,by decide⟩

private def i : long.Index := ⟨20,by decide⟩
private def saved := snapshot long prior 8 out.1

-- The re-established nonzero fact is true of the new bytes only.
#guard long.refresh ws prior i == [(ref,.nonZeroBytes 24),(ref,.canonicalBbLimbs 5)]
#guard long.resume saved (run ws old) (.prior i) == 3 &&
       long.resume saved (run ws old) (.current i) == 7 &&
       long.resume none (run ws old) (.prior i) != 3

theorem refreshed :
    FactCtx.holds layout (long.refresh ws prior i) (run ws old) :=
  long.refresh_holds ws prior i

-- A callback picks different values after planning, drops one store,
-- and repeats another. The saved answer still supports either question.
theorem late (u v : UInt64) (q : long.Question) :
    let actual : List Store := [⟨32,u⟩,⟨32,v⟩]
    long.resume saved (run actual old) q = long.answer actual prior q := by
  apply resume indexedLong (ws := ws) (x := prior)
  intro off mem
  simp at mem
  subst off
  simp [ws]

end Sinter.Jit.OpenNbe.Invalidation.Tests
