-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenWake

set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Wake.Test

private def empty : Agenda := {}
private def base :=
  ((empty.watch 7 [3,2,3]).watch 2 [3,3]).watch 9 [4,2]

#guard (empty.wake 1).1 == []
#guard base.keys 7 == [2,3] && base.watchers 3 == [2,7]
#guard base.watchers 2 == [7,9] && base.keys 2 == [3]
#guard base.keys 100 == [] && base.watchers 100 == []

-- Rewatching replaces rather than extends. An empty watch cancels.
private def alt := (base.watch 7 [4,4,2]).watch 2 []
#guard alt.watchers 3 == [] && alt.watchers 2 == [7,9] && alt.watchers 4 == [7,9]
#guard alt.keys 7 == [2,4] && alt.keys 2 == []
#guard ((alt.watch 7 []).watch 7 [7]).watchers 7 == [7]

-- A single event invalidates the entire previous subscription, even
-- when the other key arrived before the client could be rescheduled.
#guard let (todo,a) := base.wake 3
  todo == [2,7] && a.watchers 2 == [9] && a.keys 7 == [] &&
    (a.wake 3).1 == [] && (a.wake 2).1 == [9] && a.keys 9 == [2,4]

-- Resuming with partial information can subscribe again. A sibling
-- derived from the same ancestor sees no abandoned subscriptions.
#guard let after := (base.wake 3).2.watch 7 [2,5]
  let (jobs,b) := after.wake 2
  jobs == [7,9] && b.watchers 5 == [] && b.watchers 4 == [] &&
    after.watchers 3 == [] && base.watchers 3 == [2,7] &&
    alt.watchers 5 == [] && (base.wake 5).1 == []

-- Duplicate subscription order, sparse naturals and overlap of key
-- and job namespaces cannot affect the order in which jobs are resumed.
private def large := 2^80
#guard let a := ((empty.watch large [large,0,large]).watch 0 [large]).watch 7 [large]
  let (jobs,b) := a.wake large
  jobs == [0,7,large] && a.keys large == [0,large] && (b.wake 0).1 == []

-- Two disjoint sets of sleepers. Only one job in the second set
-- depends on the first event and must disappear from both sets.
#guard Id.run do
  let mut a := empty
  for j in [:2048] do
    a := a.watch j [large+j,j%2]
  a := a.watch 15 [0,1,large+15,0]
  let (even,b) := a.wake 0
  let (odd,c) := b.wake 1
  return even.length == 1025 && even.contains 15 && odd.length == 1023 &&
    !odd.contains 15 && b.watchers (large+15) == [] && c.watchers (large+23) == [] &&
    a.watchers (large+15) == [15] && a.keys 15 == [0,1,large+15]

#print axioms Agenda.wake_rest
#print axioms Agenda.watch_spec
end Sinter.Jit.OpenNbe.Wake.Test
