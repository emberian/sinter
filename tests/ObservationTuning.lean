-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationDriver
open Sinter.Elab.ObservationTuning Sinter.Elab.ObservationDriver

private def results : Array Row := Id.run do
  let names := #["original","copy","alternative","tie"]
  let text := #["abc","abc","def","ghi"].map String.toUTF8
  let times := #[#[4000,8,8,6,5,7],#[0,0,0,0,0,0],#[4,6,4,7,9,3],#[4,6,4,7,9,3]]
  return (summarize names text times).toOption.getD #[]

-- The median is exact even when the middle samples differ. A copy with
-- unrealistically low CPU time cannot win. Stable ties keep the first.
#guard results[0]!.twiceMedian == 15 && results[1]!.same == some "original"
#guard (choose results).map (·.entry) == some "alternative"
#guard (choose (results.take 2)).map (·.entry) == some "original"
#guard (choose (results.take 2) true).isNone
#guard (summarize #["a"] #["a".toUTF8] #[#[1,2,3]]).toOption.isNone
#guard (summarize #["a"] #[] #[]).toOption.isNone
#guard (text? "short".toUTF8).isNone
#guard (text? (ByteArray.mk (Array.replicate 64 0))).isNone
#guard (parse ["Demo","--entry","f","-o","x","--tune","1","--allow-ffi"]).toOption.isNone
#guard (parse ["Demo","--entry","f","--plan-only"]).toOption.isNone
#guard (parse ["Demo","--entry","f","--skip=block","--tune","0","-o","prog"]).toOption.any
  fun c => c.limit.skip == ["block"] && c.limit.explore && c.tune == #[0]
