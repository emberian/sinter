-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.OleanGraph

open Sinter.Frontend.OleanPlugin OleanTestBuilder

-- Observe the stored words by ordinal, independently of the bulk reader.
private def words (pair : UInt64 × Buf) : Option (List UInt64) := do
  let (ptr, b) := pair
  let bin := b.finalize ptr
  let r : OleanRegion := {bin, hdr := ← parseOleanV4Header bin}
  let .ok v := r.arrayView ptr | none
  let mut out := []
  for h : i in [:v.size] do out := v.get i h.upper :: out
  return out.reverse

private def raw (size capacity : UInt64) (xs : List UInt64) :=
  ({} : Buf).emitRaw ([0, 0, 0, 0, 1, 0, 0, 246] ++
    u64Le size ++ u64Le capacity ++ xs.flatMap u64Le)

#guard words (({} : Buf).emitArray []) == some []
#guard words (({} : Buf).emitArray [11, 0xffffffffffffffff, 0, 11]) ==
  some [11, 0xffffffffffffffff, 0, 11]
#guard words (raw 2 3 [17, 42, 1]) == some [17, 42]
#guard words (raw 2 1 [17, 42]) == none
#guard words (raw 2 2 [17]) == none
#guard words (raw 0x2000000000000000 0x2000000000000000 []) == none
#guard words (({} : Buf).emitString "wrong tag") == none
