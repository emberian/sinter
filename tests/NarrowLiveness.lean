-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Ir.SsaLiveness

/-! Preserve order, multiplicity, and the exact convergence iteration. -/
set_option autoImplicit false
namespace NarrowLiveness
open Sinter.Ir Sinter.Cert Sinter.Ir.Liveness

private def row (uses defs : RegSet) (succs : List Nat) : Flow :=
  ⟨[],[],uses,defs,succs⟩

private def diamond :=
  [row [17] [2,3] [1,2], row [4,2,1] [] [], row [3,1,6,7] [] []]

-- Registers absent from the first successor follow it in the order
-- of the second. Uses are appended only once. Definitions kill entries.
#guard solveLive diamond 2 [[],[],[]] == none
#guard solveLive diamond 3 [[],[],[]] == some [[4,1,6,7,17],[4,2,1],[3,1,6,7]]

-- A different ordering alone cannot consume another round.
#guard solveLive [row [1,2] [] []] 1 [[2,1]] == some [[2,1]]
-- Duplicate seeds and uses fall back to ordered list semantics.
#guard solveLive [row [1,1] [] []] 2 [[]] == some [[1,1]]
#guard solveLive [row [] [] [1],row [2] [] []] 1 [[2],[2,2]] == none

private def agrees (bs : List Flow) (seed : List RegSet) : Bool :=
  (List.range (bs.length+4)).all fun k => solveLive bs k seed == solveList bs k seed

private def family (i : Nat) :=
  let n := 3+i%9
  let reg := fun x => (65535 - (x*47+i)%197).toUInt16
  let blocks := (List.range n).map fun j =>
    let targets := [j+1,(i+2*j)%n,(i+3*j)%n]
    row [reg j,reg (j+1)] [reg (i+j)] (targets.take ((i+j)%4))
  agrees blocks (List.replicate n []) && agrees blocks [[1,1,2],[]] &&
    agrees blocks (List.replicate n [63,64,65535])

#guard (List.range 24).all family
#guard agrees diamond [[1,1], [1,2,1,3], [3,2]]
#guard agrees diamond [(List.range 44).map Nat.toUInt16, [], []]

-- Force the sparse path. Both widely separated identifiers and two
-- distinct registers with the same low bits survive the indexed joins.
private def sparse : List Flow :=
  let wide := ((List.range 34).map fun i => (64*i).toUInt16) ++ [65535]
  [row [17] [3,64] [1,2], row wide [] [], row [64,1,65535,2,3] [] []] ++
    List.replicate 127 (row [] [] [])

private def sparseSeed : List RegSet := List.replicate sparse.length []

#guard solveLive sparse 2 sparseSeed == none
#guard solveLive sparse 3 sparseSeed == solveList sparse 3 sparseSeed
#guard ((solveLive sparse 3 sparseSeed).bind List.head?) ==
  some (((List.range 34).filterMap fun i =>
    if i == 1 then none else some (64*i).toUInt16) ++ [65535,1,2,17])

-- Malformed seeds are legal arguments to the specification, including
-- missing successor rows, duplicates, and out-of-range successor indices.
private def sparseInputs (rows : List RegSet) : Bool :=
  let cycle := [row [14,21] [1,2] [1],row [65535,15] [9] [0,2],
    row [14] [15] [3,17,900]] ++ sparse
  let duplicates := row [1,1] [3] [0,1] :: sparse
  (List.range 8).all fun fuel =>
    [cycle,duplicates].all fun bs => solveLive bs fuel rows == solveList bs fuel rows

#guard sparseInputs [[],[7,7,63,65535],[]]
#guard sparseInputs sparseSeed
#print axioms Sinter.Ir.Liveness.solveLive_eq
end NarrowLiveness
