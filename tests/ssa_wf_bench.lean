/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.WfFast

open Sinter.Ir

/-- Each block defines one token and 999 value registers. The first
register of the chain remains live until the return in the last block. -/
private def chain (blocks : Nat) (bad : Bool) : SinterFunc := Id.run do
  let mut types := #[]
  let mut body := #[]
  let mut rows := #[]
  for b in [:blocks] do
    let start := body.size.toUInt32
    let token := types.size.toUInt16
    types := types.push ValTy.tok
    for i in [:999] do
      let dst := types.size.toUInt16
      types := types.push .i64
      body := body.push (if dst == 1 then SinterSlot.const64 .i64 dst 1
        else .aluImm .add64 dst (if i == 0 then dst-2 else dst-1) 1)
    body := body.push (if b+1 == blocks then .ret .i64 (if bad then token else 1) token
      else .br (b+1).toUInt16 0 0 token)
    rows := rows.push (SinterBlock.mk start body.size.toUInt32 0 0 token)
  return SinterFunc.ofSlots "chain" 0 .i64 types rows body #[]

def main (args : List String) : IO Unit := do
  -- A self-edge can change order and multiplicity with an unchanged
  -- set of bits. The public solver has to retain the exact fuel semantics.
  let ps := #[[],[1,0]]
  let ds : Dom.Rows := #[[0,63,64,65535],[64]]
  let seed : Dom.Rows := #[ds[0]!,[64,63,65535,0]]
  for fuel in [0,1,2,4] do
    let ref := domFixLoopSpec 2 ps ds fuel #[[],[]] seed
    unless domFixLoop 2 ps ds fuel #[[],[]] seed == ref do
      throw (IO.userError "ordered cycle changed")
    for w in [0,1,2,1024] do
      let a := Dom.masks w
      let packed := a.solve 2 ps (a.pack ds) fuel (a.pack #[[],[]]) (a.pack seed)
      unless packed = a.pack ref do throw (IO.userError "cycle masks differ")
  for n in [20,40] do
    let f := chain n false
    let start ← IO.monoNanosNow
    unless checkModuleWfFast ⟨#[f],0,.empty⟩ do throw (IO.userError "valid chain rejected")
    let stop ← IO.monoNanosNow
    IO.println s!"regs={f.numRegs} verification_ns={stop-start}"
    let g := chain n true
    if checkModuleWfFast ⟨#[g],0,.empty⟩ then throw (IO.userError "token returned as value")

  -- Iterate to a fixed point across a long chain with sparse high
  -- numbers. Match row order as well as membership against the spec.
  let base := ((args.headD "39000").toNat?).getD 39000
  let live := (List.range 48).map fun i => (base + i * 17).toUInt16
  let bs : List Liveness.Flow := (List.range 160).map fun i =>
    ⟨[], [], if i == 159 then live else [], [], if i == 159 then [] else [i+1]⟩
  let t ← IO.monoNanosNow
  let answer := Liveness.inputs bs
  let u ← IO.monoNanosNow
  let ref := Liveness.solveList bs 161 (List.replicate 160 [])
  unless answer = ref ∧ answer = some (List.replicate 160 live) do
    throw (IO.userError "sparse row mismatch")
  IO.println s!"sparse blocks=160 live=48 verification_ns={u-t}"

  -- In round two, row 1 changes order alone. Row 0 must still see it
  -- in round three while the independent chain 4 → 5 → 6 is growing.
  -- The wide definition set selects sparse propagation even here.
  let block := fun succs => (⟨[],[],[],[],succs⟩ : Liveness.Flow)
  let rows := [block [1,1,65535],block [2],block [3],block [3],block [5],block [6],
    ⟨[],[],[64],(List.range 33).map Nat.toUInt16,[]⟩]
  let ordered : List (List VReg) := [[1,2],[1,2],[1,2],[2,1]]
  let seed := ordered ++ [[],[],[]]
  let full : List (List VReg) := List.replicate 3 [64]
  unless Liveness.solveLive rows 3 seed == none &&
      Liveness.solveLive rows 4 seed == some (List.replicate 4 [2,1] ++ full) do
    throw (IO.userError "lost a reordered live row or propagated through two edges in one round")
  -- With membership already stable throughout, return the original
  -- ordered rows without taking even a single extra round.
  let stable := ordered ++ full
  unless Liveness.solveLive rows 1 stable == some stable do
    throw (IO.userError "row order alone kept liveness iteration running")
