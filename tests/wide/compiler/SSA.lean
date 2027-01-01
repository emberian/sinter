-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Ir.WfFast
import Sinter.Ir.SsaLiveness
import Sinter.Opt.SsaDce

set_option autoImplicit false
namespace WideSSA
open Sinter.Ir

def mix (h x : Nat) := (h*131 + x + 1) % 1000000007

def digest (rs : List (List VReg)) :=
  rs.foldl (fun h row => row.foldl (fun v x => mix v x.toNat) (mix h row.length)) 19

-- Diamonds with multiple local definitions, occasional loop back edges
-- and a whole-graph initial lattice top.
def dom (x : Nat) : Nat := Id.run do
  let n := 16 + x%27
  let mut ps := #[]
  let mut ds := #[]
  let mut allRegs := []
  for i in [:n] do
    let branch := (i+x)%5
    let pred := if i == 0 then [] else if branch == 1 && i+3 < n then [i-1,i+3]
      else if branch == 3 then [i-1,i-2] else [i-1]
    let defs := [(3*i).toUInt16,(3*i+1).toUInt16,(3*i+2).toUInt16]
    ps := ps.push pred
    ds := ds.push defs
    allRegs := defs ++ allRegs
  return digest (domFixLoop n ps ds (n+2) (Array.replicate n []) (Array.replicate n allRegs)).toList

-- Dense local values with a live inter-block chain and intermittent dead spurs.
def program (x : Nat) (bad : Bool) : SinterFunc := Id.run do
  let n := 3+x%8
  let mut code := #[]
  let mut types := #[]
  let mut blocks := #[]
  let mut live : VReg := 1
  for b in [:n] do
    let start := code.size.toUInt32
    let tok := types.size.toUInt16
    types := types.push ValTy.tok
    for i in [:8 + (x+7*b)%25] do
      let dst := types.size.toUInt16
      types := types.push .i64
      let imm := ((x+1)*3 + i + b).toUInt32
      code := code.push (if dst == 1 then SinterSlot.const64 .i64 dst x.toUInt64
        else .aluImm .add64 dst live imm)
      if (i+x+b)%4 != 0 then live := dst
    code := code.push (if b+1 == n then .ret .i64 (if bad then tok else live) tok
      else .br (b+1).toUInt16 0 0 tok)
    blocks := blocks.push (SinterBlock.mk start code.size.toUInt32 0 0 tok)
  return SinterFunc.ofSlots "pipeline" 0 .i64 types blocks code #[]

def token (x : Nat) :=
  let f := program x (x%3 == 0)
  if checkModuleWfFast ⟨#[f],0,.empty⟩ then f.numOps.toNat else 0

def dce (x : Nat) :=
  let f := program x false
  let g := Sinter.Opt.Dce.compact f
  if Sinter.Opt.Dce.checkFn f g then
    g.opsSlab.foldl (fun h b => mix h b.toNat) g.numOps.toNat
  else 0

-- Liveness follows a sparse high-register chain or a nested cyclic CFG.
def flow (cyclic : Bool) (x : Nat) :=
  let n := 18+x%31
  let bs : List Liveness.Flow := (List.range n).map fun i =>
    let offset := if cyclic then 0 else 30000+x%5000
    let reg := fun j => (offset+((j*53+x)%113)*7).toUInt16
    let next := if i+1 == n then [] else if cyclic && i%7 == 6 then [i+1,i-6]
      else if i+3 < n && i%4 == 1 then [i+1,i+3] else [i+1]
    ⟨[],[],[reg (i+1),reg (2*i+5)], [reg i, reg (i+15)],next⟩
  match Liveness.inputs bs with
  | some rs => digest rs
  | none => 0

end WideSSA
