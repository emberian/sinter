/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Exhaustion

/-! Replay the exhausted paths up to the last conditional branch. Record
both block numbers from the evaluator, including the transition into trap. -/
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000
namespace Sinter.Assurance.HeapSim.Pressure
open Ir Sinter.Runtime
open Allocator (procedure observe)

def code := procedure procAllocIdx

def walk : Nat → SinterModule → ExecState → ExecState → Path.Path →
    Prop × Option (UInt16 × UInt16 × UInt16 × UInt16 × Allocator.Result)
  | 0,_,_,_,_ => (False,none)
  | n+1,m,prev,s,p =>
    let e := Path.next m s p
    match e.2.2 with
    | some (.next t) =>
      let rest := walk n m s t e.2.1
      (Path.requireEdge e.1 rest.1,rest.2)
    | done => (Path.holds e.1,some (prev.funcId,prev.blkId,s.funcId,s.blkId,observe done))

def check (n : Nat) (s : ExecState) (p : Path.Path) := walk (n+1) code s s p

def retry (vs : Array ArenaView) :=
  some (procAllocIdx,(10 : UInt16),procAllocIdx,(20 : UInt16),Allocator.Result.trap 10 vs)

def beginAt (tag layout : UInt64) (v u : ArenaView) : ExecState :=
  let fn := code.funcs[procAllocIdx.toNat]!
  let b := fn.blocks[0]!
  let params := (fn.getArgs b.paramsOff b.paramsCnt).getD []
  {funcId := procAllocIdx, blkId := 0, pc := b.startOp,
   regs := bindParams (Array.replicate fn.numRegs.toNat 0) params [tag,layout],
   frames := [], arenas := #[v,u], snaps := []}

def path (small : Bool) : Path.Path :=
  if small then [true,false,false,false,false,true,false,false,false]
  else [true,false,false,false,false,false,true,true,false,false,false,false]

theorem compact (v u : ArenaView) (tag layout : UInt64) :
    check 255 (beginAt tag layout v u) (path true) =
      (Allocator.exhausted v u layout true,retry #[v,u]) := by path_refl

theorem regular (v u : ArenaView) (tag layout : UInt64) :
    check 255 (beginAt tag layout v u) (path false) =
      (Allocator.exhausted v u layout false,retry #[v,u]) := by path_refl

end Sinter.Assurance.HeapSim.Pressure
