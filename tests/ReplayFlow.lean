/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ReplayPlans
import Sinter.Runtime.ProcBuilder
import Sinter.Runtime.Allocator

/-! Run with `lake env lean --run tests/ReplayFlow.lean`. Exercise
    reusable replay data and independent rejection of bad call rows. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Backend Sinter.Runtime.AllocBuildM

#print axioms Liveness.validateReplay_eq
#print axioms ModuleReplay.wf_eq
#print axioms replay_allocate_eq

-- The join contains no calls. Its use of x must nevertheless reach
-- both earlier blocks and make x live through the call on the left.
private def caller := buildProc "caller" 1 do
  let entry ← reserveBlock [.i64]
  let left ← reserveBlock
  let right ← reserveBlock
  let join ← reserveBlock [.i64]
  enterBlock entry
  let x := entry.params.head!
  endBrCond (← cmp .eq x (← constI64 3)) left [] right []
  enterBlock left
  let y ← callI64 0 [x]
  endBr join [y]
  enterBlock right
  endBr join [x]
  enterBlock join
  obs 55
  endRet (← alu .add64 x join.params.head!)

private def agree (m : SinterModule) (want : Bool) : IO Unit := do
  let c := prepareReplay m
  unless c.wf == want && c.wf == checkModuleWfFast m && c.wf == checkModuleWf m do
    throw (IO.userError "replay and reference differ")

def main : IO Unit := do
  let m : SinterModule := { funcs := #[caller], entryFunc := 0 }
  agree m true
  agree {m with entryFunc := 1} false
  agree {m with funcs := #[sampleValidFunc]} true
  for f in [sampleStaleTokFunc,sampleUnobservedLoopFunc,sampleStaleShapeGuardFunc] do
    agree {m with funcs := #[f]} false
  let c := prepareReplay m
  unless c.wf do throw (IO.userError "well-formed caller rejected")
  let d := c.fetch 0 caller
  let some ss := d.slices | throw (IO.userError "missing slices")
  let [(tok,row)] := d.points.calls | throw (IO.userError "expected one call")
  unless !row.isEmpty do throw (IO.userError "lost live-through value")
  let accepts := fun calls => Liveness.validateReplay caller ss d.slots d.calls (fun _ => calls)
  unless accepts d.points.calls do throw (IO.userError "correct call row rejected")
  if accepts [] || accepts [(tok,#[])] || accepts [(tok,row.push 65535)] then
    throw (IO.userError "stale caller evidence accepted")
  -- Keep checking the full decode even when the block windows are unchanged.
  let extra := d.slots.map fun slots => slots ++ [.ret .i64 65535 0]
  if Liveness.validateReplay caller ss extra d.calls (fun _ => d.points.calls) then
    throw (IO.userError "out-of-bounds operand outside windows accepted")
  let some ds := c.native | throw (IO.userError "native decode failed")
  unless ds[0]?.any (fun x => x.callLiveByTok[tok.toNat]? == some row) do
    throw (IO.userError "emitter received different call evidence")
  let program : Sinter.Perceus.HeapProgram := ⟨Sinter.Runtime.allocatorModule,.runtime⟩
  agree program.ir true
  let some (code,w) := X64.emitHeapX64 program | throw (IO.userError "emission failed")
  unless Sinter.Cert.checkHeapX64 program code w do throw (IO.userError "heap replay failed")
  IO.println s!"PASS call rows, malformed modules and {w.funcs.size} runtime procedures"
