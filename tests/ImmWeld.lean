/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.HotSpliceEndToEnd
import Sinter.Memory.BackendImmCompile
open Sinter.Core.Delta Sinter.Memory Sinter.Memory.Splice Sinter.Ir

open ZellicX86 TsoMachine in
/-- #tooth Run the 64-bit Store Buffering case through the FIFO
interpreter. Both stores can wait while the other core reads. -/
theorem runSB64 (other : Unit → (op : Op) → Req (op.Ret × Unit)) :
    (do
      let some (_,_,s) ← TsoMachine.run other 0 {} () (Prog.write ⟨0,false⟩ 64 1)
        | return none
      let some (_,_,t) ← TsoMachine.run other 1 s () (Prog.write ⟨8,false⟩ 64 1)
        | return none
      let some (a,_,u) ← TsoMachine.run other 0 t () (Prog.read ⟨8,false⟩ 64)
        | return none
      let some (b,_,_) ← TsoMachine.run other 1 u () (Prog.read ⟨0,false⟩ 64)
        | return none
      return some (a,b) : Req (Option (BitVec 64 × BitVec 64))) = .pure (some (0,0)) := by
  simp only [run_store,run_read,Bind.bind,Req.bind,enqueue,setBuffer]
  rfl

private def checkImage (isa : ISA) (name : String) : IO Unit := do
  let old := fresh {decls := #[.lit 0]}
  let expr := Expr.add (.mul (.input 2) (.lit 4)) (.lit 7)
  let ds := [ΔEdit.composeEdits (.updateDecl 0 expr) (.addRule 0xc000000000000000)]
  let pool := indexSlab old.slab
  let some prev := artifact isa 0 old.slab | throw (IO.userError "missing old image")
  let some next := rebuild isa pool old ds 0 | throw (IO.userError "missing updated image")
  let batch := compile ((ds.flatMap flatten).foldl edit old.graph)
  let some clean := artifact isa 0 batch | throw (IO.userError "missing batch image")
  unless next.buf.bytes == clean.buf.bytes && next.buf.obs == clean.buf.obs &&
      next.entry == clean.entry && prev.buf.bytes != next.buf.bytes && (rebuild isa pool old [] 0).isNone &&
      next.buf.obs.contains next.site && next.site.obsId == 0 do
    throw (IO.userError "dirty row and fresh compilation disagree")
  let some row := batch[0]? | throw (IO.userError "missing row")
  let some m := moduleFor 0 row | throw (IO.userError "SSA lowering")
  unless checkModuleWf m do throw (IO.userError "invalid lowered SSA")
  let some (.returned r _ [obs]) := evalModule 20 m [] #[sampleArena0]
    | throw (IO.userError "SSA evaluation")
  unless r == 127 && obs.obsId == 0 do throw (IO.userError "wrong result or ObservePt")
  IO.println s!"{name} old={prev.buf.size} new={next.buf.size} entry={next.entry} ObservePt={next.site.nativeOff} SSA={r}"

def main : IO Unit := do
  checkImage .x64 "x64"
  checkImage .arm64 "arm64"
  let st : ExecState := {
    funcId := 0, blkId := 0, pc := 0, frames := [], snaps := [],
    regs := #[5,20,99], arenas := #[sampleArena0] }
  let ops := fun (x : ExecState) => Ssa.events 7 x (.atomicCas64 3 4 .acqRel 0 0 1 2 5 6)
  let [r,w] := ops st | throw (IO.userError "expected CAS success")
  let [miss] := ops {st with regs := #[5,10,99]} | throw (IO.userError "expected CAS failure")
  unless r.addr == 0x10008 && r.value == 20 && r.mode == .AcqRel && w.value == 99 &&
      r.width == .b8 && w.addr == r.addr && miss.kind == .read && miss.value == 20 do
    throw (IO.userError "bad CAS events")
  IO.println "CAS success, mismatch and masked alignment passed"
  let wide := {st with regsHi := #[0,0,0x7020304050607080]}
  let [store] := Ssa.events 7 wide (.sliceStore .w128 3 0 0 2 4 3)
    | throw (IO.userError "missing wide store")
  unless store.mode == .Plain && store.width == .b16 && store.addr == 0x10008 &&
      store.byte 0x10008 == 99 && store.byte 0x10010 == 0x80 && store.byte 0x10017 == 0x70 do
    throw (IO.userError "incorrect low or high lane")
  IO.println "Plain 128-bit little-endian projection passed"
