/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Graph
import Sinter.Cert.CfgX86Body

/-! Infer register graphs from allocation, liveness and branch layout.
The graph checker replays the instruction bytes and SSA substitutions
independently of this untrusted generator. -/
set_option autoImplicit false
namespace Sinter.Assurance.Native.RegGraph
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Cfg Sinter.Cert.Cfg.X ZellicX86

private def reg (plan : AllocPlan) (v : VReg) : Option Reg := do
  let some (.inl r) := place plan v | none
  return r

private def jumpTo (pc dest : Nat) (short : Bool) : List Ins :=
  if pc = dest then []
  else if short then [.go (.inl (Int8.ofInt ((dest : Int) - (pc+2 : Nat))))]
  else [.go (.inr (Int32.ofInt ((dest : Int) - (pc+5 : Nat))))]

private def paths (fw : X64.X64FuncWitness) (bi off : Nat) (sl : SinterSlot) :
    Option (List Ins × List Ins × Nat) := do
  match sl with
  | .br b .. =>
    let seq := jumpTo off (← fw.blkOffs[b.toNat]?) (← fw.shortFlags[bi]?).1
    return (seq,seq,off)
  | .brCond c t _ _ f .. =>
    let src ← reg fw.alloc c
    let yes ← fw.blkOffs[t.toNat]?
    let no ← fw.blkOffs[f.toNat]?
    let (short,second) ← fw.shortFlags[bi]?
    let next := off + 3 + (if short then 2 else 6)
    let nz := yes != next
    let dest := if nz then yes else no
    let disp := (dest : Int) - next
    let rel : Rel := if short then .inl (Int8.ofInt disp) else .inr (Int32.ofInt disp)
    let taken := [Ins.branchZero src nz true rel]
    let fall := Ins.branchZero src nz false rel :: jumpTo next (if nz then no else yes) second
    return if nz then (fall,taken,off) else (taken,fall,off)
  | .ret _ v _ =>
    let src ← reg fw.alloc v
    let seq := if src = 0 then [] else [Ins.set 0 (.mov src)]
    return (seq,seq,off)
  | _ =>
    let p := describe fw.alloc sl
    guard p.dest.isNone
    let seq ← p.ops.mapM fun op =>
      match op.src with
      | .dataOp i => some (Ins.set op.d i)
      | _ => none
    return (seq,seq,off+p.bytes.length)

private def liveSets (fn : SinterFunc) (b : Liveness.Flow) (ins : List RegSet) :=
  (b.slots.foldr (init := (Liveness.liveOut ins b,[])) fun sl (after,sets) =>
    let before := joinRegs (after.filter fun v => !(slotDefs sl).contains v) (slotUses fn sl)
    (before,before :: sets)).2

/-- Infer a candidate for a frameless entry, including fallthrough edges
and both displacement widths. Arcs needing register shuffles can still
be supplied directly to the checker. -/
def inferGraph (m : SinterModule) (w : X64.X64ModWitness) : Option (Graph Ins) := do
  let fn ← m.funcs[m.entryFunc.toNat]?
  let fw ← w.funcs[m.entryFunc.toNat]?
  let blocks := Liveness.flows fn (← fn.blockSlices)
  let ins ← Liveness.inputs blocks
  let mut nodes := []
  for (b,bi) in blocks.zipIdx do
    let blk ← fn.blocks[bi]?
    let mut off ← fw.blkOffs[bi]?
    for ((sl,live),i) in (b.slots.zip (liveSets fn b ins)).zipIdx do
      let live ← live.mapM fun v => do return (← reg fw.alloc v,v)
      let (no,yes,next) ← paths fw bi off sl
      let pos := Point.mk bi.toUInt16 (blk.startOp+i.toUInt32)
      nodes := Node.mk pos (BitVec.ofNat 64 (xBase+off)) live no yes :: nodes
      off := next
  return {prologue := [],nodes := nodes.reverse}

def validate (m : SinterModule) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  (inferGraph m w).any (check m code w.funcs[m.entryFunc.toNat]!.entryOff)

theorem validate_sound {m code w origin img args vs k out reserve table sp}
    (ok : validate m code w = true)
    (mapped : XMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code args vs reserve table sp)
    (can : Addr.canonical profile.feat.la57 sp = true)
    (ev : evalModule k m args vs = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs out s := by
  unfold validate at ok
  cases h : inferGraph m w with
  | none => rw [h] at ok; contradiction
  | some g =>
    rw [h] at ok
    exact simulation (g := g) ok mapped iso placed ((returnSlot_iff placed.1).mpr can) ev

end Sinter.Assurance.Native.RegGraph
