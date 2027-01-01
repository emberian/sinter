/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative
import Sinter.Runtime.ProcBuilder

/-! `lake env lean --run tests/PreparedLayout.lean`.
    Replay the final bytes and live maps independently of sizing. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Backend Sinter.Backend.X64 Sinter.Runtime.AllocBuildM Sinter.Cert

#print axioms bodyWithFrame_position_independent
#print axioms frameLayout_rsp_aligned

-- Two calls with one stack argument. Place observation points before,
-- between and after them. Padding exercises the uncached suffix as well.
private def recursive (pad : Nat) := buildProc "prepared" 6 do
  let entry ← reserveBlock (List.replicate 6 .i64)
  let leaf ← reserveBlock
  let node ← reserveBlock [.i64]
  enterBlock entry
  let x := entry.params.head!
  endBrCond (← cmp .eq x (← constI64 0)) leaf [] node [x]
  enterBlock leaf
  endRet (← constI64 1)
  enterBlock node
  let mut k := node.params.head!
  for i in [:pad] do
    if i == 1024 then
      let more ← reserveBlock [.i64]
      endBr more [k]
      enterBlock more
      k := more.params.head!
    k ← aluI .add64 k 1
  obs 41
  let a ← callI64 0 (List.replicate 6 k)
  obs 42
  let b ← callI64 0 (List.replicate 6 a)
  obs 43
  endRet (← alu .add64 a b)

private def exampleCall (fn : SinterFunc) (p : PreparedFunc) (m : SinterModule) : IO Unit := do
  let some sl := fn.decodeAllSlots.bind (·.find? fun
      | .call .. => true
      | _ => false) | throw (IO.userError "call missing")
  let some dst := (slotDefs sl).head? | throw (IO.userError "result missing")
  let info := {p.info with delayed := some dst}
  let some encoder := (prepareBody true (some m) p.callLiveByTok fn p.plan info p.setup).val sl
    | throw (IO.userError "call preparation failed")
  let some plain := (prepareBody true (some m) p.callLiveByTok fn p.plan info Encoding.nil).val sl
    | throw (IO.userError "call without setup failed")
  unless p.setup.length > 0 && encoder.length == p.setup.length + plain.length do
    throw (IO.userError "delayed setup was dropped or counted twice")
  let (_,saves,fp,bytes) := (replayFrame fn p.plan true).2
  unless ((if fp then 8 else 0) + 8 * saves.length + bytes) % 16 == 8 do
    throw (IO.userError "misaligned call frame")
  for pc in [0,15,16,129,4096] do
    let initial := (CodeBuf.empty 0).zeros pc
    let raw := encoder.write initial
    unless raw.fixups.size == 1 && raw.fixups[0]!.offset >= pc + p.setup.length + 1 do
      throw (IO.userError "missing relocation after frame setup")
    if (raw.resolve #[raw.fixups[0]!.offset + 4 + 2147483648] #[]).isSome then
      throw (IO.userError "out-of-range rel32 accepted")
    for target in [4,8192] do
      let some patched := raw.resolve #[target] #[] | throw (IO.userError "resolution failed")
      let some direct := bodyWithFrame true (some m) p.callLiveByTok fn p.plan #[target] info p.setup pc sl
        | throw (IO.userError "direct call failed")
      unless patched.bytes == (direct.write initial).bytes do
        throw (IO.userError s!"call changed at offset {pc} with target {target}")

private def test (pad : Nat) (order : Array Nat) : IO Unit := do
  let fn := {recursive pad with nativeOrder := order}
  let m : SinterModule := {funcs := #[fn], entryFunc := 0}
  unless checkModuleWfFast m do throw (IO.userError "invalid sample")
  let some d := decodeNative fn | throw (IO.userError "decode failed")
  let p := prepare fn d true
  let some t := plannedTemplate true m fn d p.plan | throw (IO.userError "template failed")
  let some out := t.buf.resolve #[t.target] #[t.blocks] | throw (IO.userError "fixup failed")
  unless t.buf.fixups.size == 2 do throw (IO.userError "lost one of the call fixups")
  if pad == 0 && !(t.witness.shortFlags.any fun p => p.1 || p.2) then
    throw (IO.userError "expected branch relaxation")
  let w : X64ModWitness := ⟨#[t.witness], out.obs⟩
  let replay := stepX64With true m w {} 0
  unless out.obs.size == 3 && checkLayout replay out.bytes out.obs do
    throw (IO.userError "replay disagrees on code or absolute observations")
  let shifted := out.obs.modify 1 fun r => {r with nativeOff := r.nativeOff + 1}
  if checkLayout replay out.bytes shifted then throw (IO.userError "stale observation accepted")
  if pad == 0 then exampleCall fn p m
  IO.println s!"PASS {pad} padding slots, {out.bytes.size} bytes, {out.obs.size} observations"

def main : IO Unit := do
  test 0 #[]
  test 0 #[0,2,1]
  test 2100 #[0,2,3,1]
  let program : Sinter.Perceus.HeapProgram := ⟨Sinter.Runtime.allocatorModule, .runtime⟩
  let some (code,w) := emitHeapX64 program | throw (IO.userError "runtime emission failed")
  unless checkHeapX64 program code w do throw (IO.userError "runtime replay failed")
  if checkHeapX64 program (code.set! 0 (code[0]! ^^^ 1)) w then
    throw (IO.userError "corrupt code accepted")
  IO.println s!"PASS checked heap runtime, {w.funcs.size} functions"
