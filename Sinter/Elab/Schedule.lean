/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Elab.Inspect

/-! An indented schedule elaborates into the closed, pure instruction set.
Keep source positions through expansion of compound steps. -/
set_option autoImplicit false
namespace Sinter.Elab
open Lean Lean.Elab Command

declare_syntax_cat sinterStep (behavior := both)
syntax &"specialize" : sinterStep
syntax &"specialize" "(" &"maxRounds" ":=" num ")" : sinterStep
syntax &"specialize" "(" &"budget" ":=" num ")" : sinterStep
syntax &"observe" : sinterStep
syntax &"capture" : sinterStep
syntax &"virtualize" : sinterStep
syntax &"narrow" : sinterStep
syntax &"unbox_contify" : sinterStep
syntax &"infer_borrows" : sinterStep
syntax &"elab_perceus" : sinterStep
syntax &"perceus_borrows" : sinterStep
syntax &"lower_ssa" : sinterStep
syntax &"lower_ssa" "(" &"tmc" ":=" &"true" ")" : sinterStep
syntax &"lower_ssa" "(" &"tmc" ":=" &"false" ")" : sinterStep
syntax &"regions" : sinterStep
syntax &"assert_zero_alloc" : sinterStep
syntax &"assert_min_reuses" num : sinterStep
syntax &"assert_max_pap" num : sinterStep
syntax &"assert_spills_le" num : sinterStep
syntax &"assert_code_bytes_le" num : sinterStep
syntax &"emit_certified" : sinterStep

syntax (name := scheduleCmd) "#sinter_schedule " ident " do " ppLine
  many1Indent(sinterStep) : command

private def parseStep (s : TSyntax `sinterStep) : CommandElabM (List ScheduleStep) := do
  match s with
  | `(sinterStep| specialize) => return [.specialize {}]
  | `(sinterStep| specialize (maxRounds := $n:num)) =>
    return List.replicate n.getNat (.specialize {})
  | `(sinterStep| specialize (budget := $n:num)) => return [.specialize {budget := n.getNat}]
  | `(sinterStep| observe) => return [.observe]
  | `(sinterStep| capture) => return [.capture]
  | `(sinterStep| virtualize) => return [.virtualize]
  | `(sinterStep| narrow) => return [.narrow]
  | `(sinterStep| unbox_contify) => return [.unboxContify]
  | `(sinterStep| infer_borrows) => return [.inferBorrows]
  | `(sinterStep| elab_perceus) => return [.elabPerceus]
  | `(sinterStep| perceus_borrows) => return [.inferBorrows,.elabPerceus]
  | `(sinterStep| lower_ssa) | `(sinterStep| lower_ssa (tmc := true)) => return [.lowerSsa true]
  | `(sinterStep| lower_ssa (tmc := false)) => return [.lowerSsa false]
  | `(sinterStep| regions) => return [.regions]
  | `(sinterStep| assert_zero_alloc) => return [.assertZeroFreshAlloc]
  | `(sinterStep| assert_min_reuses $k:num) => return [.assertMinReuses k.getNat]
  | `(sinterStep| assert_max_pap $k:num) => return [.assertMaxPap k.getNat]
  | `(sinterStep| assert_spills_le $k:num) => return [.assertMaxSpills k.getNat]
  | `(sinterStep| assert_code_bytes_le $k:num) => return [.assertMaxCodeBytes k.getNat]
  | `(sinterStep| emit_certified) => return [.emitCertifiedDualIsa]
  | _ => throwErrorAt s "unknown Sinter schedule step"

private def delta (before : Option Nat) (after : Nat) : String :=
  match before with
  | some x => if x == after then toString x else s!"{x} → {after}"
  | none => toString after

def showRows (rows : List Row) : String := Id.run do
  let mut prev : Option Row := none
  let mut lines := #[]
  for r in rows do
    let boxes := delta (prev.map (·.mem.boxes)) r.mem.boxes
    let paps := delta (prev.map (·.mem.paps)) r.mem.paps
    let reuse := delta (prev.map (·.mem.reuses)) r.mem.reuses
    let label := r.label ++ String.ofList (List.replicate (26-r.label.length) ' ')
    let mut line := s!"{label}  ANF boxes {boxes} | PAPs {paps} | reuses {reuse}"
    if let some n := r.slots then
      line := line ++ s!" | SSA slots {delta (prev.bind (·.slots)) n}"
    if let some u := r.usage then
      line := line ++ s!" | spills {u.xSpills}/{u.aSpills} | x64 {u.xBytes} B | ARM64 {u.aBytes} B [CERTIFIED]"
    lines := lines.push line
    prev := some r
  return String.intercalate "\n" lines.toList

elab_rules : command
  | `(#sinter_schedule $id:ident do $steps:sinterStep*) => do
    let i ← reflectInput id
    let mut located := #[]
    for st in steps do
      for op in ← parseStep st do
        located := located.push (st.raw, op)
    let ops := located.toList.map Prod.snd
    match runCertifiedSchedule i.raw ops with
    | .ok out =>
      modifyEnv fun env => schedules.modifyState env (·.insert i.name ops)
      logInfo m!"{i.name}\n{showRows out.rows}"
    | .error e =>
      let whereAt := (located[e.index]?.map Prod.fst).getD id.raw
      throwErrorAt whereAt "Sinter {e.step} failed: {e.reason}"

end Sinter.Elab
