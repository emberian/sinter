/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.SelfHostCompiler
import Sinter.Backend.RuntimeTemplate
import Sinter.Object.DebugSym

open Sinter.Backend Sinter.Ir Sinter.Object.DebugSym

#print axioms Sinter.Core.ModularSpec.modularSpec_eq_wholeCone
#print axioms Sinter.Core.ModularSpec.Session.resolveDirect_eq
#print axioms Sinter.Frontend.Specialize.resumeClosed
#print axioms Sinter.Bootstrap.compileResident_eq

/-- Two self calls followed by two transfers to their respective owners.
    Tail jumps keep the callers distinct from the self-recursive pair. -/
private def sample (policy : FoldPolicy) (tailCalls := true) : Option (NativeImage Nat) := do
  let offsets := #[0,5,10,15]
  let mut buf := CodeBuf.empty 20
  let transfer : UInt8 := if tailCalls then 233 else 232
  for (target, opcode) in [(0,232),(1,232),(0,transfer),(1,transfer)] do
    buf := { (buf.push8 opcode).zeros 4 with
      fixups := buf.fixups.push ⟨buf.size+1,.func target,.rel32⟩ }
  let img := NativeImage.mk buf offsets offsets (offsets.map (fun i => #[i]))
  let m : SinterModule := {funcs := Array.replicate 4 default, entryFunc := 0}
  let out ← img.foldIdenticalProcs m policy id (fun _ pc _ => pc)
  return {out with buf := ← out.buf.resolve out.targets out.blocks}

private def symbols : Option ByteArray := do
  let image := ((CodeBuf.empty 66).pushU32LE 0x464c457f).zeros 62
  emitElf64Symtab #[("f",0,1),("f",1,1)] image.bytes 64 0 2

open Sinter.Perceus Sinter.Perceus.Specialize Sinter.Core.ModularSpec

private def dictionaries : IO Unit := do
  let (_,bank,some cold) := optimize {} dictBench [] true
    | throw (IO.userError "dictionary build refused")
  let (warm,_,some stats) := optimize bank dictBench [] true
    | throw (IO.userError "dictionary import refused")
  unless cold.hits == 0 && stats.hits == cold.workers && stats.hits > 0 do
    throw (IO.userError "dictionary graph missed")
  let some (.scalar 42) := evalPureModule 100 warm.val.1 [.scalar 15]
    | throw (IO.userError "wrong dictionary result")
  let changed := {dictBench with funcs := dictBench.funcs.map fun d =>
    if d.name != "method" then d else
      {d with body := .letVal 2 (.prim .add (.var 0) (.var 0)) (.ret (.var 2))}}
  let (next,_,_) := optimize bank changed [] true
  let some (.scalar 30) := evalPureModule 100 next.val.1 [.scalar 15]
    | throw (IO.userError "stale method")
  IO.println s!"PASS dictionary graph, {stats.hits} workers, changed method"

open Sinter.Frontend in
/-- A cone can omit the actual proof stored in PLift. An unresolved
    computational field in the very same constructor must still fail. -/
private def genericField : IO Unit := do
  let name := KName.mkSimple "PLift"
  let up := KName.mkStr2 "PLift" "up"
  let u := KName.mkSimple "u"
  let pi := KExpr.forallE .anonymous
  let paramTy := KExpr.sort (.param u)
  let ty := pi paramTy (.sort (.max (.succ .zero) (.param u)))
  let mk := pi paramTy (pi (.bvar 0) (.app (.const name [.param u]) (.bvar 1)))
  let kernel : KEnv := {decls := [.indBlock [⟨name,[u],ty,[name],[up],1,0,false,0⟩]
    [⟨up,[u],mk,name,0,1,1⟩] []]}
  let lower := fun level t n =>
    let expr := KExpr.mkApps (.const up [level]) [.const (.mkSimple t) [],.const n []]
    (EraseM.lowerExprCps 64 [] [] expr (fun a => pure (.ret a))).run {env := kernel}
  let .ok _ := lower .zero "True" (.mkStr2 "True" "intro")
    | throw (IO.userError "traversed a pruned proof")
  let .error (.unknownConstant n) := lower (.succ .zero) "Nat" (.mkSimple "missingValue")
    | throw (IO.userError "erased a computational field")
  unless n == .mkSimple "missingValue" do throw (IO.userError "unexpected missing field")
  IO.println "PASS instantiated proof and computational fields"

def main : IO Unit := do
  dictionaries
  genericField
  let some folded := sample {} | throw (IO.userError "fold failed")
  unless folded.targets == #[0,0,5,5] && folded.buf.size == 10 &&
      u32 folded.buf.bytes 1 == 2^32-5 && u32 folded.buf.bytes 6 == 2^32-10 do
    throw (IO.userError "recursive or transitive alias lost")
  let some same := sample {} false | throw (IO.userError "uniform fold failed")
  unless same.targets == #[0,0,0,0] && same.buf.size == 5 &&
      u32 same.buf.bytes 1 == 2^32-5 do
    throw (IO.userError "equivalent recursive calls did not share one body")
  for policy in [FoldPolicy.mk 1 [], FoldPolicy.mk 0 [1]] do
    let some kept := sample policy | throw (IO.userError "protected fold failed")
    unless kept.targets == #[0,5,10,15] do throw (IO.userError "protected alias")
  let some b := symbols | throw (IO.userError "symbol table refused")
  let sections := u64 b 40
  let rows := u64 b (sections+128+24)
  unless u64 b (sections+192+32) == 3 && u32 b (rows+24) == 1 && u32 b (rows+48) == 1 do
    throw (IO.userError "duplicate string")
  IO.println "PASS recursive folds, protected exports, shared strings"
