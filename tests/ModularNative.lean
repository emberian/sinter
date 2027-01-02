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

open Sinter.Frontend Sinter.Perceus.LowerM in
/-- Deliberately mix cached and uncached rows, with publishers on both
sides of the pool limit. Compare against the stateful fold, including
after changing the first constant while leaving every ABI intact. -/
private def parallelLowering : IO Unit := do
  let keep := fun (s : String) => s.startsWith "keep"
  let schedule : UnitLower.Schedule := ⟨fun {_ _} => Sinter.Core.ParallelScc.stripedMap 8⟩
  let rt := Sinter.Runtime.runtimeFuncs
  let count := 2 * (closedCapacity + 4)
  let build := fun (old : UnitLower.Store) (parallel edit : Bool) =>
    let ds := (List.range count).map fun i =>
      let lit := if edit && i == 0 then count else i
      let a := AnfAtom.scalar lit.toUInt64
      let body := if i % 2 == 0 then AnfExp.letVal 0 (.ctorBox 0 [a]) (.ret (.var 0))
        else .ret a
      let name := (if i % 3 == 1 then "skip" else "keep") ++ toString i
      ({name, params := [], body} : AnfFunDecl)
    let (st,rc) := UnitLower.compileRC old keep ds (fun _ => 512) (if parallel then schedule else {})
    let step := UnitLower.step old keep
    if parallel then
      lowerModuleWith st step ⟨rc,0⟩ rt 512 Scalar.fuse (rows := UnitLower.lowerRows schedule old)
    else lowerModuleWith st step ⟨rc,0⟩ rt 512 Scalar.fuse
  let same := fun (a b : SinterModule) => a.entryFunc == b.entryFunc &&
    a.funcs.size == b.funcs.size && (a.funcs.zip b.funcs).all (fun (x,y) => Sinter.Opt.Dce.exactFuncEq x y)
  let (cold,serial) := build {} false false
  let (next,parallel) := build {} true false
  let (warm,reused) := build next true false
  let (edited,changed) := build warm true true
  let (_,fresh) := build {} false true
  let expected := cold.rcRows.toList.countP Option.isSome
  unless expected > 0 && expected < count && next.rcHits == 0 && next.ssaHits == 0 &&
      next.origins.size == count && warm.rcHits == expected && warm.ssaHits == expected &&
      edited.rcHits + 1 == expected && edited.ssaHits == 0 &&
      same serial parallel && same serial reused && same fresh changed && !same serial changed do
    throw (IO.userError "parallel lowering changed row order, pool addresses or cache hits")
  IO.println "PASS ordered SSA, mixed cache hits, full and edited constant pools"

open Sinter.Frontend in
/-- A caller-supplied closure pins the ANF table. Once the executable
dispatcher exists, only the private helper with no calls may disappear. -/
private def liftedSlots : IO Unit := do
  let ps := [(0,BorrowMode.owned),(1,.owned)]
  let m : AnfModule := ⟨[
    {name := "entry", params := ps, body := .letVal 2 (.directCall 1 [.var 0])
      (.letVal 3 (.applyN (.var 1) [.var 2]) (.ret (.var 3)))},
    {name := "_lam_1",params := [(0,.owned)],body := .ifScalar (.var 0) (.ret (.scalar 7)) (.ret (.scalar 8))},
    {name := "_lam_2",params := [(0,.owned)],body := .letVal 1 (.mkPap 3 2 [.var 0]) (.ret (.var 1))},
    {name := "_lam_3",params := ps,body := .ret (.var 0)}],0⟩
  let rt := Sinter.Runtime.runtimeFuncs
  let build := fun old n => lowerUnits old (fun _ => true) m
    [("entry",0),("make",2),("alias",2)] false rt 512
    (schedule := ⟨fun {_ _} => Sinter.Core.ParallelScc.stripedMap n⟩)
  let (a,cold) := build {} 1
  let (b,warm) := build cold 8
  let (flight,profiled) := lowerUnits warm (fun _ => true) m [("entry",0),("make",2),("alias",2)]
    false (Sinter.Runtime.flightRuntime false) 512 (profileHeap := true)
  unless profiled.ssaRows.isEmpty && profiled.ssaHits == 0 &&
      flight.ssa.funcs.any (fun f => f.name == "profile_alloc") do
    throw (IO.userError "profiling reused or published ordinary SSA rows")
  let (after,rebuilt) := build profiled 1
  unless rebuilt.ssaHits == 0 && after.ssa.funcs.size == a.ssa.funcs.size &&
      (after.ssa.funcs.zip a.ssa.funcs).all (fun (x,y) => Sinter.Opt.Dce.exactFuncEq x y) do
    throw (IO.userError "profiling leaked into a subsequent ordinary lowering")
  IO.println "PASS ordinary to profiled to ordinary with no SSA cache crossing"
  let names := ["entry","_lam_2","_lam_3"]
  unless cold.rcRows.size == 4 && warm.rcHits == 4 && warm.ssaHits == 4 &&
      a.summaries.map (·.name) == names && a.managed.map (·.name) == names && a.origins.size == 3 &&
      Inline.edges a.summaries[1]!.body == [2] &&
      a.exports == [("entry",rt.size),("make",rt.size+1),("alias",rt.size+1)] &&
      b.exports == a.exports && a.ssa.funcs.size == b.ssa.funcs.size &&
      (a.ssa.funcs.zip b.ssa.funcs).all (fun (x,y) => Sinter.Opt.Dce.exactFuncEq x y) do
    throw (IO.userError "lifted procedure, closure, export or cache slot mismatch")
  IO.println "PASS lifted slot removal, open closure, export aliases and warm cache"

def main : IO Unit := do
  parallelLowering
  liftedSlots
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
