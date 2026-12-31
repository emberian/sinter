/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Jit.LazyStubJit
import Lean.Elab.Command

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Jit.LazyStubJitTest
open Sinter.Ir Sinter.Perceus Sinter.Jit.LazyStubJit

#print axioms lazyJit_eq_eagerEval
#print axioms lazyJit_anf
#print axioms Program.stencil_eq
#print axioms Native.replay_eq
#print axioms Native.checkedLink_ok
#print axioms Native.publish_ok
#print axioms Native.publish_verified
#print axioms JitTable.cached

local macro "#tooth " name:ident " : " prop:term : command =>
  `(theorem $name : $prop := by decide +kernel)

/-- The false edge names a broken declaration. The true edge calls the
same function twice, passing its first result to the second call. -/
def caller := SinterFunc.ofSlots "choose" 1 .i64
  #[.i64,.tok,.tok,.i64,.tok,.i64,.tok,.tok]
  #[{startOp := 0,endOp := 1,paramsOff := 0,paramsCnt := 1,tokParam := 1},
    {startOp := 1,endOp := 4,paramsOff := 1,paramsCnt := 0,tokParam := 2},
    {startOp := 4,endOp := 5,paramsOff := 1,paramsCnt := 0,tokParam := 7}]
  #[.brCond 0 1 1 0 2 1 0 1,
    .call .i64 3 4 1 0 1 2, .call .i64 5 6 1 1 1 4, .ret .i64 5 6,
    .tailCall 2 0 1 7] #[0,3]

def plusOne := SinterFunc.ofSlots "inc" 1 .i64 #[.i64,.tok,.i64]
  #[{startOp := 0,endOp := 2,paramsOff := 0,paramsCnt := 1,tokParam := 1}]
  #[.aluImm .add64 2 0 1,.ret .i64 2 1] #[0]

def broken := SinterFunc.ofSlots "broken" 1 .i64 #[] #[] #[] #[]
def witness := Program.ofModule {funcs := #[caller,plusOne,broken],entryFunc := 0}

#tooth wrong_index :
  ((JitTable.empty witness).install 0 (compile witness 1)).isNone = true
#tooth duplicate :
  (((JitTable.empty witness).resolve 1).install 1 (compile witness 1)).isNone = true
#tooth broken_is_invalid : checkFuncWf witness.abi.funcs broken = false
#tooth wrong_target : (Native.displacement 3 Native.firstText 1 3).isNone = true

#tooth stub_ordinal :
  (Native.stub 513 (Backend.CodeBuf.empty 0)).bytes.data.toList =
    [0xb8,1,2,0,0,0xff,0x24,0xc5,0,0x10,0,0x10]

/-- Keep all metadata intact but append one extra RET to a valid body.
The relocation pass can still link it. Replay must reject it. -/
def mutation : Bool := Id.run do
  let some s := (compile witness 1).code | return false
  let d := Native.destinations witness
  let b := s.native.buf.push8 0xc3
  let bad := {s with native := {s.native with buf := b}}
  return (Native.checkedLink d Native.firstText s).isSome &&
    (Native.link witness.size Native.firstText b).isSome &&
    (Native.checkedLink d Native.firstText bad).isNone

#tooth corrupted_stencil : mutation = true

def answer : Option StepOutcome → Option UInt64
  | some (.returned v ..) => some v
  | _ => none

def twice := lazyJit 8 witness [40] #[]
#tooth dead_skipped_and_helper_cached :
  answer twice.outcome = some 42 ∧ twice.table.compiled = [1,0] ∧
  twice.table.slots[2]?.join.isNone = true ∧ (twice.table.slots[1]?.join.bind (·.code)).isSome = true
#tooth short_fuel : (lazyJit 7 witness [40] #[]).outcome.isNone = true
#tooth invalid_args : (lazyJit 8 witness [] #[]).table.compiled = []
#print axioms dead_skipped_and_helper_cached

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

/-- Every declaration is statically reachable. Input zero selects the
cold chain, any positive input selects the hot chain. Both chains mix
ordinary calls with tail transfers, with one addition per procedure. -/
def workload (n hot : Nat) : AnfModule :=
  let arg := AnfAtom.var 0
  let add := fun v => AnfRhs.prim .add v (.scalar 1)
  {funcs := (List.range n).map fun i =>
    let body := if i == 0 then
        AnfExp.ifScalar arg (.tailCall 1 [arg]) (.tailCall hot [arg])
      else if i+1 == hot || i+1 == n then
        .letVal 1 (add arg) (.ret (.var 1))
      else if i % 2 == 0 then
        .letVal 1 (add arg) (.tailCall (i+1) [.var 1])
      else
        .letVal 1 (.directCall (i+1) [arg]) (.letVal 2 (add (.var 1)) (.ret (.var 2)))
    {name := s!"decl_{i}", params := [(0,.borrowed)],body}}

private def six : AnfModule :=
  let params := fun n => (List.range n).map fun i => (i,BorrowMode.borrowed)
  {funcs := [
    {name := "five",params := params 5
     body := .letVal 5 (.directCall 1 [.var 4,.var 3,.var 2,.var 1,.var 0,.scalar 6])
       (.letVal 6 (.prim .add (.var 0) (.var 5)) (.ret (.var 6)))},
    {name := "six",params := params 6
     body := .letVal 6 (.prim .mul (.var 0) (.var 1))
       (.letVal 7 (.prim .add (.var 6) (.var 2))
       (.letVal 8 (.prim .mul (.var 7) (.var 3))
       (.letVal 9 (.prim .add (.var 8) (.var 4))
       (.letVal 10 (.prim .mul (.var 9) (.var 5)) (.ret (.var 10))))))}]}

private def abiSmoke : IO Unit := do
  -- A specialized match on a pair of UInt32s can leave the untagged
  -- index's representation on the signature. Reading tagged 1 as a raw
  -- word would turn the test 1 < 3 into 3 < 3.
  let some indices := Program.ofRuntimeAnf {funcs := [
    {name := "inBounds", params := [(0,.borrowed)]
     signature := {slots := [(1,.rawWord 64,false)],result := .tagged63}
     body := .letVal 1 (.prim .bitOr (.var 0) (.scalar 0))
       (.letVal 2 (.prim .bitOr (.var 1) (.scalar 0))
       (.letVal 3 (.prim .lt (.var 2) (.scalar 3)) (.ret (.var 3))))}]}
    | throw (IO.userError "specialized layout")
  Native.withSession indices false fun s => do
    for (i,want) in [(1,3),(2,3),(3,1)] do
      let args := [tagScalar i]
      check ((← s.invoke args) == want) "specialized index representation"
      check (answer (evalModule 128 indices.eager args #[]) == some want) "SSA index representation"
  let some p := Program.ofAnf six | throw (IO.userError "stack argument layout")
  Native.withSession p false fun s => do
    let args := [1,2,3,4,5].map tagScalar
    check ((← s.invoke args) == tagScalar 283) "register or stack argument clobbered on a miss"
    check ((← s.invoke args) == tagScalar 283) "warm stack argument"
  let some hp := Program.ofRuntimeAnf {funcs := [
    {name := "read", params := [(0,.borrowed)]
     body := .letVal 1 (.directCall 1 [.var 0]) (.letVal 2 (.projField 1 0) (.ret (.var 2)))},
    {name := "box", params := [(0,.borrowed)]
     body := .letVal 1 (.ctorBox 5 [.var 0]) (.ret (.var 1))}]}
    | throw (IO.userError "runtime layout")
  Native.withSession hp false fun s => do
    check ((← s.invoke [tagScalar 73]) == tagScalar 73) "boxed projection"
    let first ← s.compiled
    check (first.any (· < Runtime.runtimeFuncs.size) && first.length < hp.size) s!"expected a runtime call, got {first}"
    check ((← s.invoke [tagScalar 41]) == tagScalar 41 && (← s.compiled) == first) "warm boxed projection"
    IO.println s!"PASS five register arguments, stack argument, boxed projection compiled={first.length}/{hp.size}"
  -- The two bodies call cold allocator helpers. Recompute their block
  -- order with those names in scope, then reject a shifted block witness.
  for i in [Runtime.runtimeFuncs.size:hp.size] do
    let some s := (compile hp i).code | throw (IO.userError "missing runtime stencil")
    let link := Native.checkedLink (Native.destinations hp) Native.firstText
    let shifted := {s.native with blocks := s.native.blocks.map (· + 1)}
    check ((link s).isSome && (link {s with native := shifted}).isNone) "runtime block layout"

def smoke : IO Unit := do
  check (Native.publish (.empty witness) 2 Native.firstText).isNone "published a malformed function"
  Native.withSession witness false fun s => do
    check ((← s.invoke [40]) == 42) "native return"
    check ((← s.compiled) == [1,0]) "native entered cold edge"
    check ((← s.invoke [71] 100) == 73 && (← s.compiled) == [1,0]) "native cache hit"
  let refused ← try
    Native.withSession witness false fun s => do
      let _ ← s.invoke [0]
      pure false
  catch err => pure (err.toString.contains "refused lazy JIT publication at slot 2")
  check refused "expected a checked failure on entering the broken helper"
  let some p := Program.ofAnf (workload 12 5) | throw (IO.userError "ANF layout")
  let test := fun (s : Native.Session p) => do
    for x in [7,0,5] do
      let args := [tagScalar x]
      let some expected := answer (evalModule 512 p.eager args #[]) | throw (IO.userError "bad SSA")
      check (expected == tagScalar (x + (if x == 0 then 7 else 4))) "ANF arithmetic"
      check ((← s.invoke args) == expected) "native and SSA results differ"
      if x == 7 then check ((← s.compiled).length == 5) "incorrect first branch"
    check ((← s.compiled).length == 12) "incorrect combined footprint"
  Native.withSession p false test
  IO.println "PASS lazy slots, cold edge refusal, calls and tail calls, changing inputs"

open Frontend in
private def kernelSmoke : IO Unit := do
  let natTy := KExpr.const (.mkSimple "Nat") []
  let entry := KName.mkSimple "bump"
  let env : KEnv := {decls := [.defn entry [] (.forallE .anonymous natTy natTy)
    (.lam .anonymous natTy (KExpr.mkApps (.const (.mkStr2 "Nat" "add") [])
      [.bvar 0,.lit (.natVal 1)])) none]}
  let p ← IO.ofExcept (Program.ofKEnv env entry)
  let args := [tagScalar 41]
  let r := lazyJit 512 p args #[]
  check (answer r.outcome == some (tagScalar 42)) "KEnv SSA result"
  Native.withSession p false fun s => do
    check ((← s.invoke args) == tagScalar 42) "KEnv X64 result"
    check ((← s.compiled) == r.table.compiled) "KEnv misses"
    IO.println s!"PASS KEnv compiled={(← s.compiled).length}/{p.size}"

open Frontend in
/-- The unavailable dependency is one step behind the cold stub. The
planner and the first two roots must never attempt to erase that body.
The last root reaches it and must invalidate the suspended session. -/
private def demandSmoke : IO Unit := do
  let nat := KExpr.const (.mkSimple "Nat") []
  let bool := KExpr.const (.mkSimple "Bool") []
  let pred := KExpr.forallE .anonymous nat bool
  let goal := KName.mkSimple "decision"
  let hot := KName.mkSimple "hot"
  let cold := KName.mkSimple "cold"
  let call := fun n x => KExpr.app (.const n []) (.lit (.natVal x))
  let body := KExpr.mkApps (.const (.mkStr2 "Bool" "or") []) [call hot 1, call cold 1]
  let eq := KExpr.mkApps (.const (.mkStr2 "Nat" "beq") []) [.bvar 0,.lit (.natVal 1)]
  let bad := KExpr.app (.const (.mkSimple "missing") []) (.bvar 0)
  let env : KEnv := {decls := [
    .defn goal [] bool body none, .defn hot [] pred (.lam .anonymous nat eq) none,
    .defn cold [] pred (.lam .anonymous nat bad) none]}
  let p ← IO.ofExcept (Program.ofKEnvLazy env goal)
  check (p.size == 3) "demand header reservation"
  let s ← Native.startDemand p
  check ((← s.invoke) == 3) "short circuit"
  let count ← s.compiledCount
  check ((← s.invoke false (some (goal,call hot 2))) == 1) "fresh decision root"
  check ((← s.compiledCount) == count + 1) "recompiled library"
  let refused ← try
    let _ ← s.invoke false (some (goal,call cold 1))
    pure false
  catch e => pure (e.toString.contains "unknownConstant")
  check refused "did not force the cold body"
  let closed ← try
    let _ ← s.invoke
    pure false
  catch e => pure (e.toString.contains "closed demand session")
  check closed "failed session reused"
  IO.println "PASS cold kernel body, fresh root, resident native code and refusal"

open Frontend in
private def primitiveSmoke : IO Unit := do
  let goal := KName.mkSimple "testPrimitive"
  let call := fun n => KExpr.mkApps (.const n [])
  let word := fun x => call (.mkStr2 "USize" "ofNat") [.lit (.natVal x)]
  let sum := call (.mkStr2 "USize" "add") [word 18,word 24]
  let toNat := call (.mkStr2 "USize" "toNat") [sum]
  let str := call (.mkStr3 "String" "Internal" "append") [.lit (.strVal "λ\x00"),.lit (.strVal "界")]
  let eq := fun a b => call (.mkStr2 "Nat" "beq") [a,.lit (.natVal b)]
  let checkGoal := fun body expected label => do
    let env : KEnv := {decls := [.defn goal [] (.const (.mkSimple "Bool") []) body none]}
    let p ← IO.ofExcept (Program.ofKEnv env goal)
    Native.withSession p false fun s => do check ((← s.invoke []) == expected) label
  checkGoal (eq toNat 42) 3 "USize sum"
  checkGoal (eq toNat 43) 1 "USize comparison"
  checkGoal (call (.mkStr2 "String" "beq") [str,.lit (.strVal "λ\x00界")]) 3 "UTF-8 append"
  checkGoal (call (.mkStr2 "String" "beq") [str,.lit (.strVal "λ\x00世")]) 1 "UTF-8 suffix"
  IO.println "PASS KEnv USize and UTF-8 primitives"

private def median (xs : Array Nat) : Nat := xs.qsort (· < ·) |>.getD (xs.size / 2) 0

private def sample (m : AnfModule) (preload : Bool) : IO Unit := do
  let args := [tagScalar 13]
  let expected := tagScalar 42
  let t₀ ← IO.monoNanosNow
  let some p := Program.ofAnf m | throw (IO.userError "benchmark layout")
  Native.withSession p preload fun s => do
    let result ← s.invoke args
    let cold := (← IO.monoNanosNow) - t₀
    let log ← s.compiled
    let count := if preload then 2000 else 30
    check (result == expected && log.reverse == List.range count) "wrong cold result or footprint"
    let mut latency := #[]
    for _ in [:101] do
      let start ← IO.monoNanosNow
      let x ← s.invoke args
      latency := latency.push ((← IO.monoNanosNow) - start)
      check (x == expected) "wrong warm result"
    let reps := 200000
    let start ← IO.monoNanosNow
    let last ← s.invoke args reps
    let elapsed := (← IO.monoNanosNow) - start
    check (last == expected && (← s.compiled) == log) "warm recompile or wrong result"
    let mode := if preload then "eager" else "lazy"
    IO.println s!"{mode} compiled={log.length}/{p.size} result={untagScalar result} cold_ms={cold.toFloat / 1e6} warm_us={(median latency).toFloat / 1e3} batch_us={elapsed.toFloat / (1000 * reps).toFloat}"

def bench (pairs : Nat) : IO Unit := do
  let m := workload 2000 30
  check (answer (evalModule 4096 (lowerAnfToSinterModule m) [tagScalar 13] #[]) ==
    some (tagScalar 42)) "reference lowering"
  for i in [:pairs] do
    sample m (i % 2 == 0)
    sample m (i % 2 != 0)

def run (args : List String) : IO Unit := do
  smoke
  abiSmoke
  kernelSmoke
  demandSmoke
  primitiveSmoke
  match args with
  | [] => pure ()
  | ["--bench",n] =>
    let some pairs := n.toNat? | throw (IO.userError "invalid sample count")
    unless pairs > 0 do throw (IO.userError "positive sample count required")
    bench pairs
  | _ => throw (IO.userError "expected --bench PAIRS")

end Sinter.Jit.LazyStubJitTest

def main (args : List String) : IO Unit := Sinter.Jit.LazyStubJitTest.run args
