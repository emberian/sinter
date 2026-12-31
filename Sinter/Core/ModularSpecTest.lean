/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.ModularSpec

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace Sinter.Core.ModularSpecTest
open Sinter.Ir Sinter.Perceus Sinter.Perceus.Specialize
open Sinter.Core.ModularSpec Sinter.Core.ParallelScc

#print axioms checkKey_sound
#print axioms reuse_eq
#print axioms build_eq
#print axioms modularSpec_eq_wholeCone
#print axioms Session.compile_eq_wholeCone

local macro "#tooth " name:ident " : " prop:term : command =>
  `(theorem $name : $prop := by decide +kernel)

private def useDict : AnfFunDecl :=
  { name := "map", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.projField 0 1)
      (.letVal 3 (.applyN (.var 2) [.var 1]) (.ret (.var 3))) }

private def method (op : AnfPrimOp) (name : String) : AnfFunDecl :=
  { name, params := [(0,.owned),(1,.owned)], signature := .scalars [0,1] true
    body := .letVal 2 (.prim op (.var 0) (.var 1)) (.ret (.var 2)) .tagged63 }

private def small := #[useDict, method .add "add", method .bitXor "xor"]

private def actual : Key :=
  ⟨0,[.box 7 [.pap 2 2 [.ref 0], .pap 1 2 [.ref 1]], .ref 2],3⟩

private def demanded : StaticArgKey :=
  ⟨[.box 7 [.lit 0, .pap 1 2 [.ref 0]], .ref 1],2⟩

private def testKey (w : Key) (k : StaticArgKey) :=
  (prepareLibrary small).bind fun lib => (checkKey lib w k).map Projection.lanes

/- Same width, tag and arity. Deleting the projected method must fail
even though deleting the other closure (with a capture) succeeds. -/
#tooth omitted_method_refused :
    testKey actual demanded = some [1,2] ∧
    testKey actual ⟨[.box 7 [.lit 0,.lit 0], .ref 1],2⟩ = none ∧
    testKey actual ⟨[.box 7 [.lit 0,.pap 2 2 [.ref 0]], .ref 1],2⟩ = none

#tooth unused_field_shared :
    testKey ⟨0,[.box 7 [.lit 99,.pap 1 2 [.ref 0]],.ref 1],2⟩ demanded = some [0,1]

#tooth escaping_dict :
    (project #[] [.EscapesWhole] ⟨0,[.box 7 [.lit 9,.lit 12]],0⟩).map Projection.shape =
      some ⟨[.box 7 [.lit 9,.lit 12]],0⟩

private def unusedCapture : AnfFunDecl :=
  { name := "constSecond", params := [(0,.owned),(1,.owned)], body := .ret (.var 1) }

-- Only saturated calls can use the target's dead-capture fact.
#tooth closure_demand :
    ((prepareLibrary #[unusedCapture]).bind fun lib =>
      project lib [.FieldsDemanded 0 1] ⟨9,[.pap 0 2 [.ref 0]],1⟩) =
        some ⟨⟨[.pap 0 2 [.lit 0]],0⟩,[]⟩ ∧
    ((prepareLibrary #[unusedCapture]).bind fun lib =>
      project lib [.EscapesWhole] ⟨9,[.pap 0 2 [.ref 0]],1⟩) =
        some ⟨⟨[.pap 0 2 [.ref 0]],1⟩,[0]⟩

#print axioms omitted_method_refused

private def requireSome {α : Type} (label : String) : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError label)

private def scalar (m : AnfModule) (x : UInt64) : IO UInt64 := do
  let some (.scalar y) := evalPureModule 2048 m [.scalar x]
    | throw (IO.userError "pure evaluation failed")
  return y

/-- The user supplies a dictionary. The projected method captures the
input. Alternate the spare between an open two-argument operation and a
closure with one capture. The new root also performs different work. -/
private def wrapper (i dest op : Nat) : AnfFunDecl :=
  { name := "user" ++ toString i, params := [(0,.owned)], signature := .scalars [0] true
    body := .letVal 1 (.mkPap 1 2 (if i % 2 == 0 then [] else [.var 0]))
      (.letVal 2 (.mkPap op 2 [.var 0])
      (.letVal 3 (.ctorBox 7 [.var 1,.var 2])
      (.letVal 4 (.prim .add (.var 0) (.scalar (i+1).toUInt64))
        (.tailCall dest [.var 3,.var 4]) .tagged63))) }

/-- Two scalar methods and 498 polymorphic declarations in a binary call
tree. Every node calls the incoming dictionary method, constructs the
child dictionary, and combines its children. All 500 are reachable. -/
private def generic (i : Nat) : AnfFunDecl :=
  let l := 2*i + 1
  let r := l+1
  let children : AnfExp :=
    if l ≥ 498 then .ret (.var 3) else
      let right := if r ≥ 498 then AnfExp.ret (.var 7) else
        .letVal 8 (.directCall (r+2) [.var 6,.var 3])
          (.letVal 9 (.prim .add (.var 7) (.var 8)) (.ret (.var 9)) .tagged63) .tagged63
      .letVal 4 (.mkPap (i%2) 2 [.scalar (i+1).toUInt64])
        (.letVal 5 (.mkPap (1-i%2) 2 [.var 1])
        (.letVal 6 (.ctorBox 7 [.var 5,.var 4])
        (.letVal 7 (.directCall (l+2) [.var 6,.var 3]) right .tagged63)))
  { name := "Std.foldMap" ++ toString i, params := [(0,.owned),(1,.owned)]
    signature := .scalars [1] true
    body := .letVal 2 (.projField 0 1)
      (.letVal 3 (.applyN (.var 2) [.var 1]) children .tagged63) }

def library : Array AnfFunDecl :=
  #[method .add "add", method .bitXor "xor"] ++ (Array.range 498).map generic

/-- Independent native oracle. Use the ordinary full call table with the
real global indices instead of our per-worker ABI stubs and fixup map. -/
private def compareNative (tc : Toolchain) (b : Build) : IO Unit := do
  let p ← requireSome "whole module preparation" (prepare tc.runtime b.anf.funcs.toArray)
  let ref ← requireSome "whole module emission" (compileFuncsSeq p.compile p.jobs)
  unless b.code.bytes == ref.bytes && b.code.obs == ref.obs do
    throw (IO.userError "rebound local stencils differ from full-table native emission")

private def compareFresh (tc : Toolchain) (ds : Array AnfFunDecl) (b : Build) : IO Unit := do
  let lib ← requireSome "full condensation" (prepareLibrary ds)
  let fresh ← requireSome "whole cone" (wholeCone tc lib (ds.size-1))
  unless fresh.anf.entryFunc == b.anf.entryFunc && fresh.anf.funcs.length == b.anf.funcs.length &&
      (fresh.anf.funcs.zip b.anf.funcs).all (fun (a,c) => (Frontend.UnitLower.sameDecl a c).isSome) &&
      fresh.workers.map (·.address) == b.workers.map (·.address) &&
      fresh.code.bytes == b.code.bytes && fresh.code.obs == b.code.obs do
    throw (IO.userError "cache-free build differs")
  let src : AnfModule := ⟨ds.toList,ds.size-1⟩
  let classic ← requireSome "original ANF specializer" (Specialize.build src [] {maxWorkers := 1024})
  for x in [0,7,82] do
    let y ← scalar src x
    unless (← scalar b.anf x) == y && (← scalar classic.out x) == y do
      throw (IO.userError "evaluation differs from input or original worker table")
  compareNative tc b

private def peer (dest value : Nat) : AnfFunDecl :=
  { name := "peer" ++ toString dest, params := [(0,.owned)], signature := .scalars [0] true
    body := .ifScalar (.var 0)
      (.letVal 1 (.prim .sub (.var 0) (.scalar 1)) (.tailCall dest [.var 1]) .tagged63)
      (.ret (.scalar value.toUInt64)) }

/-- Reverse the discovery order of a recursive group. Its local slots
are stable even though the linked procedure numbers change. -/
private def cycle (tc : Toolchain) : IO Unit := do
  let ds := #[peer 1 7, peer 0 11]
  let lib ← requireSome "cycle" (prepareLibrary ds)
  let first ← requireSome "first peer" (modularSpec {} tc lib 0)
  let cache := ({} : ModularSpec.Cache).commit first
  let next ← requireSome "other peer" (modularSpec cache tc lib 1)
  unless cache.hits next == (2,2) && (← scalar first.anf 5) == 11 &&
      (← scalar next.anf 5) == 7 do throw (IO.userError "recursive relocation")
  compareNative tc next
  let edit ← requireSome "cycle edit" (prepareLibrary (ds.set! 0 (peer 1 13)))
  let last ← requireSome "edited peers" (modularSpec cache tc edit 1)
  unless cache.hits last == (0,0) && (← scalar last.anf 5) == 13 do
    throw (IO.userError "a change must invalidate both peers")
  compareNative tc last

/-- Two specializations of the same declaration in a single root. -/
private def both : AnfFunDecl :=
  { name := "both", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 1 2 [.var 0])
      (.letVal 2 (.mkPap 2 2 [.var 0])
      (.letVal 3 (.ctorBox 7 [.var 2,.var 1])
      (.letVal 4 (.ctorBox 7 [.var 1,.var 2])
      (.letVal 5 (.directCall 0 [.var 3,.scalar 3])
        (.tailCall 0 [.var 4,.var 5]))))) }

private def sessionTests (tc : Toolchain) : IO Unit := do
  let lib ← requireSome "dictionary" (prepareLibrary small)
  let mut s : Session tc lib := {}
  for i in [:4] do
    let d := wrapper i 0 (if i == 2 then 2 else 1)
    let r ← requireSome "session root" (s.compile d)
    let saved ← requireSome "batch" r.saved
    unless s.batches.contains saved.imports == (i == 1 || i == 3) do
      throw (IO.userError "wrong import projection")
    compareFresh tc (small.push d) r.build
    s := s.commit r
  let multi ← requireSome "both shapes" (s.compile both)
  let names := multi.build.anf.funcs.map AnfFunDecl.name
  unless names.eraseDups.length == 5 && s.cache.hits multi.build == (4,4) do
    throw (IO.userError "distinct demanded methods must get distinct workers")
  compareFresh tc (small.push both) multi.build
  let r ← requireSome "recursive entry" (s.compile (peer lib.size 12))
  unless r.saved.isNone && (← scalar r.build.anf 7) == 12 do
    throw (IO.userError "recursion across the entry boundary")
  compareNative tc r.build
  let sample ← requireSome "dictBench graph" (prepareLibrary dictBench.funcs.toArray)
  let out ← requireSome "dictBench specialization" (modularSpec {} tc sample dictBench.entryFunc)
  unless (← scalar out.anf 15) == 42 && (count out.anf).pap == 0 &&
      (count out.anf).apply == 0 do throw (IO.userError "dictBench did not specialize")
  compareNative tc out

private def regression (tc : Toolchain) : IO Unit := do
  cycle tc
  sessionTests tc
  let lib ← requireSome "small" (prepareLibrary small)
  let mut cache : ModularSpec.Cache := {}
  for i in [:3] do
    let d := wrapper i 0 (if i == 2 then 2 else 1)
    let src ← requireSome "extend" (appendEntry lib d)
    let b ← requireSome "worker closure" (modularSpec cache tc src lib.size)
    let n := if i == 1 then 2 else 0
    unless cache.hits b == (n,n) do throw (IO.userError s!"small hits {cache.hits b}")
    compareFresh tc (small.push d) b
    cache := cache.commit b
  -- A forced collision in the digest routing layer still has to pass
  -- precise declaration comparison, including the PAP support table.
  let edited := small.set! 1 (method .mul "add")
  let mut changed ← requireSome "edited" (prepareLibrary edited)
  changed := changed.set! 1 {changed[1]! with digest := lib[1]!.digest}
  let d := wrapper 0 0 1
  let src ← requireSome "edited entry" (appendEntry changed d)
  let b ← requireSome "edited specialization" (modularSpec cache tc src lib.size)
  unless (← scalar b.anf 5) == 30 && (cache.hits b).1 == 0 do
    throw (IO.userError "collision accepted a stale method")
  compareNative tc b
  unless (modularSpec cache tc src lib.size 2).isNone do
    throw (IO.userError "a partial cone was published")

/-- Time request admission through relocation and cache publication.
Validation and printing run outside the timer. The first pass also pays
for the complete library analysis. -/
@[noinline] def benchmark (tc : Toolchain) (ds : Array AnfFunDecl) : IO Unit := do
  let coldStart ← IO.monoNanosNow
  let lib ← requireSome "library" (prepareLibrary ds)
  let mut session : Session tc lib := {}
  let mut samples : Array Nat := #[]
  for i in [:20] do
    let start ← if i == 0 then pure coldStart else IO.monoNanosNow
    let d := wrapper i 2 0
    let result ← requireSome "compile" (session.compile d)
    let next := session.commit result
    let dt := (← IO.monoNanosNow) - start
    let b := result.build
    -- Count the reusable rows in the returned batch. A batch hit
    -- bypasses all 500 individual lookups during compilation.
    let hits := session.cache.hits b
    let expected := if i == 0 then 0 else 500
    let saved ← requireSome "standalone library" result.saved
    let batchHit := session.batches.contains saved.imports
    unless batchHit == (i != 0) && next.batches.size == 1 &&
        hits == (expected,expected) && b.workers.size == 501 &&
        b.native.size == 501 && b.code.fixups.isEmpty &&
        next.cache.workers.size == 501 + i && next.cache.native.size == 501 + i do
      throw (IO.userError s!"pass {i+1} hits={hits} workers={b.workers.size} rows={next.cache.workers.size}")
    let srcAnf := (⟨(ds.push d).toList,ds.size⟩ : AnfModule)
    let answer ← scalar b.anf 7
    unless (← scalar srcAnf 7) == answer do throw (IO.userError "incorrect root result")
    IO.println (s!"pass={i+1} us={dt/1000} batchHit={batchHit} " ++
      s!"specReused={hits.1} nativeReused={hits.2} bytes={b.code.size} result={answer}")
    if i != 0 then samples := samples.push dt
    if i == 0 || i == 19 then compareFresh tc (ds.push d) b
    session := next
  let sorted := samples.qsort (· < ·)
  IO.println (s!"warm us min={sorted[0]!/1000} median={sorted[9]!/1000} " ++
    s!"mean={samples.sum/19000} max={sorted[18]!/1000}")

def run : IO Unit := do
  let tc ← requireSome "x64 runtime" (toolchain .x64)
  regression tc
  regression (← requireSome "arm64 runtime" (toolchain .arm64))
  IO.println "x64 and arm64 regressions passed"
  benchmark tc library

end Sinter.Core.ModularSpecTest

def main : IO Unit := Sinter.Core.ModularSpecTest.run
