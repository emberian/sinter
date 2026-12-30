-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.MonadUnboxTest
import Sinter.Frontend.LeanExpr
import Sinter.Runtime.Allocator
import Sinter.Perceus.TmcAndLayout

open Sinter.Frontend Sinter.Core Sinter.Perceus Sinter.Runtime Sinter.Ir

private inductive Kind where
  | opt | exc | estate
  deriving Repr

private def box (t : UInt16) (xs : List AnfAtom) : AnfExp :=
  .letVal 15 (.ctorBox t xs) (.ret (.var 15))

private def worker (k : Kind) (name : String) (g : Nat) : AnfFunDecl :=
  let ok := match k with
    | .estate => box 0 [.var 4,.var 1]
    | _ => .letVal 14 (.ctorBox 0 [.var 4,.var 1]) (box 1 [.var 14])
  let err := match k with
    | .opt => AnfExp.ret (.scalar 0)
    | .exc => box 0 [.var 5]
    | .estate => box 1 [.var 5,.var 1]
  {name,params := [(0,.owned),(1,.owned),(2,.owned)]
   body := .cases 0 [.mk 0 false [3,4,5,6] <|
    .cases 1 [.mk 0 false [7,8,9] <|
      .ifScalar (.var 2)
        (.letVal 10 (.prim .sub (.var 2) (.scalar 1)) <|
         .letVal 11 (.prim .add (.var 7) (.var 6)) <|
         .letVal 12 (.ctorBox 0 [.var 11,.var 8,.var 9])
           (.tailCall g [.var 0,.var 12,.var 10]))
        (.ifScalar (.var 3) err ok)] none] none}

private def sample (k : Kind) : AnfModule :=
  let use := AnfExp.cases 13 [.mk 0 false [14,15,16] <|
    .letVal 17 (.prim .add (.var 12) (.var 14)) (.ret (.var 17))] none
  let ok := AnfAlt.mk 1 false [11] (.cases 11 [.mk 0 false [12,13] use] none)
  let arms := match k with
    | .opt => [.mk 0 true [] (.ret (.scalar 97)),ok]
    | .exc => [.mk 0 false [18] (.ret (.var 18)),ok]
    | .estate => [.mk 0 false [12,13] use,.mk 1 false [12,13] use]
  let driver : AnfFunDecl :=
    {name := "entry",params := (List.range 8).map (·,.owned)
     body := .letVal 8 (.ctorBox 0 [.var 0,.var 1,.var 2,.var 3]) <|
      .letVal 9 (.ctorBox 0 [.var 4,.var 5,.var 6]) <|
      .letVal 10 (.directCall 1 [.var 8,.var 9,.var 7]) (.cases 10 arms none)}
  ⟨[driver,worker k "left" 2,worker k "right" 1],0⟩

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def compile (m : AnfModule) :=
  let rc := perceusCompileModule (inferBorrowsModule m) (eraseScalarRc := true)
  lowerAnfToSinterModule rc runtimeFuncs 512 Scalar.fuse Tmc.eligible

private def measureAlloc (m : SinterModule) (xs : List UInt64) (answer : UInt64) : IO UInt64 := do
  -- The boxed reference allocates context, state, product and sum in
  -- different size classes. Give each class room for its 32 KiB span.
  let (v,mem) ← match evalModule 150000 m (xs.map tagScalar) (mkFreshHeapArenas 262144 8192) with
    | some (.returned v mem _) => pure (v,mem)
    | some (.trapped code _ _) => throw (IO.userError s!"allocator or SSA trap {code}")
    | _ => throw (IO.userError "invalid transition or out of fuel")
  check (v == tagScalar answer) s!"expected {answer}, got {untagScalar v}"
  return mem[0]!.readMasked .w64 true 0 offAllocCount

-- Calling the adapter directly should rebuild exactly the original
-- tree. Check the tags and the state fields independently of the ANF
-- consumer, so a matching mistake in two conventions cannot pass.
private def checkAdapter (code : SinterModule) (g : Nat) (k : Kind) (err : Bool)
    (xs : List UInt64) : IO Unit := do
  let entry := {code with entryFunc := (runtimeFuncs.size + g).toUInt16}
  let some (.returned p mem _) := evalModule 150000 entry (xs.map tagScalar)
      (mkFreshHeapArenas 262144 8192) | throw (IO.userError "boxed entry")
  let read := fun x i => mem[0]!.readMasked .w64 true x i
  let tag := fun x => mem[0]!.readMasked .w16 true x 4
  let checkPair := fun pair answer => do
    let state := read pair 16
    check (read pair 8 == tagScalar answer && tag state == 0 &&
      read state 8 == tagScalar 58 && read state 16 == tagScalar 8 &&
      read state 24 == tagScalar 9) "boxed state"
  match k,err with
  | .opt,true => check (p == tagScalar 0) "none"
  | .exc,true => check (tag p == 0 && read p 8 == tagScalar 90) "error"
  | .estate,_ =>
    check (tag p == (if err then 1 else 0)) "EStateM tag"
    checkPair p (if err then 90 else 20)
  | _,false =>
    check (tag p == 1 && tag (read p 8) == 0) "success product"
    checkPair (read p 8) 20

def main : IO Unit := do
  let localWorkers := Structured.run (MonadUnbox.run MonadUnboxTest.helpers)
  let refs ← measureAlloc (compile localWorkers) [] 11
  check (refs == 0) s!"mutual ref helpers allocated {refs}"
  for k in [Kind.opt,.exc,.estate] do
    let original := sample k
    let opt := Structured.run (MonadUnbox.run original)
    let code := compile opt
    let wide := opt.funcs.filter fun d => d.params.length == 8 && d.signature.returns.isSome
    check (wide.length ≥ 2 && wide.all fun d => d.signature.returns.any fun s =>
      s.tagged && s.words == 4) s!"missing wide workers {repr k} {repr (wide.map (·.signature.returns))}"
    let some g := wide.findSome? (fun d => d.signature.returns.bind (·.boxedEntry))
      | throw (IO.userError "no public adapter")
    check (checkModuleWf code) "ill-formed worker code"
    let tails := code.funcs.toList.drop runtimeFuncs.size |>.countP fun d =>
      (d.decodeAllSlots.getD []).any fun | .tailCall _ _ 8 _ => true | _ => false
    check (tails ≥ 2) "missing frame-slot back edges"
    for err in [false,true] do
      let xs : List UInt64 := [if err then 1 else 0,20,90,3,7,8,9,17]
      let expected : UInt64 := if !err then 78 else match k with
        | .exc => 90 | .estate => 148 | .opt => 97
      checkAdapter code g k err xs
      let before ← measureAlloc (compile original) xs expected
      let after ← measureAlloc code xs expected
      check (before > 0 && after == 0) s!"{repr k} err={err} allocations {before} -> {after}"
      IO.println s!"PASS {repr k} err={err} allocations {before} -> {after}"
