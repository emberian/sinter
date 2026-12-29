-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.Dictionary
import Sinter.Frontend.OleanGraph
import Sinter.Frontend.LeanExpr

/- Compare the same erased program before and after SpecConstr in isolation.
Count constructor sites as well as RC allocations and shell reuse. -/
open Sinter.Frontend Sinter.Frontend.OleanPlugin Sinter.Perceus

private def measureLoopRc (m : AnfModule) (idx : Nat) (x : UInt64) : IO (UInt64 × Nat × Nat) := do
  let rc := perceusCompileModule m
  let some d := rc.funcs[idx]? | throw (IO.userError "missing entry")
  let [(p,_)] := d.params | throw (IO.userError "unexpected arity")
  match evalRcExp 2048 rc.funcs {} {owned := [(p,.scalar x)]} [] d.body with
  | .ok (.scalar n,h) => return (n,h.freshAllocs,h.reuseHits)
  | .ok _ => throw (IO.userError "non-scalar result")
  | .error e => throw (IO.userError s!"RC failure in {d.name} {repr e}")

def main (paths : List String) : IO Unit := do
  let entries := ["scState","scOption","scExcept"].map fun s => (s,KName.mkSimple s)
  let files ← paths.mapM fun path => IO.FS.readBinFile (System.FilePath.mk path)
  let .ok env := decodeOleanConeToKEnv files (entries.map Prod.snd)
    | throw (IO.userError "could not decode loops")
  let base := CompileEnv.indexed env
  let view := {base with prepareBody := Dictionary.prepare base, reduceApp? := Dictionary.reduce? base}
  let .ok cs := verifyAllCsimps env | throw (IO.userError "invalid csimp rules")
  let .ok (raw,ex,_) := eraseEntriesWith view entries 256 true false {} cs
    | throw (IO.userError "erasure failed")
  let opt := specConstr raw
  let before := (Sinter.Perceus.Specialize.count raw).box
  let after := (Sinter.Perceus.Specialize.count opt).box
  IO.println s!"Constructor sites before {before}, after {after}"
  unless before > 0 && after == 0 do
    throw (IO.userError s!"unexpected constructor count {repr opt}")
  for (name,i) in ex do
    for n in [0,1,23,64] do
      let (v,a,r) ← measureLoopRc raw i n
      let (w,b,s) ← measureLoopRc opt i n
      IO.println s!"{name}({n}) = {w}, RC (allocs, reuses) before ({a}, {r}), after ({b}, {s})"
      unless v == w && a + r > 0 && b == 0 && s == 0 do
        throw (IO.userError "unexpected RC measurement")
