/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.WasmLocals

open Sinter.Frontend.Wasm Sinter.Backend

def main : IO Unit := do
  for top in [63,64,65,127,128,65536] do
    -- A get before a set carries top around the back edge. Local zero
    -- lives strictly inside the loop and cannot reuse the carried slot.
    let f : WasmFunc := ⟨0,List.replicate (top+1) .i64,
      [.loop none [.localGet top,.drop,.i64Const 3,.localSet 0,.localGet 0,.drop,
        .i64Const 4,.localSet top,.br 0]]⟩
    let some g := WasmLocals.compact 0 f | throw (IO.userError "compaction failed")
    let [.loop _ [.localGet x,_,_,.localSet y,.localGet z,_,_,.localSet u,_]] := g.body
      | throw (IO.userError "bad body")
    unless x != y && x == u && y == z && g.locals.length == 2 do
      throw (IO.userError s!"overlapping locals at {top}")
  IO.println "Wasm local word boundaries passed"
