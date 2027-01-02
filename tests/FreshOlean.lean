-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.OleanGraph

/-! Exercise the fresh file path with in-memory snapshots, not just
the kernel fixtures for the eager single-module decoder. -/
set_option autoImplicit false
namespace FreshOleanTest
open Sinter.Frontend Sinter.Frontend.OleanPlugin OleanTestBuilder

private def fresh (bin : ByteArray) (roots : List KName) : IO DecodedCone := do
  let path := "fixture.olean"
  let snapshots : ProjectInputs := ({} : ProjectInputs).insert path (bin,#[])
  decodeOleanConeLazy (← IO.mkRef {}) {enabled := some false} [path] [] roots
    (project := snapshots)

private def refuse (bin : ByteArray) (name reason : String) : IO Unit := do
  try
    discard (fresh bin [.mkSimple name])
  catch err =>
    if (toString err).contains reason then return
    throw err
  throw (IO.userError s!"missing refusal {reason} for {name}")

#eval do
  let roots := [KName.mkSimple "bigNat",.mkSimple "greeting",.mkSimple "extAdd",
                .mkSimple "slowBump",.mkStr2 "Token" "mk"]
  let a ← fresh sampleFullOleanV4 roots
  let .ok b := decodeOleanCone [sampleFullOleanV4] roots | throw (IO.userError "eager failure")
  unless a.kenv == b.kenv && a.operational.bodies == b.operational.bodies &&
      a.decoded == b.decoded && (a.kenv.findDecl? (.mkSimple "greeting")).isSome do
    throw (IO.userError "fresh roots, dependencies, rules or body order differ")
  for (name,bin,reason) in [
      ("nullp",nullPtrOlean,"nullPointer"), ("cyc",twoCycleExprOlean,"cyclicPointer"),
      ("unaligned",unalignedPtrOlean,"invalidPointer"), ("oob",outOfWindowPtrOlean,"invalidPointer"),
      ("rc1",nonPersistentRcOlean,"nonPersistentRc"), ("badstr",badStringOlean 500 0,"invalidString")] do
    let unused ← fresh bin [.mkSimple "unrelated"]
    unless unused.indexed == 1 && unused.decoded == 0 do
      throw (IO.userError s!"opened an unrequested body in {name}")
    refuse bin name reason
  -- Slot names and array extents are validated even without demand.
  refuse selfCyclicNameOlean "unrelated" "cyclicPointer"
  refuse (truncatedArrayOlean 999) "unrelated" "invalidArray"

#eval IO.FS.withTempDir fun root => do
  let dir := root / "lib" / "lean" / "Init"
  IO.FS.createDirAll dir
  let file := dir / "Sample.olean"
  let other := dir / "Other.olean"
  IO.FS.writeBinFile file sampleFullOleanV4
  let ready ← readPrefix #[file.toString]
  let run (path : System.FilePath) (project : ProjectInputs) : IO DecodedCone := do
    let catalog ← IO.mkRef ({} : ToolchainOleanCatalog)
    decodeOleanConeLazy catalog {enabled := some false}
      [path.toString] [] [.mkSimple "greeting"] (project := project) (early := some ready)
  let ok ← run file {}
  unless (ok.kenv.findDecl? (.mkSimple "greeting")).isSome do
    throw (IO.userError "missing prepared declaration")
  let reject (path : System.FilePath) (project : ProjectInputs) : IO Unit := do
    let r ← (run path project).toBaseIO
    unless r matches .error _ do throw (IO.userError "stale prepared input was used")
  let broken := ByteArray.empty
  -- Supplied bytes, a different path and a changed file on disk must
  -- all override the successful earlier read.
  reject file (({} : ProjectInputs).insert file.toString (broken,#[]))
  IO.FS.writeBinFile other broken
  reject other {}
  IO.FS.writeBinFile file broken
  reject file {}

end FreshOleanTest
