/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OleanCallback
import Sinter.Assurance.ObservationExit

set_option autoImplicit false
open Sinter Sinter.Assurance Sinter.Frontend Sinter.Ir Sinter.Perceus Sinter.Cert

#print axioms Project.Package.observeExit

def main (args : List String) : IO Unit := do
  let [file,dir] := args | throw (IO.userError "expected input .olean and output directory")
  let src := Source.olean (← IO.FS.readBinFile file)
  for name in ["idNat","poly","erasedAfter"] do
    let some ex := Project.Open.expose src (.mkSimple name)
      | throw (IO.userError s!"projection rejected {name}")
    have _native := ex.pkg.observeExit
    let some ⟨code,_⟩ := ex.linkedClient .tagged63
      | throw (IO.userError s!"open link failed {name}")
    for n in [0,1,42,4611686018427387903] do
      let w := tagScalar n
      let some (.returned v _ _) := evalModule 3 code [w] #[]
        | throw (IO.userError "linked client failed")
      unless v == w && (evalModule 2 code [w] #[]).isNone do
        throw (IO.userError "unexpected reply or step count")
    if name == "poly" then
      let some ⟨m,_⟩ := ex.withDispatcher | throw (IO.userError "callback link failed")
      let dispatch := {m with entryFunc := 0}
      for value in ([0,42,0x800000000000002a,0xffffffffffffffff] : List UInt64) do
        let some (.returned u us _) := evalModule 2 m [128] LogicalRelation.Example.papWorld.views
          | throw (IO.userError "callback export failed")
        let some (.returned v vs _) := evalModule 1 dispatch [u,128] us
          | throw (IO.userError "first dispatch failed")
        let some (.returned z _ _) := evalModule 1 dispatch [v,value] vs
          | throw (IO.userError "second dispatch failed")
        unless z == value do throw (IO.userError "callback chain changed payload")
      IO.println "Verified higher-order callback chain"
    IO.FS.writeBinFile (dir ++ "/" ++ name) ex.pkg.files.elf
    IO.println s!"Verified and linked {name} from slot {ex.module.entryFunc}"
  for name in ["answer","leftNat","changed","missing"] do
    if (Project.Open.expose src (.mkSimple name)).isSome then
      throw (IO.userError s!"unsound projection match for {name}")
