-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr
import Sinter.Perceus.ObservationGraph

set_option autoImplicit false
namespace Sinter.Frontend.ObservationAdapterTest
open Sinter.Perceus

private def entry (name : String) : AnfFunDecl :=
  {name, params := [], body := .ret (.scalar 0)}

private def shape (target : Option Nat) : ResultShape :=
  {arms := [⟨0,[.scannedPtr 0]⟩], tagged := false, words := 1, boxedEntry := target}

private def worker (target : Nat) : AnfFunDecl :=
  {entry "worker" with signature := {returns := some (shape (some target))}}

/- Dropping the first slot moves the adapter from 2 to 1. Slot 2
   remains in range and belongs to an unrelated declaration. -/
private def before := [entry "_lam_0",worker 2,entry "box",entry "unrelated",worker 0]
private def after := compactAnnotations ⟨#[1,2,3,4],#[0,0,1,2,3]⟩ before

#guard after[0]!.signature.returns == some (shape (some 1))
#guard after[1]!.name == "box" && after[2]!.name == "unrelated"
#guard after[3]!.signature.returns == some (shape none)
#guard (ObservationGraph.build ⟨after,3⟩).exposed == #[false,true,false,true]

end Sinter.Frontend.ObservationAdapterTest
