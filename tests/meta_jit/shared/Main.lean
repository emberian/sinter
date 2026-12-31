/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Compiler.IR.Basic

open Lean.IR

@[extern "sinter_test_shared"] opaque runBridge
  (app : Decl) (x y : Lean.Expr) : IO Lean.Expr

@[extern "sinter_test_escape"] opaque runEscape
  (n selected : USize) (pick forward capture : Decl) : IO Unit

@[extern "sinter_test_boxes"] opaque runBoxes (pick : Decl) : IO Unit

private def checkEscape (n : Nat) : IO Unit := do
  -- Alternate between aliasing a captured value and a supplied stack word.
  let selected := if n % 2 == 1 then 1 else n
  let ps := (Array.range n).map fun i => Param.mk ⟨i+1⟩ true .object
  let pick := Decl.fdecl `pick ps .object
    (.inc ⟨selected⟩ 1 false false (.ret (.var ⟨selected⟩))) { maxVar := n, maxJp := 0 }
  let args := ps.map fun p => Arg.var p.x
  let forward := Decl.fdecl `forward (ps.map fun p => {p with borrow := false}) .object
    (.vdecl ⟨n+1⟩ .object (.fap `pick._boxed args) (.ret (.var ⟨n+1⟩)))
    { maxVar := n+1, maxJp := 0 }
  let fixed := if n == 1 then #[] else #[Arg.var ⟨1⟩]
  let body := FnBody.vdecl ⟨2⟩ .object (.pap `forward fixed) (.ret (.var ⟨2⟩))
  let capture := Decl.fdecl `capture #[⟨⟨1⟩, false, .object⟩] .object
    (if n == 1 then .dec ⟨1⟩ 1 false false body else body)
    { maxVar := 2, maxJp := 0 }
  runEscape n.toUSize (selected-1).toUSize pick forward capture

def main : IO Unit := do
  let app := Decl.fdecl `testDirect #[⟨⟨1⟩, false, .object⟩, ⟨⟨2⟩, false, .object⟩] .object
    (.vdecl ⟨3⟩ .object (.fap `Lean.Expr.app._override #[.var ⟨1⟩, .var ⟨2⟩])
      (.ret (.var ⟨3⟩))) { maxVar := 3, maxJp := 0 }
  let x := Lean.mkBVar 12
  let y := Lean.mkBVar 34
  let actual ← runBridge app x y
  unless actual == Lean.mkApp x y do throw (IO.userError "wrong native Expr.app result")
  let words := (Array.range 16).map fun i => Param.mk ⟨i+1⟩ false .uint64
  runBoxes (.fdecl `lastWord words .uint64 (.ret (.var ⟨16⟩)) { maxVar := 16, maxJp := 0 })
  for n in [1:17] do checkEscape n
  IO.println "shared symbol, escaped closures and reference counts passed"
