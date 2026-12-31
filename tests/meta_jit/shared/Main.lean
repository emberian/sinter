/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Compiler.IR.Basic

open Lean.IR

@[extern "sinter_test_shared"] opaque runBridge
  (app pick capture : Decl) (x y : Lean.Expr) : IO Lean.Expr

def main : IO Unit := do
  let app := Decl.fdecl `testDirect #[⟨⟨1⟩, false, .object⟩, ⟨⟨2⟩, false, .object⟩] .object
    (.vdecl ⟨3⟩ .object (.fap `Lean.Expr.app._override #[.var ⟨1⟩, .var ⟨2⟩])
      (.ret (.var ⟨3⟩))) { maxVar := 3, maxJp := 0 }
  -- The result aliases a borrowed argument. The caller owns the extra token.
  let ps := (Array.range 5).map fun i => Param.mk ⟨i+1⟩ true .object
  let pick := Decl.fdecl `pick ps .object
    (.inc ⟨1⟩ 1 false false (.ret (.var ⟨1⟩))) { maxVar := 5, maxJp := 0 }
  let capture := Decl.fdecl `capture #[⟨⟨1⟩, false, .object⟩] .object
    (.vdecl ⟨2⟩ .object (.pap `pick._boxed #[.var ⟨1⟩]) (.ret (.var ⟨2⟩)))
    { maxVar := 2, maxJp := 0 }
  let x := Lean.mkBVar 12
  let y := Lean.mkBVar 34
  let actual ← runBridge app pick capture x y
  unless actual == Lean.mkApp x y do throw (IO.userError "wrong native Expr.app result")
  IO.println "shared symbol, escaped closure and reference counts passed"
