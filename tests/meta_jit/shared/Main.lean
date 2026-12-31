/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Compiler.IR.Basic

/-! Execute synthetic λRC fragments through the shared native provider. -/

open Lean.IR

@[extern "sinter_test_shared"] opaque runBridge
  (app : Decl) (x y : Lean.Expr) : IO Lean.Expr

@[extern "sinter_test_escape"] opaque runEscape
  (n selected : USize) (pick forward capture : Decl) : IO Unit

@[extern "sinter_test_boxes"] opaque runBoxes (pick : Decl) : IO Unit

@[extern "sinter_test_payload"] opaque runPayload
  (pack readDouble readSingle literal global : Decl) : IO Unit

private def checkPayload : IO Unit := do
  let types : Array IRType := #[.usize, .float, .float32, .uint32, .uint16, .uint8]
  let ps := types.mapIdx fun i t => Param.mk ⟨i+1⟩ true t
  let x : VarId := ⟨4096⟩
  let mut k := FnBody.setTag x 42 (.ret (.var x))
  for (idx, off) in [(5, 18), (4, 16), (3, 12), (2, 8), (1, 0)] do
    k := .sset x 1 off ⟨idx+1⟩ types[idx]! k
  let mut body := FnBody.vdecl x .object (.ctor ⟨`payload, 1, 0, 1, 19⟩ #[]) (.uset x 0 ⟨1⟩ k)
  for i in [:1500] do
    body := .vdecl ⟨1506-i⟩ .uint8 (.lit (.num 1)) body
  let pack := Decl.fdecl `pack ps .object
    body
    { maxVar := 4096, maxJp := 0 }
  let readField := fun name ty off => Decl.fdecl name #[⟨⟨1⟩, true, .object⟩] ty
    (.vdecl ⟨2⟩ ty (.sproj 1 off ⟨1⟩) (.ret (.var ⟨2⟩))) { maxVar := 2, maxJp := 0 }
  let literal := Decl.fdecl `literal #[] .object
    (.vdecl ⟨1⟩ .object (.lit (.str "α\x00β")) (.ret (.var ⟨1⟩))) { maxVar := 1, maxJp := 0 }
  let global := Decl.fdecl `readGlobal #[] .object
    (.vdecl ⟨1⟩ .object (.fap `testGlobal #[]) (.inc ⟨1⟩ 1 false true (.ret (.var ⟨1⟩))))
    { maxVar := 1, maxJp := 0 }
  runPayload pack (readField `doubleField .float 0) (readField `singleField .float32 8) literal global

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
  checkPayload
  for n in [1:17] do checkEscape n
  IO.println "shared symbol, escaped closures and reference counts passed"
