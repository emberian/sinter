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

@[extern "sinter_test_mixed"] opaque runMixed
  (wide target narrow single : Decl) : IO Unit

-- Argument 15 is the first integer overflow word. Argument 16 is the
-- ninth SSE value. Both start out as word slots in the interpreter ABI.
private def checkMixed : IO Unit := do
  let types : Array IRType := #[.uint64,.float,.uint64,.float32,.uint64,.float,
    .uint64,.float32,.uint64,.float,.uint64,.float32,.float,.float32,.uint64,.float]
  let ps := types.mapIdx fun i t => Param.mk ⟨i+1⟩ false t
  let stub := fun name args ty => Decl.fdecl name args ty .unreachable
    { maxVar := args.size, maxJp := 0 }
  let caller := fun name (d : Decl) =>
    let x : VarId := ⟨d.params.size+1⟩
    Decl.fdecl name d.params d.resultType
      (.vdecl x d.resultType (.fap d.name (d.params.map fun p => .var p.x)) (.ret (.var x)))
      { maxVar := x.idx, maxJp := 0 }
  let target := stub `mixedDouble ps .float
  let single := stub `mixedSingle #[⟨⟨1⟩,false,.float32⟩] .float32
  runMixed (caller `wide target) target (caller `narrow single) single

@[extern "sinter_test_rc"] opaque runRC
  (shared testTag bump drop replace discard dropBoth : Decl) : IO Unit

private def checkRC : IO Unit := do
  let unary := fun name borrow ty body => Decl.fdecl name #[⟨⟨1⟩, borrow, .tobject⟩] ty body
    { maxVar := 2, maxJp := 0 }
  let flag := fun (n : Nat) => FnBody.vdecl ⟨2⟩ .uint8 (.lit (.num n)) (.ret (.var ⟨2⟩))
  let shared := unary `shared true .uint8
    (.vdecl ⟨2⟩ .uint8 (.isShared ⟨1⟩) (.ret (.var ⟨2⟩)))
  let testTag := unary `testTag true .uint8
    (.case `T ⟨1⟩ .tobject #[.ctor ⟨`a, 42, 0, 0, 0⟩ (flag 1), .default (flag 0)])
  let bump := unary `bump false .tobject
    (.inc ⟨1⟩ 257 true false (.ret (.var ⟨1⟩)))
  let drop := unary `drop false .uint8 (.dec ⟨1⟩ 1 true false (flag 0))
  let replace := Decl.fdecl `replace #[⟨⟨1⟩, false, .object⟩, ⟨⟨2⟩, false, .object⟩] .object
    (.vdecl ⟨3⟩ .tobject (.reset 2 ⟨1⟩)
      (.vdecl ⟨4⟩ .object (.reuse ⟨3⟩ ⟨`b, 42, 2, 0, 0⟩ true #[.erased, .var ⟨2⟩])
        (.ret (.var ⟨4⟩)))) { maxVar := 4, maxJp := 0 }
  let discard := unary `discard false .tobject
    (.vdecl ⟨2⟩ .tobject (.reset 2 ⟨1⟩) (.dec ⟨2⟩ 1 true false (.ret .erased)))
  let dropBoth := Decl.fdecl `dropBoth #[⟨⟨1⟩, false, .tobject⟩, ⟨⟨2⟩, false, .tobject⟩] .tagged
    (.dec ⟨1⟩ 1 true false (.dec ⟨2⟩ 1 true false (.ret .erased))) {maxVar := 2, maxJp := 0}
  runRC shared testTag bump drop replace discard dropBoth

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
  checkMixed
  checkRC
  for n in [1:17] do checkEscape n
  IO.println "shared symbol, escaped closures and reference counts passed"
