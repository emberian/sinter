-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationParse

/-! An independent, pure cursor language. There are no parser equations
    registered in this module. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option Elab.async false
namespace CursorTest

structure Cursor where
  slice : String.Slice
  pos : slice.Pos

def Scan (α : Type) := Cursor → Option (α × Cursor)

instance : Monad Scan where
  pure x := fun c => some (x,c)
  bind p f := fun c => match p c with
    | none => none
    | some (a,c') => f a c'

instance {α : Type} : OrElse (Scan α) where
  orElse p q := fun c => match p c with
    | none => q () c
    | some r => some r

def expect (x : Char) : Scan Char := fun c =>
  if h : c.pos = c.slice.endPos then none
  else if c.pos.get h == x then some (c.pos.get h,⟨c.slice,c.pos.next h⟩)
  else none

def scan (xs : List Char) : Scan (List Char) := do
  let mut acc := Array.emptyWithCapacity xs.toArray.size
  for x in xs.toArray do
    acc := acc.push (← expect x)
  return acc.toList

def finish (p : Scan (List Char)) (s : String) : Except PUnit.{1} (List Char) :=
  match p ⟨s.toSlice,s.toSlice.startPos⟩ with
  | none => .error ⟨⟩
  | some (xs,_) => .ok xs

def original (p xs : List Char) := finish (scan p) (String.ofList xs)
def fallback (p q xs : List Char) := finish (scan p <|> scan q) (String.ofList xs)
def common (p : List Char) (x y : Char) :=
  match finish (scan (p ++ [x]) <|> scan (p ++ [y])) (String.ofList (p ++ [y])) with
  | .error _ => 0
  | .ok xs => xs.length

-- A successful step must return the actual character. Even if a few
-- tests happen to pass, a constant payload is not an exact observer.
def forged (xs : List Char) : Scan (List Char) := do
  let mut a := Array.emptyWithCapacity xs.toArray.size
  for c in xs.toArray do
    let _ ← expect c
    a := a.push 'x'
  return a.toList

def wrongValue (p xs : List Char) := finish (forged p) (String.ofList xs)

-- The kernel sees the honest traversal. The runtime executes the forgery.
@[implemented_by forged] def redirected (xs : List Char) := scan xs
def aliasScan (xs : List Char) := redirected xs
def wrongRuntime (p xs : List Char) := finish (aliasScan p) (String.ofList xs)

-- Every local step is fine but changing the order of the traversal
-- prevents the derived theorem from linking to this definition.
def backwards (xs : List Char) := scan xs.reverse
def wrongOrder (p xs : List Char) := finish (backwards p) (String.ofList xs)

section
local instance {α : Type} : OrElse (Scan α) where
  orElse p q := fun c => match q () c with
    | none => p c
    | some r => some r

-- This implementation would prefer the longer match on an input
-- where the left branch already succeeded.
def wrongChoice (p q xs : List Char) := finish (scan p <|> scan q) (String.ofList xs)
end

open Lean Meta Elab Command Sinter.Elab in
run_cmd liftTermElabM do
  for n in [``original,``fallback,``common] do
    let .defnInfo d ← getConstInfo n | throwError "expected definition"
    unless ObservationParse.candidate (← getEnv) d do throwError "unexpected screening of {n}"
    let (v,h) ← ObservationParse.plan d
    let ty ← mkEq (mkConst n) v
    addDecl (.thmDecl {name := n.appendAfter "_link",levelParams := [],type := ty,value := h})
    if (v.find? (fun e => e.isConstOf ``String.ofList || e.isConstOf ``scan)).isSome then
      throwError "intermediate representation survived at {n}"
    if n == ``common && (v.find? (·.isConstOf ``List.isPrefixOf)).isSome then
      throwError "shared prefix was scanned"
  for n in [``wrongValue,``wrongOrder,``wrongChoice,``wrongRuntime] do
    let .defnInfo d ← getConstInfo n | throwError "expected definition"
    let accepted ← withoutModifyingState do
      try
        let _ ← ObservationParse.plan d
        pure true
      catch e =>
        if e.isRuntime then throw e
        pure false
    if accepted then throwError "unsound recognition of {n}"

end CursorTest
