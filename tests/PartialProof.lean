-- SPDX-License-Identifier: AGPL-3.0-only
/-! A dependent motive in List.brecOn returns a function. The closure
takes a proof argument even when the named worker erases that argument.
Trigger the indirect call without any dependencies from OpenNbe. -/
set_option autoImplicit false
namespace PartialProof
def plug (fs x : List Nat) := fs.foldl (fun xs n => n::xs) x

def focus {s : List Nat} (x fs : List Nat) (h : s = plug fs x) : Nat → List Nat
  | 0 => x
  | i+1 => match fs with
    | [] => []
    | f::rest => focus (f::x) rest h i
termination_by structural fs

def answer (n : Nat) := (focus (s := [3,2,5]) [5] [2,3] rfl n).length
#guard (List.range 5).map answer == [1,2,3,0,0]

-- A proof in the middle of a wide call must consume its closure
-- position without shifting the following word. Force wraparound.
def wideA (x y : UInt64) (_ : y = y) (z : UInt64) := x + 3*y + z
def wideB (x y : UInt64) (_ : y = y) (z : UInt64) := x + 3*y + z + 2
def wide (n : Nat) :=
  let v := n.toUInt64 + 0xffffffffffffffff
  let f := if n % 2 == 0 then wideA v else wideB v
  (f 0x4000000000000001 rfl 0x4000000000000011).toNat

-- All computational parameters may already be supplied while a
-- trailing proof is still outstanding.
def lastA (x : Nat) (_ : x = x) := x + 19
def lastB (x : Nat) (_ : x = x) := x + 21
def trailing (n : Nat) :=
  let f := if n % 2 == 0 then lastA n else lastB n
  f rfl

-- World-mode application drops the type and retains the proof slot.
def polyA (x : Nat) (α : Type) (_ : α) (_ : True) (y : Nat) := x + y + 17
def polyB (x : Nat) (α : Type) (_ : α) (_ : True) (y : Nat) := x + y + 19
def polymorphic (n : Nat) :=
  let f := if n % 2 == 0 then polyA (n+2) else polyB (n+2)
  f Nat (n+1) True.intro 0

def layouts (n : Nat) := wide n + trailing n + polymorphic n
#guard (List.range 5).map layouts == [57,66,63,72,69]

-- A partial application also specializes the operand and result
-- representations of generic workers. Exercise both spellings since
-- a forwarding stub for the proof alone can hide a second mismatch.
def echo {α : Type} (x : α) := x
def copy {α : Type} (x : α) := x
def echoP {α : Type} (x : α) (_ : True) := x
def copyP {α : Type} (x : α) (_ : True) := x
def generic (n : Nat) : Nat :=
  let f := if n % 2 == 0 then @echo UInt64 else @copy UInt64
  let g := if n % 2 == 0 then @echoP UInt64 else @copyP UInt64
  let hi := (0x8000000000000000 : UInt64)
  let x := n.toUInt64 + hi
  if (f x + hi).toNat != n then 1
  else if (g x True.intro + hi).toNat != n then 2
  else 0
#guard (List.range 8).all fun n => generic n == 0
end PartialProof
