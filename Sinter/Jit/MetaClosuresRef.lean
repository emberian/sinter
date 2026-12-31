/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Compiler.IR.Basic
import Lean.Compiler.NameMangling

set_option autoImplicit false
namespace Sinter.Jit.MetaAbiBridge
open Lean.IR

/-- Exact IR, raw address and owning adapter. Two zeroes denote an earlier
    miss, whose IR can still complete a recursive group in a later image. -/
abbrev Imports := Array (Decl × UInt64 × UInt64)
abbrev Runtime := Array (String × UInt64)

/-- The host resolves generated Lean symbols against the current process.
    Zero means unavailable. No extra FFI dependency for ordinary Sinter users. -/
abbrev Resolve := String → UInt64

def maxParams := 16
def maxFunctions := 128
def maxCodeBytes := 512 * 1024

/-- Lean 4.37.1 retains the world token in IR and the boxed ABI. Only the
    value arguments reach these C externs. Ref.set uses swap and drops the old
    value in IR. A take/put pair must use put, since the cell is empty. -/
def refCall? (f : FunId) (ys : Array Arg) : Option (String × Array Arg) :=
  match f, ys with
  | `ST.Prim.mkRef, #[.erased, .erased, a, _] => some ("ref.new", #[a])
  | `ST.Prim.Ref.get, #[.erased, .erased, r, _] => some ("ref.get", #[r])
  | `ST.Prim.Ref.take, #[.erased, .erased, r, _] => some ("ref.take", #[r])
  | `ST.Prim.Ref.put, #[.erased, .erased, r, a, _] => some ("ref.put", #[r, a])
  | `ST.Prim.Ref.swap, #[.erased, .erased, r, a, _] => some ("ref.swap", #[r, a])
  | _, _ => none

/-- A partial application names the owning wrapper in the IR. When only
    its raw declaration is hot, our adapter has the same owning signature. -/
def unwrapped? : FunId → Option FunId
  | .str base "_boxed" => some base
  | _ => none

def applyTarget (arity : Nat) : Option String :=
  match arity with
  | 0 => none
  | 1 => some "apply1"
  | 2 => some "apply2"
  | 3 => some "apply3"
  | 4 => some "apply4"
  | n => if n ≤ 256 then some "applyN" else none

end Sinter.Jit.MetaAbiBridge
