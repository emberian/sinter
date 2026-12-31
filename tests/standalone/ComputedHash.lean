-- SPDX-License-Identifier: AGPL-3.0-only
-- The native runtime may cache this field. The standalone layout has
-- only the two source fields of 'item'.
inductive Chain where
  | root
  | item (parent : Chain) (name : String)
with
  @[computed_field] cached : Chain → UInt64
    | .root => 17
    | .item p s => mixHash p.cached (hash s)

@[extern "lean_nat_hash"] opaque literalHash (n : @& Nat) : UInt64

structure Entry (α : Type) where
  key : α
  used : Bool

def main (args : List String) : IO UInt32 := do
  let mut c := Chain.root
  for s in args do
    c := .item c s
    IO.println c.cached
    IO.println (literalHash s.toNat!)
  -- The projection callback is specialized inside a polymorphic map.
  let entries : List (Entry UInt64) := args.map fun s => ⟨s.toNat!.toUInt64, true⟩
  for key in entries.map (·.key) do IO.println key
  return 0
