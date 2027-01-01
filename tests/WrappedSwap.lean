-- SPDX-License-Identifier: AGPL-3.0-only
/-! A live alias of either the record or its array must still observe
the original order. Include equal and out-of-bounds positions. -/
set_option autoImplicit false
namespace WrappedSwap

structure Row where
  data : Array UInt32
  flag : Nat

def row (x : Nat) : Row :=
  ⟨#[x.toUInt32, (x+1).toUInt32, (x+2).toUInt32, (x+3).toUInt32], x % 3⟩

def swap (r : Row) (i j : Nat) : Row :=
  ⟨r.data.swapIfInBounds i j, 0⟩

def digest (xs : Array UInt32) :=
  xs.foldl (fun acc x => (acc * 131 + x.toNat) % 1000003) 17

def unique (n : Nat) :=
  let r := swap (row n) (n % 6) (n / 7 % 5)
  digest r.data + r.flag

def owner (n : Nat) :=
  let r := row n
  let q := swap r (n % 6) (n / 7 % 5)
  digest q.data + 13 * digest r.data + r.flag

def buffer (n : Nat) :=
  let a := (row n).data
  let q := swap ⟨a,0⟩ (n % 6) (n / 7 % 5)
  digest q.data + 13 * digest a

def high (n : Nat) :=
  digest (swap (row n) (2^80 + n) 2).data

-- The sort worker uses a Vector with a second, erased proof field.
def exchange (x : Vector UInt32 4) : Vector UInt32 4 := x.swap 0 3

def vector (n : Nat) :=
  let v : Vector UInt32 4 := #v[n.toUInt32,(n+1).toUInt32,(n+2).toUInt32,(n+3).toUInt32]
  let u := exchange v
  digest u.toArray + 13 * digest v.toArray

end WrappedSwap
