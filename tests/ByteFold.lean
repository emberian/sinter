-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
/-! The checksum depends on byte order, the captured input, and the
    initial state. Full-range folds may use the typed loop. Nonzero
    starts and bounds taken from a different array must retain slicing. -/
namespace ByteFold

def build (n : Nat) : Nat → ByteArray → ByteArray
  | 0, a => a
  | i+1, a => build n i (a.push ((i*257 + n + 2) % 256).toUInt8)
def data (n : Nat) := build n n ByteArray.empty

def fold (n : Nat) : Nat :=
  let a := data n
  a.foldl (fun h x => (h*131+x.toNat+n) % 1000000007) (n+17)

def wide (n : Nat) : Nat :=
  let a := data n
  let k : UInt64 := 0x8000000000000001 + n.toUInt64
  let r := a.foldl (fun (h : UInt64) x => (h ^^^ k)*31 + x.toUInt64) k
  (r % 1000000007).toNat

def pairs (n : Nat) : Nat :=
  let a := data n
  let r := a.foldl (fun (h : Nat × Nat) x => (h.1+x.toNat, h.2+h.1)) (n,17)
  r.1+r.2

def slice (n : Nat) : Nat :=
  let a := data n
  a.foldl (fun h x => (h*131+x.toNat+n) % 1000000007) (n+17) (n%4) (n-1)

def cap (n : Nat) : Nat :=
  let a := data n
  let limit := data (n+3)
  a.foldl (fun h x => (h*131+x.toNat+n) % 1000000007) (n+17) 0 limit.size
def short (n : Nat) : Nat :=
  let a := data n
  let limit := data (n/2)
  a.foldl (fun h x => (h*131+x.toNat+n) % 1000000007) (n+17) 0 limit.size

def past (n : Nat) : Nat :=
  let a := data n
  a.foldl (fun h x => (h*131+x.toNat+n) % 1000000007) (n+17) (n+1)

#guard wide 1 == 3
#guard pairs 0 == 17 && fold 0 == 17 && past 33 == 50
end ByteFold
