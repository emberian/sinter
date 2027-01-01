-- SPDX-License-Identifier: AGPL-3.0-only
import tests.ByteFold

/-! A process root disables the small-module method expansion path.
Exercise the actual generic callbacks alongside the full byte loop.
The externally provided count must agree with an independent oracle. -/
set_option autoImplicit false
namespace ByteFold
def hi : UInt64 := 0x8000000000000000
def sliced (n : Nat) : Nat :=
  let a := data n
  let k : UInt64 := 0x8000000000000001 + n.toUInt64
  let r := a.foldl (fun (h : UInt64) x => (h ^^^ k)*31 + x.toUInt64) k 0 (n+1)
  (r % 1000000007).toNat
def dyn (n : Nat) : Nat :=
  let a := data n
  let k : UInt64 := 0x8000000000000001 + n.toUInt64
  let f := if n%2 == 0 then (fun (h : UInt64) (x : UInt8) => (h ^^^ k)*31 + x.toUInt64)
    else (fun (h : UInt64) (x : UInt8) => (h ^^^ k)*31 + x.toUInt64 + 1)
  let r := a.foldl f k
  (r % 1000000007).toNat
def idFold (n : Nat) : Nat :=
  let a := data n
  let k := hi + n.toUInt64
  let r := a.foldl (fun (h : UInt64) _ => h) k 0 (n+1)
  (r+hi).toNat
def inc (n : Nat) : Nat :=
  let a := data n
  let k := hi + n.toUInt64
  let r := a.foldl (fun (h : UInt64) _ => h+1) k 0 (n+1)
  (r+hi).toNat
def incByte (n : Nat) : Nat :=
  let a := data n
  let k := hi + n.toUInt64
  let r := a.foldl (fun (h : UInt64) x => h+x.toUInt64) k 0 (n+1)
  (r+hi).toNat
def noHi (n : Nat) : Nat :=
  let a := data n
  let k := n.toUInt64
  let r := a.foldl (fun (h : UInt64) x => h+x.toUInt64) k 0 (n+1)
  r.toNat
def constHi (n : Nat) : Nat :=
  let a := data n
  let k := hi + n.toUInt64
  let r := a.foldl (fun (_ : UInt64) _ => k) k 0 (n+1)
  (r+hi).toNat
def small (n : Nat) : Nat :=
  let a := data n
  let r := a.foldl (fun (_ : Nat) x => x.toNat) 0 0 (n+1)
  r
def generic {α β} (g : α → β → α) (z : α) (x : β) := g z x
def pair (n : Nat) : Nat :=
  let k := hi + n.toUInt64
  (generic (fun h (y : UInt8) => h+y.toUInt64) k (n+2).toUInt8 + hi).toNat
def opt (n : Nat) : Nat :=
  let a := data n
  let k := hi + n.toUInt64
  match a.foldlM (fun h x => some (h+x.toUInt64)) k 0 (n+1) with
  | some v => (v+hi).toNat | none => 0
def array (n : Nat) : Nat :=
  let a := data n
  let k := hi + n.toUInt64
  ((a.data.foldl (fun h x => h+x.toUInt64) k 0 (n+1)) + hi).toNat
end ByteFold

def main (args : List String) : IO Unit := do
  let n := (args.headD "0").toNat!
  for f in [ByteFold.sliced, ByteFold.dyn, ByteFold.idFold, ByteFold.inc, ByteFold.incByte, ByteFold.noHi, ByteFold.constHi, ByteFold.small, ByteFold.pair, ByteFold.opt, ByteFold.array] do IO.println (f n)
