-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace Widths

def crash (n : Nat) :=
  let xs := [n.toUInt32,n.toUInt32]
  xs.toArray.size

def u8 (n : Nat) :=
  let xs := ((List.range (n%7+2)).map (fun i => (n+i*11).toUInt8)).toArray
  xs.foldl (fun z b => (z * 257 + b.toNat)%1000003) 31

def u16 (n : Nat) :=
  let xs := ((List.range (n%7+2)).map (fun i => (n+i*11).toUInt16)).toArray
  xs.foldl (fun z b => (z * 257 + b.toNat)%1000003) 31

def u32 (n : Nat) :=
  let xs := ((List.range (n%7+2)).map (fun i => (n+i*11).toUInt32)).toArray
  xs.foldl (fun z b => (z * 257 + b.toNat)%1000003) 31

def f32 (n : Nat) :=
  let xs := ((List.range (n%7+2)).map (fun i => Float32.ofBits (n+i*11).toUInt32)).toArray
  xs.foldl (fun z b => (z*257 + b.toBits.toNat)%1000003) 31

def u64 (n : Nat) :=
  let xs := ((List.range (n%7+2)).map (fun i => (n+i*11).toUInt64)).toArray
  xs.foldl (fun z b => (z * 257 + b.toNat)%1000003) 31

def f64 (n : Nat) :=
  let xs := ((List.range (n%7+2)).map (fun i => Float.ofBits (n+i*11).toUInt64)).toArray
  xs.foldl (fun z b => (z*257 + b.toBits.toNat)%1000003) 31

def from32 (n : Nat) :=
  let xs := #[n.toUInt32, (n+11).toUInt32]
  xs.toList.foldl (fun z b => (z*257 + b.toNat)%1000003) 31
def fromF32 (n : Nat) :=
  let xs := #[Float32.ofBits n.toUInt32, Float32.ofBits (n+11).toUInt32]
  xs.toList.foldl (fun z b => (z*257 + b.toBits.toNat)%1000003) 31

def txt := "Aβ界🍋"
def valid (n : Nat) := if String.Pos.Raw.isValid txt ⟨n⟩ then 1 else 0
def contained (n : Nat) :=
  if String.Internal.contains txt (Char.ofNat n) then 1 else 0

end Widths
def main (args : List String) : IO Unit := do
 let n := (args.headD "0").toNat!
 for f in [Widths.crash,Widths.u8,Widths.u16,Widths.u32,Widths.f32,Widths.u64,Widths.f64,
      Widths.from32,Widths.fromF32,Widths.valid,Widths.contained] do
   IO.println (f n)
