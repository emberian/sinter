-- SPDX-License-Identifier: AGPL-3.0-only
-- Arguments supply the payloads so no operation can be constant folded.
def sample (x y z : UInt32) : IO Unit := do
  let a := Float32.ofBits x
  let b := Float32.ofBits y
  let c := Float32.ofBits z
  IO.println a.toModel.toBits
  IO.println (Float32.ofModel a.toModel).toBits
  IO.println x.toNat.log2
  IO.println (a.fma b c).toBits
  IO.println (a * b + c).toBits
  IO.println (a - b).toBits
  IO.println (a / b).toBits
  IO.println (-a).toBits
  IO.println a.abs.sqrt.toBits
  IO.println a.isFinite
  IO.println a.isNaN
  IO.println (a == b)
  IO.println (a.toFloat.fma b.toFloat c.toFloat).toFloat32.toBits

  -- With x = 1, the exact product is 1 - 2^-104. A separately
  -- rounded multiply would give zero after subtracting one.
  let u := Float.ofBits (0x3ff0000000000000 + x.toUInt64)
  let v := Float.ofBits (0x3ff0000000000000 - 2 * x.toUInt64)
  IO.println (u.fma v (Float.ofBits 0xbff0000000000000)).toBits

def main (args : List String) : IO UInt32 := do
  for arg in args do
    match arg.splitOn "," with
    | [x,y,z] => sample x.toNat!.toUInt32 y.toNat!.toUInt32 z.toNat!.toUInt32
    | _ => return 2
  return 0
