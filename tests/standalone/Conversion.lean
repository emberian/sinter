-- SPDX-License-Identifier: AGPL-3.0-only

def main (args : List String) : IO Unit := do
  let text := args.head?.getD "aλ水🌲"
  for i in [:text.utf8ByteSize + 1] do
    IO.println (String.Pos.Raw.prev text ⟨i⟩).byteIdx
  -- Signed zero, gradual underflow, ties to even, overflow and NaN payloads.
  for bits in ([0, 0x8000000000000000, 0x3690000000000000, 0x3690000000000001,
                0x380fffffe0000000, 0x3810000000000000, 0x3ff0000010000000,
                0x3ff0000030000000, 0x47efffffe0000000, 0x47effffff0000000,
                0xfff0000000000000, 0x7ff876543210abcd] : List UInt64) do
    let x := (Float.ofBits bits).toFloat32
    IO.println x.toBits
    IO.println (Float32.ofBits x.toBits).toFloat.toBits
