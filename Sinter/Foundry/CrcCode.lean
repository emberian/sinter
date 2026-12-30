/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.FoundryBench
import Sinter.Backend.X64

/-! Frame-free SysV allocation for the closed CRC loop. The certificate
in CrcNative checks all arcs against these actual bytes at build time.
No interpreter, verifier or compiler is linked into the guest library. -/
namespace Sinter.Foundry.Crc
open Ir Backend Backend.X64
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def phys : VReg → PReg
  | 0 | 4 | 13 => rsi
  | 1 | 5 | 11 | 12 => rdx
  | 3 => r8
  | _ => rcx

private def scalar : SinterSlot → Option Encoding
  | .const64 _ d x => some (encMov64ri (phys d) x)
  | .aluImm .sub64 d x k =>
    some (encMov64rr (phys d) (phys x) ++ encGrp1Imm true 5 (phys d) k.toNat)
  | .aluImm op d x k => do
    let ext ← match op with
      | .shl64 => some 4
      | .lshr64 => some 5
      | .ashr64 => some 7
      | _ => none
    return encMov64rr (phys d) (phys x) ++ encShiftImm true ext (phys d) k.toUInt8
  | .alu op d x y => do
    let opc ← match op with
      | .and64 => some 0x21
      | .xor64 => some 0x31
      | _ => none
    let (u,v) := if phys d == phys y then (y,x) else (x,y)
    return encMov64rr (phys d) (phys u) ++ encBinRr true opc (phys d) (phys v)
  | _ => none

private def assemble : Option Encoding := do
  let key ← scalar (← fn.getSlot? 0)
  let .brCond c .. ← fn.getSlot? 3 | none
  let test := encBinRr true 0x85 (phys c) (phys c)
  let ops ← [4,5,6,7,8,9].mapM fun pc => do scalar (← fn.getSlot? pc)
  let body := ops.foldl (· ++ ·) Encoding.nil
  let .ret _ x _ ← fn.getSlot? 11 | none
  let forward := body.length + 2
  let backward := test.length + 2 + forward
  guard (backward ≤ 128 && forward < 128)
  return key ++ test ++ encJcc 4 true forward ++ body ++ encJmp true (-Int.ofNat backward) ++
    encMov64rr rax (phys x) ++ encRet

def text : ByteArray :=
  let code := assemble.get (by rfl)
  (code.write (CodeBuf.empty code.length)).bytes

end Sinter.Foundry.Crc
