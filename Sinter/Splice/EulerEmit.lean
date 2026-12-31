/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.X64
import Sinter.Backend.Arm64
import Sinter.Splice.VectorEncoding

set_option autoImplicit false

namespace Sinter.Splice
open Sinter.Ir Sinter.Backend

structure Site (g v : Nat) where
  xp : AllocPlan
  ap : AllocPlan
  gpr : Fin g → VReg
  simd : Fin v → VReg
  liveThrough : List VReg := []
  flagsLive : Bool := false

namespace Site
variable {g v : Nat}

/-- The sentinel fails the bounds check before a register can be emitted. -/
def gp (p : AllocPlan) (r : VReg) : UInt8 :=
  match p.locOf r with
  | .physGpr i => i
  | _ => 255

def vec (p : AllocPlan) (r : VReg) : UInt8 :=
  match p.locOf r with
  | .physSimd i => i
  | _ => 255

variable (b : Site g v)

def xg (i : Fin g) : Fin 16 := Fin.ofNat 16 (X64.physGprOf (gp b.xp (b.gpr i))).toNat
def ag (i : Fin g) : A64.V := .ofNat 5 (Arm64.physGprOf (gp b.ap (b.gpr i))).toNat
def xv (i : Fin v) : X86.V := Fin.ofNat 16 (X64.physSimdOf (vec b.xp (b.simd i))).toNat
def av (i : Fin v) : A64.V := .ofNat 5 (Arm64.physSimdOf (vec b.ap (b.simd i))).toNat

end Site

structure Image where
  x64 : List (BitVec 8)
  arm64 : List (BitVec 8)
  deriving DecidableEq, Repr

def Image.append (a b : Image) : Image := ⟨a.x64 ++ b.x64, a.arm64 ++ b.arm64⟩

def Image.binary (bs : List (BitVec 8)) : ByteArray := ⟨(bs.map UInt8.ofBitVec).toArray⟩

namespace Euler
/-! Two independent row updates. Ports 0..3 hold a,b,c,d, port 4 holds
the symbol, port 5 the reduction multiplier (low limb 0x86), 6..9 are
scratch. All numbers here name logical ports, never machine registers. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
abbrev Port := Fin 10
abbrev File := Port → F

def row (x y : Port) : List (Instr Port) :=
  [⟨.swap,6,x⟩, ⟨.swap,7,4⟩, ⟨.copy,8,6⟩, ⟨.pmul,8,7⟩,  -- high × high
   ⟨.pmul,6,4⟩, ⟨.copy,9,x⟩, ⟨.pmul,9,7⟩, ⟨.xor,9,6⟩,   -- cross terms
   ⟨.swap,8,8⟩, ⟨.copy,6,8⟩, ⟨.pmul,6,5⟩, ⟨.xor,8,6⟩,
   ⟨.xor,9,8⟩,
   ⟨.swap,9,9⟩, ⟨.copy,6,9⟩, ⟨.pmul,6,5⟩, ⟨.xor,9,6⟩,
   ⟨.copy,6,x⟩, ⟨.pmul,x,4⟩, ⟨.xor,x,9⟩, ⟨.xor,x,y⟩, ⟨.copy,y,6⟩]

def code := row 0 1 ++ row 2 3
/-- Forward every port, the live SIMD neighbor and the pointer together.
The allocator can discard unused formals, so the continuation must read
even the ports that the splice will use as scratch. -/
def pressure : SinterFunc :=
  SinterFunc.ofSlots "continuant" 12 .i64
    #[.v128,.v128,.v128,.v128,.v128,.v128,.v128,.v128,.v128,.v128,.v128,.i64,.tok]
    #[{startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 12, tokParam := 12}]
    #[.tailCall 0 0 12 12] #[0,1,2,3,4,5,6,7,8,9,10,11]

theorem pressure_wf : checkModuleWf { funcs := #[pressure], entryFunc := 0 } = true := by
  decide +kernel

def allocated : Site 1 10 where
  xp := linearScanAlloc pressure 10 12
  ap := linearScanAlloc pressure 16 16
  gpr _ := 11
  simd i := i.val.toUInt16
  liveThrough := [4,5,10,11]
  flagsLive := true

def image : Image :=
  ⟨X86.bytes allocated.xv code, A64.bytes allocated.av code⟩

/-- Raw, fall-through code. Register files list the ten physical vector
indices in port order. Callers provide the input registers and continuation. -/
def writeKernel (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  let ports := List.finRange 10
  let regs (f : Port → Nat) := String.intercalate " " (ports.map fun i => toString (f i)) ++ "\n"
  IO.FS.writeBinFile (dir ++ "/x64.bin") (Image.binary image.x64)
  IO.FS.writeBinFile (dir ++ "/arm64.bin") (Image.binary image.arm64)
  IO.FS.writeFile (dir ++ "/x64.regs") (regs fun i => (allocated.xv i).val)
  IO.FS.writeFile (dir ++ "/arm64.regs") (regs fun i => (allocated.av i).toNat)

end Euler
end Sinter.Splice
