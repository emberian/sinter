/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.IsleRules
import Sinter.Backend.X64
import Sinter.Backend.Arm64

/-! Executable forward and reverse rules. IsleTile proves equality with
the two ISA encodings without linking either proof library into the CLI. -/
set_option autoImplicit false
namespace Sinter.Core.Isle
open Sinter.Backend

private def encodeX (op : Op) : Option (List UInt8) := do
  let cmp := X64.encBinRr true 0x39 0 1
  let mem := fun (w : Bool) => Encoding.two 0x4d (if w then 0x89 else 0x8b)
  let bytes ← match op with
    | .header w => some (mem w ++ Encoding.two 0x24 0x1b)
    | .field w => some (mem w ++ Encoding.three 0x64 0x1b 8)
    | .array w => some (Encoding.four 0x4c (if w then 0x89 else 0x8b) 0x64 0xf3 ++ Encoding.one 24)
    | .pair _ => none
    | .select c => some (cmp ++ Encoding.four 0x48 0x0f (0x40 + X64.x64CondCode c.ir) 0xda)
    | .branch c => some (cmp ++ X64.encJcc (X64.x64CondCode c.ir) true 4)
    | .tagBranch => some (Encoding.four 0xa8 1 0x75 4)
    | .zeroBranch => some (X64.encBinRr true 0x85 0 0 ++ X64.encJcc 4 true 4)
    | .divide w =>
      let q := X64.encMov64ri 2 factor64 ++ Encoding.three 0x48 0xf7 0xe2 ++ X64.encShiftImm true 5 2 1
      some (if w then X64.encMov64rr 1 0 ++ q ++ Encoding.four 0x48 0x8d 0x14 0x52 ++
        X64.encBinRr true 0x29 1 2 else q)
  return bytes.view

open Arm64 in
private def encodeA (op : Op) : List UInt32 :=
  let word := fun w d => if w then encStr64UOff 2 13 d else encLdr64UOff 2 13 d
  match op with
  | .header w => [encAddReg true 13 16 1,word w 0]
  | .field w => [encAddReg true 13 16 1,word w 8]
  | .array w => [0x8b030c2d,word w 24]
  | .pair w => [if w then encStp64 2 2 3 1 8 else encLdp64 2 2 3 1 8]
  | .select c => [encCmpReg true 1 3,encCsel64 4 2 4 (armCondCode c.ir)]
  | .branch c => [encCmpReg true 1 3,0x54000040 + armCondCode c.ir]
  | .tagBranch => [0xf240003f,0x54000041]
  | .zeroBranch => [encCbz64 1 8]
  | .divide w => 0xd2955562 :: 0xf2b55542 :: encMulReg true 2 2 1 :: 0x8b4287e2 ::
      (if w then [0x8b02044d,encSubReg true 2 1 13] else [])

def machine (a : Arch) (op : Op) : Option (List UInt8) :=
  match a with
  | .x64 => encodeX op
  | .arm64 => some ((encodeA op).flatMap fun x => (Encoding.word x).view)

def compile (a : Arch) (d : ExprDAG) : Option (List UInt8) := do
  let f ← (selectForm a).apply? d
  if f = form a f.operation then machine a f.operation else none

theorem compile_formula (a : Arch) (d : ExprDAG) : compile a d = (recognize d).bind fun o =>
    if form a o = form a (form a o).operation then machine a (form a o).operation else none := by
  change ((recognize d).bind (fun o => some (form a o))).bind _ = _
  cases recognize d <;> rfl

def catalogue : List Op :=
  [.header false,.header true,.field false,.field true,.array false,.array true,.pair false,.pair true,
   .select .ult,.select .eq,.select .ne,.branch .ult,.branch .eq,.branch .ne,
   .tagBranch,.zeroBranch,.divide false,.divide true]

/-- One inverse for both targets. Compare the entire window, including
    prefixes and displacements. No byte suffix is silently ignored. -/
def inverse (a : Arch) (bytes : List UInt8) : List Op → Option ExprDAG
  | [] => none
  | op :: more =>
    if compile a op.dag = some bytes then some op.dag else inverse a bytes more

def liftBytesX64 (bs : List UInt8) := inverse .x64 bs catalogue
def liftBytesArm64 (bs : List UInt8) := inverse .arm64 bs catalogue

theorem inverse_compile {a : Arch} {bs : List UInt8} {d : ExprDAG} {ops : List Op}
    (ok : inverse a bs ops = some d) : compile a d = some bs := by
  induction ops with
  | nil => contradiction
  | cons op more ih =>
    rw [inverse] at ok
    split at ok
    · cases ok; assumption
    · exact ih ok

end Sinter.Core.Isle
