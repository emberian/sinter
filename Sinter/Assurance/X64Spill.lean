/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.EmitCorrect

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert

namespace Example

def pressure := SinterFunc.ofSlots "pressure" 11 .i64
  #[.i64,.i64,.i64,.i64,.i64,.i64,.i64,.i64,.i64,.i64,.i64,.tok,.i64,.i64,.i64,.i64,.i64,.i64,.i64,.i64,.i64,.i64]
  #[⟨0,11,0,11,11⟩]
  #[.alu .add64 12 0 1,.alu .add64 13 12 2,.alu .add64 14 13 3,.alu .add64 15 14 4,
    .alu .add64 16 15 5,.alu .add64 17 16 6,.alu .add64 18 17 7,.alu .add64 19 18 8,
    .alu .add64 20 19 9,.alu .add64 21 20 10,.ret .i64 21 11] #[0,1,2,3,4,5,6,7,8,9,10]
def spillM : SinterModule := {funcs := #[pressure],entryFunc := 0}

/-- Freeze the allocation for this test. Layout and certificate checks
    still run on the full IR and image. -/
private def homes : AllocPlan := ⟨10,0,1,0,#[.spill 0,.physGpr 3,.physGpr 2,.physGpr 1,.physGpr 0,
  .physGpr 9,.physGpr 8,.physGpr 7,.physGpr 6,.physGpr 5,.physGpr 4,.erased,
  .physGpr 3,.physGpr 3,.physGpr 3,.physGpr 3,.physGpr 9,.physGpr 9,.physGpr 9,
  .physGpr 9,.physGpr 9,.physGpr 9],[]⟩

private def spillImage : Option (ByteArray × X64.X64ModWitness) := do
  let rows ← measure spillM #[homes] X64.sizing 2147483647
  let fs := X64.witnesses spillM #[homes] rows
  let l ← layoutX64 spillM ⟨fs,#[]⟩
  return (ByteArray.mk ⟨l.bytes⟩, ⟨fs,l.obsRev.reverse.toArray⟩)

/-- #tooth Change MOV [RBP-48],RSI to MOV [RBP-40],RSI in the prologue,
    retaining the size and witness. -/
theorem spill_mutation :
    spillImage.any (fun (c,w) =>
      checkNativeModuleX64 spillM c w &&
      (c.data.toList.drop 15).take 4 == [0x48,0x89,0x75,0xd0] &&
      !checkNativeModuleX64 spillM (c.set! 18 0xd8) w) = true := by decide +kernel

end Example
end Sinter.Assurance
