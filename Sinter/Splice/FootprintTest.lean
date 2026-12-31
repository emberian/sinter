/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Splice.SbpfBackend

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
namespace Sinter.Splice.FootprintTest
open FactCtx Trjitt.Sbpf

def layout : ArenaLayout := ⟨8,64,#[⟨0,"data",8,64,4⟩]⟩
def ref : SliceRef := ⟨0,4,28⟩
def out : SliceRef := ⟨0,36,28⟩
def short : SliceInvariant := .canonicalBbLimbs 5
def long : SliceInvariant := .nonZeroBytes 24
def facts : FactCtx := [(ref,short),(ref,long)]

/-- Both facts start at byte 12. Their reads end at 32 and 36.
    The alias at 32 can destroy only the second fact. -/
theorem boundaries :
    checkArenaLayout layout = true ∧
    killOverlapping layout facts ⟨0,24,1⟩ = [(ref,short)] ∧
    killOverlapping layout facts ⟨0,23,2⟩ = [] ∧
    killOverlapping layout facts ⟨0,28,1⟩ = facts ∧
    killOverlapping layout facts ⟨0,0,4⟩ = facts ∧
    killOverlapping layout facts ⟨0,0,5⟩ = [] ∧
    killOverlapping layout facts ⟨0,6,0⟩ = facts ∧
    killOverlapping layout [(ref,.canonicalBbLimbs 0)] ⟨0,0,8⟩ =
      [(ref,.canonicalBbLimbs 0)] ∧
    killOverlapping layout facts ⟨1,0,1⟩ = [] := by decide +kernel

def prog (off : Nat) : ContractProg :=
  {name := "footprint", layout, numVars := 1, splices := #[], cuBudget := 512
   body := .all [.letConst 0 7,.guardCanonExt5 1 ref,.storeSlice .b1 ref off 0,
      .ext5AddAssign out ref ref]}

def flow (off : Nat) : Option FactCtx :=
  match compileStmSbpf (prog off) (allocContractVars 1) (.storeSlice .b1 ref off 0) facts [] with
  | .ok (_,ctx,_) => some ctx
  | .error _ => none

theorem store :
    flow 19 = some [] ∧ flow 20 = some [(ref,short)] ∧
    flow 24 = some facts ∧ flow 28 = none := by decide +kernel

def heap : ByteArray := (ByteArray.mk (Array.replicate 72 0)).set! 12 1

def run (off : Nat) : Option (UInt64 × UInt8 × UInt8) := do
  let .ok compiled := compileContractSbpf (prog off) | none
  let (status,bytes,_) ← runCompiledContractV3 compiled heap 512
  return (status,bytes.get! 32,bytes.get! 44)

def rejected : Bool :=
  match compileContractSbpf (prog 19) with
  | .error (.missingPrecond "ext5AddAssign") => true
  | _ => false

theorem overlapping_rejected : rejected = true := by decide +kernel

theorem resumed : run 20 = some (0,7,2) := by decide +kernel

#eval run 20
#eval rejected

end Sinter.Splice.FootprintTest

#print axioms Sinter.Splice.FactCtx.killRange_sound
#print axioms Sinter.Splice.FactCtx.killOverlapping_sound
#print axioms Sinter.Splice.FactCtx.killMutable_sound
#print axioms Sinter.Splice.FactCtx.store_sound
#print axioms Sinter.Splice.FootprintTest.resumed
