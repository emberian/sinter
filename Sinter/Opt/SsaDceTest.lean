/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.Wasm
import Sinter.Backend.RegAlloc

namespace Sinter.Opt.Dce
open Sinter.Ir Sinter.Backend Sinter.Frontend.Wasm AeGraph

/- (module (func (result i64) i64.const 7 i64.const 5 i64.add)) -/
def foldedWasm : ByteArray := ByteArray.mk #[
  0,97,115,109,1,0,0,0, 1,5,1,96,0,1,126, 3,2,1,0,
  10,9,1,7,0,66,7,66,5,124,11]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem wasm_reclaims_feeders :
    (match compileWasmBinary foldedWasm, compileWasmBinaryTier2 foldedWasm with
    | some before, some (after,tr) =>
      let f := after.funcs[0]!
      let plan := linearScanAlloc f 10
      before.funcs[0]!.numOps == f.numOps + 1 &&
      tr.funcs[0]!.steps.size == before.funcs[0]!.numOps.toNat &&
      ((List.range f.numRegs.toNat).filter fun i =>
        f.regTypes[i]! == .i64 && plan.locOf i.toUInt16 == .erased).length >= 2 &&
      match evalModule 16 after [] #[] with
      | some (.returned 12 _ []) => true
      | _ => false
    | _, _ => false) = true := by decide +kernel

/-- The continuation PC changes on both sides of the call. The sole
    use of r2 is in the argument slab. Both observations are retained. -/
def caller : SinterModule :=
  let f := SinterFunc.ofSlots "caller" 1 .i64 #[.i64,.tok,.i64,.i64,.i64,.tok,.i64]
    #[{startOp := 0, endOp := 6, paramsOff := 0, paramsCnt := 1, tokParam := 1}]
    #[.observePt 10 1, .aluImm .add64 2 0 1, .const64 .i64 3 44,
      .call .i64 4 5 1 1 1 1, .aluImm .mul64 6 4 4, .ret .i64 4 5] #[0,2]
  let g := SinterFunc.ofSlots "callee" 1 .i64 #[.i64,.tok,.i64,.i64]
    #[{startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1}]
    #[.observePt 11 1, .const64 .i64 2 77, .aluImm .add64 3 0 2, .ret .i64 3 1] #[0]
  {entryFunc := 0, funcs := #[f,g]}

set_option maxRecDepth 65536 in
theorem across_call :
    (let m := eliminateDeadPureSlots caller
     checkDceSound caller m && m.funcs[0]!.numOps == 4 && m.funcs[1]!.numOps == 3 &&
       match evalModule 7 m [39] #[] with
       | some (.returned 42 _ [a,b]) => a.obsId == 10 && b.obsId == 11
       | _ => false) = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem tooth_sibling :
    let dom := computeDomInfo diamond.funcs[0]!
    dom.dominates 0 3 = true ∧ dom.dominates 1 3 = false ∧ dom.dominates 2 3 = false ∧
      dom.dominates 1 2 = false := by decide +kernel

#trjitt_verify_axioms wasm_reclaims_feeders
#trjitt_verify_axioms across_call
#trjitt_verify_axioms tooth_sibling
/-- At any accepted pair of instruction positions, a protected slot
    must be present verbatim at the compacted PC. The read check also
    covers arguments held outside the instruction slab. -/
theorem protected_at_pc {f g : SinterFunc} {l : Live} {k : Nat} {fresh : Bool}
    {p q : UInt32} {s : SinterSlot}
    (ok : cursor f g l k fresh p q = true) (src : f.getSlot? p.toNat = some s)
    (protect : ∀ d, removable s = some d → l.has d = true) :
    g.getSlot? q.toNat = some s ∧ ∀ r ∈ inputs f s, l.has r = true := by
  cases k with
  | zero => rw [cursor_zero] at ok; contradiction
  | succ k =>
    rcases cursorStep ok with ⟨hn,_⟩|⟨v,hv,move⟩
    · rw [src] at hn; contradiction
    rw [src] at hv
    cases hv
    rcases move with ⟨dead,_⟩|⟨dst,reads,_⟩
    · rw [tooth_live_or_effect_refused l _ protect] at dead; contradiction
    · exact ⟨dst,reads⟩

#trjitt_verify_axioms protected_at_pc

end Sinter.Opt.Dce
