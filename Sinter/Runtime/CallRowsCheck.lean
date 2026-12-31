/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Deriving.ToExpr
import Sinter.Runtime.RuntimeWf

/-! Materialize a large procedure once for closed dispatcher tests. The
quoted data is a candidate. Kernel conversion checks the complete function,
including the encoded slabs, before checking liveness and dominance. -/
set_option autoImplicit false
namespace Sinter.Runtime.CallRows
open Sinter.Ir

deriving instance Lean.ToExpr for ValTy
deriving instance Lean.ToExpr for AluOp
deriving instance Lean.ToExpr for WideOp
deriving instance Lean.ToExpr for CmpCond
deriving instance Lean.ToExpr for MemWidth
deriving instance Lean.ToExpr for MemOrder
deriving instance Lean.ToExpr for AtomicRmwOp
deriving instance Lean.ToExpr for SinterSlot
deriving instance Lean.ToExpr for SinterBlock

structure Snapshot where
  name : String
  arity : UInt8
  ret : ValTy
  types : Array ValTy
  blocks : Array SinterBlock
  slots : Array SinterSlot
  args : Array VReg
  deriving Lean.ToExpr

def snapshot (fn : SinterFunc) : Snapshot :=
  let args := (List.range (fn.argsSlab.size / 2)).map fun i =>
    fn.argsSlab[2*i]!.toUInt16 ||| (fn.argsSlab[2*i+1]!.toUInt16 <<< 8)
  ⟨fn.name,fn.arity,fn.retTy,fn.regTypes,fn.blocks,(fn.decodeAllSlots.getD []).toArray,args.toArray⟩

def restore (s : Snapshot) :=
  SinterFunc.ofSlots s.name s.arity s.ret s.types s.blocks s.slots s.args

theorem replaceHead (fs mods : List SinterFunc) (data : Snapshot)
    (same : fs.headD default = restore data)
    (ok : (restore data :: fs.tail).all (WfFast.check mods) = true) :
    fs.all (WfFast.check mods) = true := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    change f = _ at same
    cases same
    exact ok

-- Concrete dispatchers have long ordered dominance chains. Normalize
-- the proved list projection separately from liveness, avoiding a cache
-- of every delayed row of every packed iteration in the kernel.
macro "check_dispatch_proc_using " live:term : tactic =>
  `(tactic| (
    refine Sinter.Runtime.checkNext _ _ (by as_aux_lemma => decide +kernel) ?_ ?_
    · simp only [WfFast.checkSlices,Bool.and_eq_true]
      refine ⟨?_,⟨⟨?_,?_⟩,?_⟩⟩
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · exact $live
      · simp only [computeDomDefsFromSlices,domFixLoop_eq]
        as_aux_lemma => decide +kernel))

macro "check_dispatch_proc" : tactic =>
  `(tactic| check_dispatch_proc_using (by as_aux_lemma => decide +kernel))

/-- Computing the data-flow solution can retain the register allocator's
entire call analysis. Check that table independently, then use it when
comparing the two live sets. -/
def calls (f : SinterFunc) :=
  let ss := (WfFast.slices f f.decodeAllSlots).getD #[]
  (Sinter.Backend.TreeScan.points f (Sinter.Backend.TreeScan.analyzeWithSlices f ss)).calls

macro "check_proc_rows " data:term " using " live:term : tactic =>
  `(tactic| (
    refine Sinter.Runtime.CallRows.replaceHead _ _ $data (by as_aux_lemma => witness_refl) ?_
    check_dispatch_proc_using $live))

end Sinter.Runtime.CallRows
