/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.X64
import Sinter.Backend.Arm64

/-! Process-local templates, keyed by the original runtime ordinal, target
and ABI. No code, plan or validation result comes from the disk catalog. -/
set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir Sinter.Runtime

private structure Variants (W : Type) where
  ordinary : Thunk (Option (RuntimeTemplate W))
  direct : Thunk (Option (RuntimeTemplate W))

private def variants {W} (emit : Bool → Option (RuntimeTemplate W)) : Variants W :=
  ⟨Thunk.mk fun _ => emit false, Thunk.mk fun _ => emit true⟩

private structure RuntimeRow where
  decoded : DecodedFunc
  x64 : Variants X64.X64FuncWitness
  arm : Variants Arm64.Arm64FuncWitness

private def prepareRow (fn : SinterFunc) : Option RuntimeRow := do
  let data := replayData fn
  guard (checkFuncSlices runtimeFuncs fn data.slices)
  let d ← data.native
  return ⟨d, variants (X64.runtimeTemplate · fn d), variants (Arm64.runtimeTemplate · fn d)⟩

structure RuntimeCompiledCache where
  private rows : Array (Thunk (Option RuntimeRow))

/-- Only demanded rows are forced. Each thunk is shared across all jobs. -/
def runtimeCache : RuntimeCompiledCache :=
  ⟨runtimeFuncs.map fun fn => Thunk.mk fun _ => prepareRow fn⟩

private def runtimeSites := runtimeFuncs.map fun f => Thunk.mk fun _ => Opt.RuntimeSlice.callSites f

def linkFastRuntime (roots : List Nat) (src : SinterModule) :=
  Opt.RuntimeSlice.linkFast runtimeFuncs runtimeSites roots src

namespace RuntimeCompiledCache

private def fetch {W} (c : RuntimeCompiledCache) (pick : RuntimeRow → Variants W)
    (heap : Bool) (i : Nat) : Option (RuntimeTemplate W) := do
  let row ← (← c.rows[i]?).get
  let pair := pick row
  if heap then pair.direct.get else pair.ordinary.get

def x64 (c : RuntimeCompiledCache) (p : Opt.RuntimeSlice) (heap : Bool) :=
  spliceRuntime p (c.fetch RuntimeRow.x64 heap) fun w entryOff blkOffs =>
    { w with entryOff, blkOffs }

def arm (c : RuntimeCompiledCache) (p : Opt.RuntimeSlice) (heap : Bool) :=
  spliceRuntime p (c.fetch RuntimeRow.arm heap) fun w entryOff blkOffs =>
    { w with entryOff, blkOffs }

end RuntimeCompiledCache

/-- Only the checked linker can supply the CLI's slice. It checks the
    inverse renaming of every retained slot. Verify that the middle end
    preserved that prefix. The original runtime was checked against itself
    and each fixup must map back inside the retained prefix. -/
def prepareSuffix (m : SinterModule) (p : Opt.RuntimeSlice) : Option (Array DecodedFunc) := do
  guard (m.entryFunc.toNat < m.funcs.size && p.rtCount ≤ m.funcs.size)
  for i in [:p.rtCount] do
    guard (Opt.Dce.exactFuncEq (← m.funcs[i]?) (← p.ir.funcs[i]?))
  let mut ds := #[]
  for i in [p.rtCount:m.funcs.size] do
    let f ← m.funcs[i]?
    let data := replayData f
    guard (checkFuncSlices m.funcs f data.slices)
    ds := ds.push (← data.native)
  return ds

end Sinter.Backend
