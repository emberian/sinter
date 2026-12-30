/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.HeapProgram
import Sinter.Opt.SsaDce

set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir

/-- Only the closed heap ABI can supply an image here. Runtime pruning can
    change procedure numbers, so check the entire callee at its linked ID. -/
def isRetain (m : SinterModule) (id : UInt16) : Bool :=
  m.funcs[id.toNat]?.any fun f =>
    f.name == Runtime.dupValFunc.name && Opt.Dce.exactFuncEq f Runtime.dupValFunc

theorem isRetain_exact {m : SinterModule} {id : UInt16} (h : isRetain m id = true) :
    m.funcs[id.toNat]? = some Runtime.dupValFunc := by
  unfold isRetain at h
  cases e : m.funcs[id.toNat]? with
  | none => rw [e] at h; contradiction
  | some f =>
    rw [e] at h
    simp only [Option.any, Bool.and_eq_true] at h
    exact congrArg some (Opt.Dce.exactFuncEq_eq h.2)

end Sinter.Backend
