/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.CrcCode
import Sinter.Cert.CfgX86

/-! A finite, input-independent simulation certificate for the entire
loop, from ABI entry through RET. Zero-length arcs include ObservePt
and the loop parameter renaming. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Sinter.Foundry
open Ir Cert Cert.Cfg Cert.Cfg.X ZellicX86

/-- Compose a guest layout with an input-independent certificate for
any machine implementing the scalar CFG interface. -/
theorem LayoutProof.refines {f : SinterFunc} {sem : Input → Core.Result}
    (layout : LayoutProof f sem) {I S : Type} {arch : ISA I} {code : ByteArray}
    (M : Semantics arch code S) {g : Graph I}
    (cert : supportedCfgFragment arch code g (single f) = true)
    {args : List UInt64} {fuel : Nat} {v : UInt64} {ar : Array ArenaView} {sn : List ObserveSnap}
    (ev : invoke f sem fuel args #[] = some (.returned v ar sn)) :
    ∃ t, M.reach (M.entry args) t ∧ M.final t v :=
  simulate M cert ((layout.sound fuel args #[]).trans ev)

namespace Crc

private def node (blk : UInt16) (pc : UInt32) (off : Nat) (live : List (Reg × VReg))
    (ins : List Ins) : Node Ins :=
  { pos := ⟨blk,pc⟩, addr := isa.base.add off, live, no := ins }

def graph : Graph Ins :=
  let header : List (Reg × VReg) := [(6,4),(2,5),(8,3)]
  let body := fun (v : VReg) => (1,v)::header
  { prologue := []
    nodes := [
      node 0 0 0 [(6,0),(2,1)] [.set 8 (.li polynomial)],
      node 0 1 10 [(6,0),(2,1),(8,3)] [],
      node 1 2 10 header [],
      { node 1 3 10 header [.branchZero 6 false true (.inl 27)] with
          yes := [.branchZero 6 false false (.inl 27)] },
      node 2 4 15 header [.set 1 (.mov 2),.set 1 (.si true 63 63)],
      node 2 5 22 (body 8) [.set 1 (.sari 63 63)],
      node 2 6 26 (body 9) [.set 1 (.rr .and 8)],
      node 2 7 29 (body 10) [.set 2 (.si false 1 1)],
      node 2 8 33 [(1,10),(6,4),(2,11),(8,3)] [.set 2 (.rr .xor 1)],
      node 2 9 36 [(6,4),(2,12),(8,3)] [.set 6 (.ri .sub 1)],
      node 2 10 40 [(6,13),(2,12),(8,3)] [.go (.inl (-32))],
      node 3 11 42 [(2,5)] [.set 0 (.mov 2)]] }

theorem certified : supportedCfgFragment isa text graph (single fn) = true := by
  decide +kernel

/-- Every terminating interpreter invocation, with no assumption on
the word arguments or execution oracle, reaches the same ABI result. -/
theorem native_refines (o : Oracle) (args : List UInt64) (fuel : Nat) (v : UInt64)
    (ar : Array ArenaView) (sn : List ObserveSnap)
    (ev : invoke fn (evalVm program) fuel args #[] = some (.returned v ar sn)) :
    ∃ n s t, runX64Steps Scalar.baseProfile o n (Compositional.x64CallEntry text args) 0 =
      some (s,t) ∧ s.cpu.gpr.rax = v.toBitVec ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  obtain ⟨⟨s,t⟩,⟨n,step⟩,pc,sp,value⟩ := layout.refines (machine text o) certified ev
  exact ⟨n,s,t,step,value,pc,sp⟩

end Crc
end Sinter.Foundry
