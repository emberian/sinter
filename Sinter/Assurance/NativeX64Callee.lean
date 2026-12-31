/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Scalar

/-! Reuse a checked register graph under a real return address. The stack
contains the saved words of all suspended callers, including the outer
return slot. A normal return consumes exactly its own return address. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Native.RegGraph
open Sinter.Ir Sinter.Cert Sinter.Cert.Cfg Sinter.Cert.Cfg.X ZellicX86 Loader
open Trjitt.Emit.X64Encoder Trjitt.Tactics.ZellicX86Sim

variable {L : Layout} {s : State} {o : Oracle} {entry : Nat} {ra : Addr} {stack : List Addr}

def callee (init : Live L s (arch entry).base s.cpu.gpr (ra::stack))
    (can : ra.canonical profile.feat.la57 = true)
    (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat) :
    Semantics (arch entry) L.code Stream where
  entry args := (supply s args,cursor)
  reach := Native.Path (x86 o) L.vs L.sp
  refl _ := .stop trivial
  trans := Native.Path.trans
  ready p := ReadyAt L (ra::stack) s.cpu.gpr p.1
  file p := Cfg.X.file p.1
  final p x := ReadyAt L stack s.cpu.gpr p.1 ra ∧ p.1.cpu.gpr.rax = x.toBitVec
  start args _ := initialAt (entry := entry) init args
  advance := advanceAt (entry := entry) quiet
  finish := by
    intro p pc h ok
    obtain ⟨t,j,path,post⟩ := Block.ret ok can _ h.live o quiet p.2
    refine ⟨(t,j),path,⟨?_,?_⟩,?_⟩
    · change Live L t ra t.cpu.gpr stack
      rw [post.regs]; exact post
    · intro r hr
      change t.cpu.gpr.get r = _
      rw [post.regs]
      have ne : rsp ≠ r := by
        intro e
        subst r
        exact (by decide : rsp ∉ saved) hr
      exact (gprs_get_set_ne _ ne _).trans (h.keep _ hr)
    · change t.cpu.gpr.rax = (file p.1 0).toBitVec
      rw [post.regs]; rfl

/-- Enter with the actual register arguments, execute all paths of the
certified graph and consume the return word. The trace prefix and high
words come from the caller, not a synthetic source reset. -/
theorem callee_run {m : SinterModule} {graph : Graph Ins} {args : AbiWords} {fuel hi snaps out}
    (init : Live L s (arch entry).base s.cpu.gpr (ra::stack))
    (can : ra.canonical profile.feat.la57 = true)
    (graphOK : supportedCfgFragmentWith 255 (arch entry) L.code graph m = true)
    (bank : Cfg.Holds (fun r => args[r.toNat]?.getD 0) (arch entry).args (file s))
    (ev : invoke fuel m args L.vs hi snaps = some out)
    (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat) :
    ∃ v sn t j, out = .returned v L.vs sn ∧ Native.Path (x86 o) L.vs L.sp (s,cursor) (t,j) ∧
      ReadyAt L stack s.cpu.gpr t ra ∧ t.cpu.gpr.rax = v.toBitVec := by
  obtain ⟨v,sn,⟨t,j⟩,eq,path,ret⟩ := simulate_invoked
    (callee (entry := entry) init can quiet cursor) (limit := 255) (g := graph)
    (entry := ⟨(arch entry).base,(arch entry).args⟩) (initial := (s,cursor)) graphOK
    (fun _ => ⟨⟨init,fun _ _ => rfl⟩,bank⟩) ev
  exact ⟨v,sn,t,j,eq,path,ret⟩

end Sinter.Assurance.Native.RegGraph
