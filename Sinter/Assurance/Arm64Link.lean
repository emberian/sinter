/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Forward
import Sinter.Assurance.ForwardEntry

/-! Interprocedural validation of unary relays in an emitted module.
Walk public entry offsets in the witness, preserving the high register
bank and all observations on the SSA side. Each transfer restores SP
before entering the next procedure, including the final scalar graph. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Sinter.Assurance.Native.ArmLoader
open Sinter.Ir Sinter.Backend Sinter.Cert

def offset (w : Arm64.Arm64ModWitness) (i : UInt16) := w.funcs[i.toNat]!.entryOff

namespace Relay

/-- A static traversal of at most one relay per function. Cyclic tails
without a reached leaf do not qualify. Loop counts in that leaf are
unrestricted. -/
def chain (code : ByteArray) (w : Arm64.Arm64ModWitness) : Nat → SinterModule → Bool
  | 0, _ => false
  | n+1, m =>
    match m.funcs[m.entryFunc.toNat]? with
    | none => false
    | some fn =>
      match Cfg.relayTarget fn with
      | none => validate m code w
      | some target =>
        let child := {m with entryFunc := target}
        target.toNat < m.funcs.size && m.entryFunc.toNat < w.funcs.size &&
          target.toNat < w.funcs.size && Cfg.arity child == 1 &&
          validates code (offset w m.entryFunc) (offset w target) &&
          chain code w n child

theorem chain_sound {L : Layout} {w : Arm64.Arm64ModWitness} {depth : Nat} {m : SinterModule}
    {fuel hi snaps out s}
    (ok : chain L.code w depth m = true)
    (p : L.Placed) (iso : LogicalRelation.Isolated L.vs) (room : 64 ≤ L.reserve)
    (entry : Arrival L (offset w m.entryFunc) s)
    (ev : Cfg.invoke fuel m L.args L.vs hi snaps = some out) :
    ∃ t, Path arm L.vs (arm.sp L.state) s t ∧ AExit L.state t out := by
  induction depth generalizing m s fuel hi snaps with
  | zero => contradiction
  | succ n ih =>
    rw [chain] at ok
    split at ok <;> try contradiction
    rename_i fn row
    split at ok
    · obtain ⟨_,check⟩ := validate_graph ok
      exact invoke_leaf check p entry ev
    · rename_i target step
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨_,arity⟩,bytes⟩,tail⟩ := ok
      obtain ⟨one,k,bank,history,call⟩ := Cfg.invoke_relay row step arity ev
      obtain ⟨t,path,arrive⟩ := transfer p iso room one entry bytes
      obtain ⟨u,rest,exit⟩ := ih tail arrive call
      exact ⟨u,path.trans rest,exit⟩

end Relay

def validateLink (m : SinterModule) (code : ByteArray) (w : Arm64.Arm64ModWitness) :=
  m.entryFunc.toNat < w.funcs.size && offset w m.entryFunc < code.size &&
    Relay.chain code w (m.funcs.size+1) m

theorem validateLink_sound {m code w origin img args vs reserve k o}
    (_em : Arm64.emitModuleArm64 m = some (code,w))
    (ok : validateLink m code w = true)
    (_map : AMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code args vs reserve table sp)
    (room : 64 ≤ reserve)
    (ev : evalModule k m args vs = some o) :
    ∃ s : ArmState,
      Placement.arm64 origin img code args vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o s := by
  simp only [validateLink,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨_,inside⟩,checked⟩ := ok
  obtain ⟨table,sp,p⟩ := place
  let L : Layout := ⟨origin,img,code,offset w m.entryFunc,args,vs,reserve,table,sp⟩
  have bound : aBase + code.size ≤ 2^64 := p.2.2.code.1
  obtain ⟨placed,entry⟩ := L.loaded p iso (by change aBase + offset w m.entryFunc < 2^64; omega)
  have initial := Arrival.initial (L := L) p entry
  rw [← Cfg.invoke_entry] at ev
  obtain ⟨t,path,exit⟩ := Relay.chain_sound (L := L) checked p iso room initial ev
  exact ⟨L.state,placed,AExecutionFrom.of_path entry path exit⟩

end Sinter.Assurance.Native.ArmLoader
