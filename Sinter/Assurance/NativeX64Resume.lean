/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64LinkCall
import Sinter.Assurance.ReturnEntry

/-! Non-tail calls consume the signed displacement, push the actual
continuation, return through the callee's RET and restore the caller. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace Sinter.Assurance.Native.LinkCall
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Cfg Sinter.Cert.Cfg.X ZellicX86
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Loader RegGraph

private def resume (entry : Nat) := (afterSave (pc entry)).add 5

def direct (code : ByteArray) (entry target : Nat) : Bool :=
  let d := (CodeBuf.readU32LE code (entry+9)).toInt32
  let q := resume entry
  decide (entry < code.size) && decide (target < code.size) && save code (pc entry) &&
    bytes code (afterSave (pc entry)) (callRel32 d) && (q + delta (.inr d)) == pc target &&
    (pc target).canonical profile.feat.la57 && q.canonical profile.feat.la57 &&
    bytes code q (mov64rr rsi rax) && bytes code (q.add 3) (mov64rr rax rsi) &&
    bytes code ((q.add 3).add 3) (Trjitt.Emit.X64Encoder.pop64 r15) &&
    bytes code (((q.add 3).add 3).add 2) Trjitt.Emit.X64Encoder.ret

variable {L : Layout} {target : Nat}

private def calling (g : Gprs) := (savedRegs g).set rsp ((savedRegs g).rsp-8)

private theorem enter (ok : direct L.code L.entry target = true) (g : Gprs)
    (iso : LogicalRelation.Isolated L.vs) (room : 16 ≤ L.reserve) :
    Block L (pc L.entry) g [0x100] (pc target) (calling g) [resume L.entry,g.r15,0x100] := by
  simp only [direct,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pre,call⟩,addr⟩,can⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  have a := save_ok (L := L) g pre.2 iso (by omega)
  rw [← addr] at can ⊢
  exact a.trans (Block.call _ iso (by simp) room call can)

private theorem continueAt {s : State} {x : UInt64} (ok : direct L.code L.entry target = true)
    (post : ReadyAt L [L.state.cpu.gpr.r15,0x100] (calling L.state.cpu.gpr) s (resume L.entry))
    (value : s.cpu.gpr.rax = x.toBitVec) (sn : List ObserveSnap) :
    Finish L (resume L.entry) s.cpu.gpr [L.state.cpu.gpr.r15,0x100] (.returned x L.vs sn) := by
  simp only [direct,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩ := ok
  have p := Block.mov (L := L) (g := s.cpu.gpr) (xs := [L.state.cpu.gpr.r15,0x100])
    (pc := resume L.entry) rsi rax (by decide) a
  have t := (p.trans (Block.mov rax rsi (by decide) b)).trans (Block.pop r15 (by decide) c)
  apply (t.trans (Block.ret d (by decide))).finish
  apply Finish.returned
  exact ⟨value,post.keep rbx (by decide),post.keep rbp (by decide),post.keep r12 (by decide),
    post.keep r13 (by decide),post.keep r14 (by decide),rfl⟩

theorem execute_direct {m : SinterModule} {graph : Graph Ins} {fuel hi snaps out}
    (ok : direct L.code L.entry target = true)
    (body : supportedCfgFragmentWith 255 (arch target) L.code graph m = true)
    (placed : L.Placed) (mapped : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (space : 16 ≤ L.reserve)
    (can : Canonical L) (ev : invoke fuel m L.args L.vs hi snaps = some out) :
    XExecutionFrom L.origin L.img L.code L.entry L.args L.vs out L.state := by
  have fields := ok
  simp only [direct,Bool.and_eq_true,decide_eq_true_eq] at fields
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lt,_⟩,_⟩,_⟩,_⟩,_⟩,retOK⟩,_⟩,_⟩,_⟩,_⟩ := fields
  have bound : xBase + L.code.size ≤ 2^64 := (L.separated placed).code.1
  apply XExecutionFrom.of_path (L.loaded placed mapped iso (by omega)).2
  intro o quiet cursor
  obtain ⟨ready,args⟩ := initial_state placed mapped iso can
  obtain ⟨s,j,pre,live⟩ := enter ok _ iso space _ ready.live o quiet cursor
  have args' : Cfg.Holds (fun r => L.args[r.toNat]?.getD 0) (arch target).args (file s) := by
    intro r e h
    have result := args r e h
    unfold file
    rw [live.regs]
    obtain ⟨x,hx,_⟩ := Option.map_eq_some_iff.mp h
    have mem := lookup_mem hx
    change (r,x) ∈ ([(6,0),(2,1),(1,2),(8,3),(9,4)] : List (Reg × VReg)) at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;> exact result
  have start : Live L s (arch target).base s.cpu.gpr [resume L.entry,L.state.cpu.gpr.r15,0x100] := by
    rw [live.regs]; exact live
  obtain ⟨v,sn,t,k,rfl,path,post,value⟩ :=
    callee_run (entry := target) start retOK body args' ev quiet j
  rw [live.regs] at post
  obtain ⟨last,stop,exit⟩ := continueAt ok post value sn _ post.live o quiet k
  exact ⟨last,(pre.trans path).trans stop,exit⟩

/-- Compose an arbitrary scalar callee with the ordinary forwarding
wrapper. No machine state or return-address premise comes from the user.
Only the two touched stack words and the caller's return slot need
canonical addresses. -/
theorem resume_sound {m : SinterModule} {graph : Graph Ins}
    {entry code origin img args vs reserve table sp fuel hi snaps out}
    (ok : direct code entry target = true)
    (body : supportedCfgFragmentWith 255 (arch target) code graph m = true)
    (mapped : XMapping code entry origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code args vs reserve table sp)
    (space : 16 ≤ reserve)
    (can : ∀ a : Addr, sp.toNat - 16 ≤ a.toNat → a.toNat < sp.toNat + 8 →
      a.canonical profile.feat.la57 = true)
    (ev : invoke fuel m args vs hi snaps = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code entry args vs out s := by
  let L : Layout := ⟨origin,img,code,entry,args,vs,16,table,sp⟩
  exact ⟨L.state,placed,execute_direct (L := L) ok body (placed.shrink space)
    mapped iso (Nat.le_refl _) can ev⟩

def validateDirect (m : SinterModule) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  match m.funcs[m.entryFunc.toNat]? with
  | none => false
  | some fn =>
    match directTarget fn with
    | none => false
    | some dest =>
      let target := {m with entryFunc := dest}
      dest.toNat < m.funcs.size && m.entryFunc.toNat < w.funcs.size &&
        dest.toNat < w.funcs.size && arity target == 1 &&
        direct code w.funcs[m.entryFunc.toNat]!.entryOff w.funcs[dest.toNat]!.entryOff &&
        RegGraph.validate target code w

theorem validateDirect_sound {m code w origin img args vs k out reserve table sp}
    (ok : validateDirect m code w = true)
    (mapped : XMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code args vs reserve table sp)
    (space : 16 ≤ reserve)
    (can : ∀ a : Addr, sp.toNat - 16 ≤ a.toNat → a.toNat < sp.toNat + 8 →
      a.canonical profile.feat.la57 = true)
    (ev : evalModule k m args vs = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs out s := by
  unfold validateDirect at ok
  split at ok <;> try contradiction
  rename_i fn row
  split at ok <;> try contradiction
  rename_i dest jump
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨_,arityTarget⟩,wrapper⟩,body⟩ := ok
  rw [← invoke_entry] at ev
  cases k with
  | zero => rw [invoke_zero] at ev; contradiction
  | succ fuel =>
    obtain ⟨hi,run⟩ := invoke_direct row jump arityTarget ev
    unfold RegGraph.validate at body
    cases hg : inferGraph {m with entryFunc := dest} w with
    | none => rw [hg] at body; contradiction
    | some g =>
      rw [hg] at body
      exact resume_sound (graph := g) wrapper (Bool.and_eq_true_iff.mp body).2 mapped
        iso placed space can run

end Sinter.Assurance.Native.LinkCall
