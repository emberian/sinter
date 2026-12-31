/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Callee
import Sinter.Assurance.NativeX64Infer
import Sinter.Assurance.ForwardEntry

/-! Direct cross-procedure transfers in the final relocated image.
Replay the complete wrapper and check the signed displacement against
the resolved entry, independently of the order of the two procedures. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Sinter.Assurance.Native.LinkCall
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Cfg Sinter.Cert.Cfg.X ZellicX86
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Loader RegGraph

def pc (entry : Nat) : Addr := BitVec.ofNat 64 (xBase + entry)

private def save (code : ByteArray) (p : Addr) : Bool :=
  bytes code p (Trjitt.Emit.X64Encoder.push64 r15) &&
  bytes code (p.add 2) (mov64rr r15 rdi) &&
  bytes code ((p.add 2).add 3) (mov64rr rdi r15)

private def afterSave (p : Addr) := ((p.add 2).add 3).add 3

def tail (code : ByteArray) (entry target : Nat) : Bool :=
  let p := pc entry
  let jump := (afterSave p).add 2
  let d := (CodeBuf.readU32LE code (entry+11)).toInt32
  decide (entry < code.size) && decide (target < code.size) && save code p &&
    bytes code (afterSave p) (Trjitt.Emit.X64Encoder.pop64 r15) &&
    bytes code jump (jmpRel32 d) && (jump.add 5 + delta (.inr d)) == pc target &&
    (pc target).canonical profile.feat.la57

variable {L : Layout} {target : Nat}

private def savedRegs (g : Gprs) :=
  let g := g.set rsp (g.rsp - 8)
  let g := g.set r15 (g.get rdi)
  g.set rdi (g.get r15)

private theorem save_ok {p : Addr} (g : Gprs)
    (ok : save L.code p = true) (iso : LogicalRelation.Isolated L.vs)
    (room : 8 ≤ L.reserve) :
    Block L p g [0x100] (afterSave p) (savedRegs g) [g.r15,0x100] := by
  simp only [save,Bool.and_eq_true] at ok
  obtain ⟨⟨a,b⟩,c⟩ := ok
  have x := Block.save (L := L) (pc := p) (g := g) (xs := [0x100]) r15 iso
    (by decide) room a
  exact (x.trans (Block.mov r15 rdi (by decide) b)).trans (Block.mov rdi r15 (by decide) c)

private theorem tail_ok (g : Gprs) (ok : tail L.code L.entry target = true)
    (iso : LogicalRelation.Isolated L.vs) (room : 8 ≤ L.reserve) :
    Block L (pc L.entry) g [0x100] (pc target) g [0x100] := by
  simp only [tail,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,saveOK⟩,pop⟩,jmp⟩,addr⟩,can⟩ := ok
  have pre := (save_ok (L := L) g saveOK iso room).trans (Block.pop r15 (by decide) pop)
  rw [← addr] at can ⊢
  have result := pre.trans (Block.tail _ jmp can)
  have back : ((savedRegs g).set rsp ((savedRegs g).rsp+8)).set r15 g.r15 = g := by
    change {g with rsp := g.rsp - 8 + 8} = g
    rw [BitVec.sub_add_cancel]
  rw [back] at result
  exact result

theorem canonical_push {sp : Addr} (align : sp.toNat % 16 = 8)
    (can : sp.canonical profile.feat.la57 = true)
    (a : Addr) (lo : sp.toNat - 8 ≤ a.toNat) (hi : a.toNat < sp.toNat + 8) :
    a.canonical profile.feat.la57 = true := by
  have eq : a >>> 47 = sp >>> 47 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  change ((a >>> 47 == 0) || (a >>> 47 == BitVec.ofNat 64 (2^17-1))) = true
  rw [eq]
  exact can

theorem execute_tail {m : SinterModule} {graph : Graph Ins} {fuel hi snaps out}
    (ok : tail L.code L.entry target = true)
    (body : supportedCfgFragmentWith 255 (arch target) L.code graph m = true)
    (placed : L.Placed) (mapped : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (space : 8 ≤ L.reserve)
    (can : Canonical L) (ev : invoke fuel m L.args L.vs hi snaps = some out) :
    XExecutionFrom L.origin L.img L.code L.entry L.args L.vs out L.state := by
  have lt : L.entry < L.code.size := by
    simp only [tail,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1.1.1.1
  have bound : xBase + L.code.size ≤ 2^64 := (L.separated placed).code.1
  apply XExecutionFrom.of_path (L.loaded placed mapped iso (by omega)).2
  intro o quiet cursor
  obtain ⟨ready,args⟩ := initial_state placed mapped iso can
  obtain ⟨s,j,pre,live⟩ := tail_ok _ ok iso space _ ready.live o quiet cursor
  have args' : Cfg.Holds (fun r => L.args[r.toNat]?.getD 0) (arch target).args (file s) := by
    unfold file
    rw [live.regs]
    exact args
  have start : Live L s (arch target).base s.cpu.gpr [0x100] := by
    rw [live.regs]; exact live
  obtain ⟨v,sn,t,k,rfl,path,post,value⟩ :=
    callee_run (entry := target) start (by decide) body args' ev quiet j
  have keep (r : Reg) (h : r ∈ saved) := (post.keep r h).trans
    (congrArg (fun g : Gprs => g.get r) live.regs)
  obtain ⟨last,stop,exit⟩ := Finish.returned (L := L) (g := t.cpu.gpr) (x := v)
    ⟨value,keep rbx (by decide),keep rbp (by decide),keep r12 (by decide),
      keep r13 (by decide),keep r14 (by decide),keep r15 (by decide)⟩ sn _ post.live o quiet k
  exact ⟨last,(pre.trans path).trans stop,exit⟩

private def relay (fn : SinterFunc) : Option UInt16 :=
  forward fn <|> observedForward fn

private theorem relay_source {m : SinterModule} {args vs fuel fn dest out}
    (row : m.funcs[m.entryFunc.toNat]? = some fn)
    (ok : relay fn = some dest) (arityTarget : arity {m with entryFunc := dest} = 1)
    (ev : evalModule fuel m args vs = some out) :
    ∃ k hi snaps, invoke k {m with entryFunc := dest} args vs hi snaps = some out := by
  rw [← invoke_entry] at ev
  cases fuel with
  | zero => rw [invoke_zero] at ev; contradiction
  | succ fuel =>
    cases h : forward fn with
    | some j =>
      have e : j = dest := Option.some.inj (by simpa [relay,h] using ok)
      subst j
      obtain ⟨_,hi,run⟩ := invoke_forward row h arityTarget ev
      exact ⟨fuel,hi,[],run⟩
    | none =>
      have e : observedForward fn = some dest := by simpa [relay,h] using ok
      cases fuel with
      | zero => rw [invoke_observedForward_one row e] at ev; contradiction
      | succ fuel =>
        obtain ⟨_,hi,sn,run⟩ := invoke_observedForward row e arityTarget ev
        exact ⟨fuel,hi,sn,run⟩

/-- The selected caller forwards a single argument through a resolved
near jump. The callee may implement any checked scalar control graph. -/
def validate (m : SinterModule) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  match m.funcs[m.entryFunc.toNat]? with
  | none => false
  | some fn =>
    match relay fn with
    | none => false
    | some dest =>
      let target := {m with entryFunc := dest}
      dest.toNat < m.funcs.size && m.entryFunc.toNat < w.funcs.size &&
        dest.toNat < w.funcs.size && arity target == 1 &&
        tail code w.funcs[m.entryFunc.toNat]!.entryOff w.funcs[dest.toNat]!.entryOff &&
        RegGraph.validate target code w

theorem validate_sound {m code w origin img args vs k out reserve table sp}
    (ok : validate m code w = true)
    (mapped : XMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code args vs reserve table sp)
    (space : 8 ≤ reserve)
    (can : Addr.canonical profile.feat.la57 sp = true)
    (ev : evalModule k m args vs = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs out s := by
  unfold validate at ok
  split at ok <;> try contradiction
  rename_i fn row
  split at ok <;> try contradiction
  rename_i dest jump
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨_,arityTarget⟩,wrapper⟩,body⟩ := ok
  obtain ⟨fuel,hi,sn,run⟩ := relay_source row jump arityTarget ev
  unfold RegGraph.validate at body
  cases hg : inferGraph {m with entryFunc := dest} w with
  | none => rw [hg] at body; contradiction
  | some g =>
    rw [hg] at body
    let L : Layout := ⟨origin,img,code,w.funcs[m.entryFunc.toNat]!.entryOff,args,vs,8,table,sp⟩
    exact ⟨L.state,placed,execute_tail (L := L) (graph := g) wrapper
      (Bool.and_eq_true_iff.mp body).2 (placed.shrink space) mapped iso (Nat.le_refl _)
      (canonical_push placed.1 can) run⟩

end Sinter.Assurance.Native.LinkCall
