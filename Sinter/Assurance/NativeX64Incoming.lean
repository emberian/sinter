/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Scalar

/-! Replay the SysV input transfers before entering the body graph.
Stack addresses are relative to the incoming RSP, with the first eight
bytes occupied by the return address. Every load is checked against the
actual file-backed instruction bytes and the caller's argument slots. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 700000
namespace Sinter.Assurance.Native.Incoming
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Cfg Sinter.Cert.Cfg.X ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Loader RegGraph

private theorem readStack {s : State}
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false) (d : Reg) (k : Int32)
    (perm : X.Accessible s (s.cpu.gpr.rsp + k.toBitVec.signExtend 64) .read)
    (h : BytesAt profile.feat s s.cpu.rip (mov64rm d rsp k)) :
    UpdateAt profile s (mov64rm d rsp k) d
      (word s.proc.mm.mem (s.cpu.gpr.rsp + k.toBitVec.signExtend 64)) := by
  refine decodeStep tf h (fun f => decode_mov64rm _ f d rsp k) ?_
  dsimp only [exec,Sem.mov,readOp,memRef,effOffset,Prog.read]
  trjitt_x86_req
  have ea : s.cpu.gpr.get rsp + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 k.toUInt32.toNat) =
      s.cpu.gpr.rsp + k.toBitVec.signExtend 64 := by
    simp [decode_sext32_64_toNat]
    rfl
  rw [ea,show (64 / 8 : Nat) = 8 from rfl]
  rw [show ((some rsp.val == some 4 || some rsp.val == some 5) && !false && !false) = true from rfl,
    X.access_ok _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [word]

inductive Source where
  | copy (r : Reg)
  | stack (i : VReg)

structure Transfer where
  dst : Reg
  src : Source

def offset (i : VReg) := 8 * (i.toNat - 4)
def disp (i : VReg) := Int32.ofInt (offset i)
def address (sp : Addr) (i : VReg) := sp + BitVec.ofNat 64 (offset i)

/-- Even the largest virtual register index fits a positive disp32. -/
theorem disp_eq (i : VReg) :
    (disp i).toBitVec.signExtend 64 = BitVec.ofNat 64 (offset i) := by
  have hi : offset i < 2^31 := by
    have bound := i.toNat_lt
    unfold offset
    omega
  have value : (disp i).toBitVec.toNat = offset i := by
    rw [disp,Int32.toBitVec_ofInt,BitVec.toNat_ofInt]
    omega
  have sign : (disp i).toBitVec.msb = false := by
    rw [BitVec.msb_eq_decide,value,decide_eq_false_iff_not]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false sign,BitVec.toNat_setWidth,value,BitVec.toNat_ofNat]

def Transfer.readable (sp : Addr) (t : Transfer) : Prop :=
  match t.src with
  | .copy _ => True
  | .stack i => ∀ j < 8, ((address sp i).add j).canonical profile.feat.la57 = true

def Transfer.encoding (t : Transfer) :=
  match t.src with
  | .copy r => mov64rr t.dst r
  | .stack i => mov64rm t.dst rsp (disp i)

def Transfer.valid (n : Nat) (t : Transfer) : Prop :=
  t.dst ≠ rsp ∧ t.dst ∉ saved ∧
  match t.src with
  | .copy _ => True
  | .stack i => 5 ≤ i.toNat ∧ i.toNat < n

instance (n : Nat) (t : Transfer) : Decidable (t.valid n) := by
  unfold Transfer.valid
  cases t.src <;> infer_instance

def Transfer.value (b : Bank) (t : Transfer) :=
  match t.src with
  | .copy r => b r
  | .stack i => some (Term.var i)

def Transfer.step (t : Transfer) (u : Cursor) : Cursor :=
  ⟨u.addr.add t.encoding.length,writes u.bank t.dst (t.value u.bank)⟩

def walk (code : ByteArray) (n : Nat) : Cursor → List Transfer → Option Cursor
  | u, [] => some u
  | u, t::ts => if t.valid n ∧ bytes code u.addr t.encoding = true then
      walk code n (t.step u) ts else none

def Inputs (sp : Addr) (ts : List Transfer) := ∀ t ∈ ts, t.readable sp

variable {L : Layout} {s : State} {pc : Addr} {o : Oracle}

private theorem argument {i : VReg}
    (entry : XEntry L.origin L.img L.code L.entry L.args L.vs L.state)
    (lo : 5 ≤ i.toNat) (hi : i.toNat < L.args.length) :
    word L.memory (address L.sp i) = (L.args[i.toNat]?.getD 0).toBitVec := by
  have h := entry.2.2.2.2.2.2 i.toNat L.args[i.toNat] (List.getElem?_eq_getElem hi)
  rw [List.getElem?_eq_none (by simp; omega),Option.getD_none] at h
  rw [List.getElem?_eq_getElem hi]
  exact h

private theorem action {u : Cursor} {t : Transfer}
    (entry : XEntry L.origin L.img L.code L.entry L.args L.vs L.state)
    (ready : RegGraph.Ready L s u.addr) (mem : s.proc.mm.mem = L.memory)
    (holds : Cfg.Holds (fun r => L.args[r.toNat]?.getD 0) u.bank (file s))
    (valid : t.valid L.args.length) (can : t.readable L.sp)
    (bs : bytes L.code u.addr t.encoding = true) :
    ∃ v, UpdateAt profile s t.encoding t.dst v ∧
      ∀ e, t.value u.bank = some e → UInt64.ofBitVec v = e.val (fun r => L.args[r.toNat]?.getD 0) := by
  obtain ⟨d,src⟩ := t
  have h := ready.live
  cases src with
  | copy r =>
    exact ⟨_,move (p := profile) h.world.tf d r (h.world.fetch h.rip bs),holds r⟩
  | stack i =>
    obtain ⟨lo,hi⟩ := valid.2.2
    have sp : s.cpu.gpr.rsp = L.sp := h.sp.trans (top_one L)
    have addr : s.cpu.gpr.rsp + (disp i).toBitVec.signExtend 64 = address L.sp i := by
      rw [sp,disp_eq]; rfl
    refine ⟨_,readStack h.world.tf h.world.ac d (disp i) ?_ (h.world.fetch h.rip bs),?_⟩
    · intro j hj
      rw [addr,mem,h.world.pk]
      exact ⟨can j hj,L.readable _⟩
    intro e eq
    change some (Term.var i) = some e at eq
    cases eq
    rw [addr,mem,argument entry lo hi]
    rfl

private theorem walk_sound {ts : List Transfer} {u v : Cursor}
    (ok : walk L.code L.args.length u ts = some v)
    (entry : XEntry L.origin L.img L.code L.entry L.args L.vs L.state)
    (ready : RegGraph.Ready L s u.addr) (mem : s.proc.mm.mem = L.memory)
    (holds : Cfg.Holds (fun r => L.args[r.toNat]?.getD 0) u.bank (file s))
    (can : Inputs L.sp ts)
    (quiet : IsaSimulation.X86.Quiet profile o) (k : Nat) :
    ∃ t j, Native.Path (x86 o) L.vs L.sp (s,k) (t,j) ∧
      RegGraph.Ready L t v.addr ∧
      Cfg.Holds (fun r => L.args[r.toNat]?.getD 0) v.bank (file t) := by
  induction ts generalizing u s k with
  | nil =>
    cases ok
    exact ⟨s,k,.stop trivial,ready,holds⟩
  | cons tr ts ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    rename_i guard
    obtain ⟨valid,bs⟩ := guard
    obtain ⟨x,one,result⟩ := action entry ready mem holds valid (can tr (.head _)) bs
    obtain ⟨mid,j,path,post⟩ := onePath (L := L) (k := k) quiet one
    rw [ready.live.rip] at post
    have next : RegGraph.Ready L mid (tr.step u).addr :=
      ready.next post (gprs_get_set_ne _ valid.1 _) (fun r hr =>
        gprs_get_set_ne _ (show tr.dst ≠ r from fun eq => valid.2.1 (eq.symm ▸ hr)) _)
    have new : Cfg.Holds (fun r => L.args[r.toNat]?.getD 0) (tr.step u).bank (file mid) := by
      refine holds.write ?_ ?_
      · intro e he
        unfold file
        rw [post.gprs_eq,gprs_get_set_self]
        exact result e he
      · intro r ne
        unfold file
        rw [post.gprs_eq,gprs_get_set_ne _ ne.symm]
    obtain ⟨t,l,tail,done,h⟩ := ih ok next (by rw [post.proc_eq]; exact mem) new
      (fun a ha => can a (.tail _ ha)) j
    exact ⟨t,l,path.trans tail,done,h⟩

def check (m : SinterModule) (code : ByteArray) (entry : Nat)
    (ts : List Transfer) (graph : Graph Ins) :=
  let a := arch entry
  decide (entry < code.size) &&
    (walk code (arity m) ⟨a.base,a.args⟩ ts).any (supportedCfgFragmentAt 255 a code graph m)

theorem execution {m : SinterModule} {graph : Graph Ins} {ts : List Transfer} {fuel out}
    (ok : check m L.code L.entry ts graph = true)
    (placed : L.Placed) (mapped : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (can : Canonical L) (reads : Inputs L.sp ts)
    (ev : evalModule fuel m L.args L.vs = some out) :
    XExecutionFrom L.origin L.img L.code L.entry L.args L.vs out L.state := by
  obtain ⟨lt,ok⟩ := Bool.and_eq_true_iff.mp ok
  have off : L.entry < L.code.size := of_decide_eq_true lt
  have bound : xBase + L.code.size ≤ 2^64 := (L.separated placed).code.1
  have entry := (L.loaded placed mapped iso (by omega)).2
  rw [arity_eq ev] at ok
  cases h : walk L.code L.args.length ⟨(arch L.entry).base,(arch L.entry).args⟩ ts with
  | none => rw [h] at ok; contradiction
  | some v =>
    rw [h] at ok
    apply XExecutionFrom.of_path entry
    intro oracle quiet cursor
    obtain ⟨ready,holds⟩ := initial_state placed mapped iso can
    obtain ⟨t,j,path,next,vals⟩ := walk_sound h entry ready rfl holds reads quiet cursor
    obtain ⟨x,sn,u,rfl,tail,exit⟩ := simulate_at (RegGraph.machine L placed mapped iso can quiet cursor)
      (limit := 255) (g := graph) (entry := v) (initial := (t,j)) ok (fun _ => ⟨next,vals⟩) ev
    exact ⟨u,path.trans tail,exit sn⟩

end Sinter.Assurance.Native.Incoming
