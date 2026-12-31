/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Blocks

/-! Interpret a symbolic CFG certificate at the actual executable address.
Register-only arcs preserve the six callee-saved registers, stack, image,
and all arena bytes. The return reads the caller's word through the MMU. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 750000

namespace Sinter.Assurance.Native.RegGraph
open Sinter.Ir Sinter.Cert Sinter.Cert.Cfg Sinter.Cert.Cfg.X ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Loader

def saved : List Reg := [rbx,rbp,r12,r13,r14,r15]

def allowed : Ins → Bool
  | .set d _ => decide (d ∉ saved)
  | _ => true

def arch (entry : Nat) : ISA Ins where
  base := BitVec.ofNat 64 (xBase + entry)
  args := isa.args
  step code c u i := if allowed i then stepAt bytes code c u i else none
  ret code pc := bytes code pc Trjitt.Emit.X64Encoder.ret

/-- The same graph can run at the public entry or inside a call.
The stack and saved bank are those of this activation. -/
structure ReadyAt (L : Layout) (stack : List Addr) (bank : Gprs) (s : State) (pc : Addr) : Prop where
  live : Live L s pc s.cpu.gpr stack
  keep : ∀ r ∈ saved, s.cpu.gpr.get r = bank.get r

abbrev Ready (L : Layout) := ReadyAt L [0x100] L.state.cpu.gpr

variable {L : Layout} {s t : State} {o : Oracle} {k : Nat} {pc q : Addr} {f : Gprs}

theorem onePath (quiet : IsaSimulation.X86.Quiet profile o)
    (one : OneAt profile s (fun t => StateAt s t q f)) :
    ∃ t j, Native.Path (x86 o) L.vs L.sp (s,k) (t,j) ∧ StateAt s t q f := by
  obtain ⟨t,j,next,post⟩ := IsaSimulation.X86.process_step one quiet k
  have eq : XRead t = XRead s := by unfold XRead; rw [post.proc_eq]
  exact ⟨t,j,.one trivial next (.pure eq) trivial,post⟩

variable {stack : List Addr} {bank : Gprs}

theorem ReadyAt.next (h : ReadyAt L stack bank s pc) (post : StateAt s t q f)
    (sp : f.rsp = s.cpu.gpr.rsp) (same : ∀ r ∈ saved, f.get r = s.cpu.gpr.get r) :
    ReadyAt L stack bank t q := by
  refine ⟨?_,fun r hr => ?_⟩
  · rw [post.gprs_eq]
    exact h.live.next post sp
  rw [post.gprs_eq,same r hr,h.keep r hr]

theorem advanceAt {entry : Nat} {p : Stream} {u v : Cursor} {c : Guard} {i : Ins} {ρ : Values}
    (quiet : IsaSimulation.X86.Quiet profile o) (h : ReadyAt L stack bank p.1 u.addr)
    (hc : Enabled ρ c) (hg : Cfg.Holds ρ u.bank (file p.1))
    (ok : (arch entry).step L.code c u i = some v) :
    ∃ t : Stream, Native.Path (x86 o) L.vs L.sp p t ∧
      ReadyAt L stack bank t.1 v.addr ∧ Cfg.Holds ρ v.bank (file t.1) := by
  change (if allowed i then stepAt bytes L.code c u i else none) = some v at ok
  split at ok <;> try contradiction
  rename_i valid
  cases i with
  | set d i =>
    dsimp only [stepAt] at ok
    obtain ⟨⟨hs,_,op,bs⟩,rfl⟩ := checked ok
    have free : d ∉ saved := of_decide_eq_true valid
    obtain ⟨t,j,path,post⟩ := onePath (L := L) (k := p.2) quiet
      (i.run (p := profile) d h.live.world.tf op (h.live.world.fetch h.live.rip bs))
    rw [h.live.rip] at post
    refine ⟨(t,j),path,h.next post (gprs_get_set_ne _ hs _)
      (fun r hr => gprs_get_set_ne _ (show d ≠ r from fun eq => free (eq.symm ▸ hr)) _),hg.write ?_ ?_⟩
    · intro e he
      change UInt64.ofBitVec (t.cpu.gpr.get d) = _
      rw [post.gprs_eq,gprs_get_set_self]
      exact Data.sound hg op he
    · intro r ne
      change UInt64.ofBitVec (t.cpu.gpr.get r) = _
      rw [post.gprs_eq,gprs_get_set_ne _ ne.symm]
      rfl
  | go off =>
    dsimp only [stepAt] at ok
    obtain ⟨cond,rfl⟩ := checked ok
    obtain ⟨bs,can⟩ := Bool.and_eq_true_iff.mp cond
    rw [← h.live.rip] at can
    obtain ⟨t,j,path,post⟩ := onePath (L := L) (k := p.2) quiet
      (branch (p := profile) h.live.world.tf off (h.live.world.fetch h.live.rip bs) can)
    rw [h.live.rip] at post
    refine ⟨(t,j),path,h.next post rfl (fun _ _ => rfl),?_⟩
    change Cfg.Holds ρ u.bank (file t)
    unfold file; rw [post.gprs_eq]; exact hg
  | branchZero r nz taken off =>
    dsimp only [stepAt] at ok
    obtain ⟨cond,rfl⟩ := checked ok
    simp only [Bool.and_eq_true] at cond
    obtain ⟨⟨⟨test,bs⟩,jb⟩,can⟩ := cond
    obtain ⟨t,j,path,post⟩ := Block.testBranch r nz off bs jb can _ h.live o quiet p.2
    have v : (p.1.cpu.gpr.get r != 0) = if taken then nz else !nz := hg.test hc test
    have same := post.regs
    unfold Block.branch at post
    rw [v] at post
    have choose : ((if taken then nz else !nz) = nz) = (taken = true) := by
      cases taken <;> cases nz <;> decide
    simp only [choose] at post
    refine ⟨(t,j),path,⟨?_,?_⟩,?_⟩
    · rw [same]; exact post
    · intro a ha
      change t.cpu.gpr.get a = _
      rw [same,h.keep a ha]
    · change Cfg.Holds ρ u.bank (file t)
      unfold file; rw [same]; exact hg

def supply (s : State) (args : List UInt64) : State :=
  let arg := fun i : Nat => (args[i]?.getD 0).toBitVec
  {s with cpu := {s.cpu with gpr := {s.cpu.gpr with
    rsi := arg 0, rdx := arg 1, rcx := arg 2, r8 := arg 3, r9 := arg 4}}}

/-- The input bank tracks the register arguments. A stack argument
can be omitted only when no checked expression depends on its value. -/
theorem initialAt {entry : Nat} (init : Live L s (arch entry).base s.cpu.gpr stack)
    (args : List UInt64) :
    ReadyAt L stack s.cpu.gpr (supply s args) (arch entry).base ∧
    Cfg.Holds (fun r => args[r.toNat]?.getD 0) (arch entry).args (file (supply s args)) := by
  refine ⟨⟨⟨?_,init.rip,rfl,init.sp,init.bound,init.stack⟩,?_⟩,?_⟩
  · exact ⟨init.world.placed,init.world.canonical,init.world.tf,init.world.ac,init.world.sh,
      init.world.pk,init.world.pages,init.world.text,init.world.data⟩
  · intro r hr
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl
  intro r e he
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
  have mem := lookup_mem hx
  change (r,x) ∈ ([(6,0),(2,1),(1,2),(8,3),(9,4)] : List (Reg × VReg)) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl

theorem initial_state (placed : L.Placed) (mapped : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (can : Canonical L) :
    Ready L L.state (arch L.entry).base ∧
    Cfg.Holds (fun r => L.args[r.toNat]?.getD 0) (arch L.entry).args (file L.state) :=
  initialAt (entry := L.entry) (Live.start placed mapped iso can) L.args

def machine (L : Layout) (placed : L.Placed) (mapped : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (can : Canonical L)
    (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat) :
    Semantics (arch L.entry) L.code Stream where
  entry args := (supply L.state args,cursor)
  reach := Native.Path (x86 o) L.vs L.sp
  refl _ := .stop trivial
  trans := Native.Path.trans
  ready p := Ready L p.1
  file p := Cfg.X.file p.1
  final p x := ∀ sn, XExit L.state p.1 (.returned x L.vs sn)
  start args _ := initialAt (entry := L.entry) (Live.start placed mapped iso can) args
  advance := advanceAt (entry := L.entry) quiet
  finish := by
    intro p pc h ok
    obtain ⟨t,j,path,post⟩ := Block.ret ok (by decide) _ h.live o quiet p.2
    refine ⟨(t,j),path,?_⟩
    intro sn
    change XExit L.state t (.returned (file p.1 0) L.vs sn)
    simp only [XExit,post.regs]
    refine ⟨rfl,post.rip.trans (L.returnWord placed).symm,?_,h.keep rbx (by decide),
      h.keep rbp (by decide),h.keep r12 (by decide),h.keep r13 (by decide),h.keep r14 (by decide),
      h.keep r15 (by decide),post.world.data⟩
    change p.1.cpu.gpr.rsp+8 = L.sp+8
    rw [h.live.sp,show [(0x100 : Addr)].length = 1 from rfl,top_one]

theorem execution {m : SinterModule} {graph : Graph Ins} {limit fuel out}
    (ok : supportedCfgFragmentWith limit (arch L.entry) L.code graph m = true)
    (placed : L.Placed) (mapped : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (can : Canonical L) (fit : xBase + L.entry < 2^64)
    (ev : evalModule fuel m L.args L.vs = some out) :
    XExecutionFrom L.origin L.img L.code L.entry L.args L.vs out L.state := by
  apply XExecutionFrom.of_path (L.loaded placed mapped iso fit).2
  intro oracle quiet cursor
  obtain ⟨v,sn,t,rfl,path,exit⟩ := simulate_from_with
    (machine L placed mapped iso can quiet cursor)
    (fun args _ => initialAt (entry := L.entry) (Live.start placed mapped iso can) args) ok ev
  exact ⟨t,path,exit sn⟩

end Sinter.Assurance.Native.RegGraph
