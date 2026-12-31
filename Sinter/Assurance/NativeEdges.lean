/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeFrame
import Sinter.Assurance.Arm64Run
import Sinter.Assurance.X64StackStep

/-! Instruction edges for the monitored path relation. No graph or
    stack-budget premises are needed in an individual instruction proof. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Sinter.Assurance.Native
open Sinter.Backend Sinter.Cert Sinter.Cert.Compositional

variable {vs : Arenas} {top : Address}

namespace A
variable {s t : ArmState}

theorem unchanged (eq : t.mem = s.mem) : Footprint arm vs top s t := by
  apply Footprint.pure
  funext a
  change t.mem.read_bytes 1 a = s.mem.read_bytes 1 a
  rw [eq]

/-- The bound is on the entire accessed range, also for an unaligned
    spill. It rules out a wrap through address zero. -/
theorem store {addr : Address} {n : Nat} {val : BitVec (n*8)}
    (mem : t.mem = s.mem.write_bytes n addr val)
    (lo : arm.sp s ≤ addr) (hi : addr.toNat + n ≤ top.toNat) :
    Footprint arm vs top s t := by
  intro a diff
  right
  have bound := top.isLt
  have byte := a.isLt
  by_cases far : addr.toNat + n ≤ a.toNat ∨ a.toNat + 1 ≤ addr.toNat
  · apply False.elim
    apply diff
    change s.mem.read_bytes 1 a = t.mem.read_bytes 1 a
    rw [mem,mem_read_write_disjoint _ n 1 _ _ _ (by omega) (by decide) (by omega) (by omega) far]
  · simp only [BitVec.le_def,BitVec.lt_def] at lo ⊢
    exact ⟨.inl (by omega),by omega⟩

theorem save {m pc} (atPC : At m pc s) (reg : UInt8) (off : Nat)
    (lt : reg.toNat < 31) (div : off % 8 = 0) (small : off / 8 < 4096)
    (al : CheckSPAlignment s) (fits : (G s 31).toNat + off + 8 ≤ top.toNat)
    (word : WordAt m pc (Arm64.encStr64UOff reg 31 off)) :
    Path arm vs top s (stepi s) ∧ At m (pc+4) (stepi s) ∧
    (stepi s).mem = s.mem.write_bytes 8 (G s 31 + BitVec.ofNat 64 off)
      (G s (BitVec.ofNat 5 reg.toNat)) ∧ ∀ j, G (stepi s) j = G s j := by
  obtain ⟨out,mem,regs⟩ := atPC.save reg off lt div small al word
  have lim := top.isLt
  have addr : (G s 31 + BitVec.ofNat 64 off).toNat = (G s 31).toNat + off := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨.one atPC.ok rfl (store mem ?_ ?_) out.ok,out,mem,regs⟩
  · change G s 31 ≤ _
    rw [BitVec.le_def,addr]; omega
  · rw [addr]; exact fits

/-- BL records pc+4. B leaves the original link intact. -/
theorem transfer {pc dest : Nat} (link : Bool) (ok : read_err s = .None)
    (pos : read_pc s = BitVec.ofNat 64 pc)
    (word : fetch_inst (BitVec.ofNat 64 pc) s =
      some (if link then Arm64.encBl ((dest : Int)-pc) else Arm64.encB ((dest : Int)-pc)).toBitVec)
    (align : pc % 4 = dest % 4) (lo : pc ≤ dest + 134217728) (hi : dest < pc + 134217728) :
    Path arm vs top s (stepi s) ∧ read_pc (stepi s) = BitVec.ofNat 64 dest ∧
    G (stepi s) 30 = (if link then BitVec.ofNat 64 (pc+4) else G s 30) ∧
    G (stepi s) 31 = G s 31 := by
  have step := Control.transfer s link pc dest ok pos word align lo hi
  have mem : (stepi s).mem = s.mem := by
    rw [step]; cases link <;> simp [state_simp_rules,minimal_theory]
  refine ⟨.one ok rfl (unchanged mem) ?_,?_,?_,?_⟩
  all_goals
    unfold read_err at ok
    rw [step]
    cases link <;> simp [arm,G,state_simp_rules,minimal_theory,ok]

theorem ret {pc : Nat} (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (word : fetch_inst (BitVec.ofNat 64 pc) s = some Arm64.encRet.toBitVec) :
    Path arm vs top s (stepi s) ∧ read_pc (stepi s) = G s 30 ∧
    ∀ reg, G (stepi s) reg = G s reg := by
  obtain ⟨out,pc',_,mem,regs⟩ := step_arm_ret s pc ok pos word
  exact ⟨.one ok rfl (unchanged mem) out,pc',regs⟩

end A

namespace X
open ZellicX86 Sinter.Cert.Cfg.X Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
variable {s t : State} {o : Oracle} {k j : Nat}

/-- Any private-page byte store, including a return-address push. -/
theorem store {addr : Addr} {bs : List Byte} {p : Profile}
    (priv : Private s.proc.mm.mem) (mem : t.proc.mm.mem = writeBytes s.proc.mm.mem addr bs)
    (lo : s.cpu.gpr.rsp ≤ addr ∨ t.cpu.gpr.rsp ≤ addr)
    (hi : addr.toNat + bs.length ≤ top.toNat) :
    Footprint (x86 o p) vs top (s,k) (t,j) := by
  intro a diff
  right
  by_cases inside : ∃ i, i < bs.length ∧ a = addr.add i
  · obtain ⟨i,lt,rfl⟩ := inside
    have lim := top.isLt
    have eq : (addr.add i).toNat = addr.toNat + i := by
      rw [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    change (s.cpu.gpr.rsp ≤ _ ∨ t.cpu.gpr.rsp ≤ _) ∧ _
    simp only [BitVec.le_def,BitVec.lt_def] at lo ⊢
    omega
  · apply False.elim
    apply diff
    change s.proc.mm.mem.readByte a = t.proc.mm.mem.readByte a
    rw [mem,untouched priv _ _ _ (fun i hi e => inside ⟨i,hi,e⟩)]

theorem pushed {pc v : Addr} {p : Profile}
    (priv : Private s.proc.mm.mem) (push : X64Stack.Pushed s t pc v)
    (room : 8 ≤ s.cpu.gpr.rsp.toNat) (below : s.cpu.gpr.rsp ≤ top) :
    Footprint (x86 o p) vs top (s,k) (t,j) := by
  refine store priv push.mem (.inr ?_) ?_
  · rw [push.regs]
    exact BitVec.le_refl _
  · simp only [ZellicX86.toBytesLE,List.length_map,List.length_range]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact room)]
    rw [BitVec.le_def] at below
    change s.cpu.gpr.rsp.toNat - 8 + 8 ≤ _
    omega

/-- Decode in the public execution profile, including the between-step
    request and the cursor consumed by the instruction itself. -/
private theorem process {P : State → Prop} {i : Decode.Inst} {bs : List Byte}
    (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (tf : s.cpu.rflags.tf = false) (bytes : BytesAt profile.feat s s.cpu.rip bs)
    (dec : ∀ fetch, FetchMatches fetch bs → Decode.decode profile.feat fetch = .ok i)
    (effect : ReqAll (fun r => ∃ u, r = .ok .next u ∧ P u)
      ((exec profile i).run profile.feat profile.linux.splitLock
        (s.modCpu fun c => { c with rip := c.rip.add i.len, rflags := { c.rflags with rf := false } }))) :
    ∃ t j, (x86 o).step (s,cursor) (t,j) ∧ P t := by
  have all : ReqAll (fun r => ∃ u, r = .running u none ∧ P u) (instruction profile s) := by
    unfold instruction
    simp only [tf,Bool.false_eq_true,↓reduceIte,dec _ bytes.toFetchMatches]
    change ReqAll _ (Req.bind _ _)
    apply effect.bind
    rintro _ ⟨u,rfl,hu⟩
    exact .pure ⟨u,rfl,hu⟩
  obtain ⟨u,hu,h⟩ := all.runStream o (cursor+1)
  refine ⟨u,((instruction profile s).runStream o (cursor+1)).2,?_,h⟩
  change (step profile s).runStream o cursor = _
  rw [IsaSimulation.X86.quiet_step quiet]
  exact Prod.ext hu rfl

def Accessible (s : State) (ea : Addr) (acc : Access) :=
  ∀ i, i < 8 → (ea.add i).canonical profile.feat.la57 = true ∧
    s.proc.mm.mem.check profile.feat s.cpu.pkru acc (ea.add i) = none

private theorem access_ok (s : State) (ea : Addr) (acc : Access)
    (ac : s.cpu.rflags.ac = false) (perm : Accessible s ea acc) :
    checkAccess profile.feat s ⟨ea,true⟩ acc 8 = Pure.pure none := by
  have checked (addrs : List Addr)
      (valid : ∀ a ∈ addrs, a.canonical profile.feat.la57 = true ∧
        s.proc.mm.mem.check profile.feat s.cpu.pkru acc a = none) :
      addrs.any (fun a => !a.canonical profile.feat.la57) = false ∧
      faultingPages profile.feat s.cpu.pkru s.proc.mm.mem acc addrs = [] := by
    induction addrs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a l ih =>
      obtain ⟨can,allowed⟩ := valid a (by simp)
      obtain ⟨all,faults⟩ := ih fun b hb => valid b (List.mem_cons_of_mem _ hb)
      simp [faultingPages,allowed,can,all,faults]
  obtain ⟨can,safe⟩ := checked (byteAddrs ea 8) (by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact perm i (List.mem_range.mp hi))
  simp [checkAccess,checkBytes,ac,can,safe]

theorem move (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (d r : Reg) (tf : s.cpu.rflags.tf = false)
    (bs : BytesAt profile.feat s s.cpu.rip (mov64rr d r)) :
    ∃ t j, Path (x86 o) vs top (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add (mov64rr d r).length) (s.cpu.gpr.set d (s.cpu.gpr.get r)) := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add (mov64rr d r).length) (s.cpu.gpr.set d (s.cpu.gpr.get r)) by
    obtain ⟨t,j,next,post⟩ := h
    have eq : XRead t = XRead s := by unfold XRead; rw [post.proc_eq]
    exact ⟨t,j,.one trivial next (.pure eq) trivial,post⟩
  refine process quiet cursor tf bs (fun f => decode_mov64rr _ f d r) ?_
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp

theorem call (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (d : Int32) (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (sh : s.thread.shstk = none) (priv : Private s.proc.mm.mem)
    (room : 8 ≤ s.cpu.gpr.rsp.toNat) (below : s.cpu.gpr.rsp ≤ top)
    (perm : Accessible s (s.cpu.gpr.rsp - 8) .write)
    (can : (s.cpu.rip.add 5 + delta (.inr d)).canonical profile.feat.la57 = true)
    (bs : BytesAt profile.feat s s.cpu.rip (callRel32 d)) :
    ∃ t j, Path (x86 o) vs top (s,cursor) (t,j) ∧
      X64Stack.Pushed s t (s.cpu.rip.add 5 + delta (.inr d)) (s.cpu.rip.add 5) := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      X64Stack.Pushed s t (s.cpu.rip.add 5 + delta (.inr d)) (s.cpu.rip.add 5) by
    obtain ⟨t,j,next,post⟩ := h
    exact ⟨t,j,.one trivial next (pushed priv post room below) trivial,post⟩
  refine process quiet cursor tf bs (fun f => decode_callRel32 _ f d) ?_
  have eq : BitVec.ofNat 64 (Decode.sext 32 64 d.toUInt32.toNat) = delta (.inr d) :=
    decode_sext32_64_toNat d.toUInt32
  dsimp only [exec,Sem.call,Prog.readThread,ZellicX86.push64,Prog.write]
  trjitt_x86_req
  simp only [sh,↓reduceIte]
  trjitt_x86_req
  simp only [eq,can]
  trjitt_x86_req
  rw [show (64 / 8 : Nat) = 8 from rfl,access_ok _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  exact ⟨_,rfl,by rw [eq],rfl,tf,ac,rfl,rfl,rfl⟩

theorem ret (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false) (sh : s.thread.shstk = none)
    (perm : Accessible s s.cpu.gpr.rsp .read)
    (can : Addr.canonical profile.feat.la57 (word s.proc.mm.mem s.cpu.gpr.rsp) = true)
    (bs : BytesAt profile.feat s s.cpu.rip Trjitt.Emit.X64Encoder.ret) :
    ∃ t j, Path (x86 o) vs top (s,cursor) (t,j) ∧
      StateAt s t (word s.proc.mm.mem s.cpu.gpr.rsp) (s.cpu.gpr.set rsp (s.cpu.gpr.rsp+8)) := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      StateAt s t (word s.proc.mm.mem s.cpu.gpr.rsp) (s.cpu.gpr.set rsp (s.cpu.gpr.rsp+8)) by
    obtain ⟨t,j,next,post⟩ := h
    have eq : XRead t = XRead s := by unfold XRead; rw [post.proc_eq]
    exact ⟨t,j,.one trivial next (.pure eq) trivial,post⟩
  refine process quiet cursor tf bs (fun f => decode_ret _ f) ?_
  dsimp only [exec,Sem.ret,Prog.readThread,ZellicX86.pop64,Prog.read]
  trjitt_x86_req
  simp only [sh,↓reduceIte]
  trjitt_x86_req
  rw [show (64 / 8 : Nat) = 8 from rfl,access_ok _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  change Addr.canonical profile.feat.la57 (ofBytesLE 64 (readBytes s.proc.mm.mem
    (s.cpu.gpr.get 4) 8)) = true at can
  simp only [can]
  trjitt_x86_req
  exact ⟨_,rfl,rfl,rfl,rfl,tf,rfl,rfl,rfl,rfl⟩

theorem tail (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat) (d : Int32)
    (tf : s.cpu.rflags.tf = false)
    (can : (s.cpu.rip.add 5 + delta (.inr d)).canonical profile.feat.la57 = true)
    (bs : BytesAt profile.feat s s.cpu.rip (jmpRel32 d)) :
    ∃ t j, Path (x86 o) vs top (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add 5 + delta (.inr d)) s.cpu.gpr := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add 5 + delta (.inr d)) s.cpu.gpr by
    obtain ⟨t,j,next,post⟩ := h
    have eq : XRead t = XRead s := by unfold XRead; rw [post.proc_eq]
    exact ⟨t,j,.one trivial next (.pure eq) trivial,post⟩
  refine process quiet cursor tf bs (fun f => decode_jmpRel32 _ f d) ?_
  have eq : BitVec.ofNat 64 (Decode.sext 32 64 d.toUInt32.toNat) = delta (.inr d) :=
    decode_sext32_64_toNat d.toUInt32
  trjitt_x86_req
  simp only [eq,can,↓reduceIte]
  trjitt_x86_req
  exact ⟨_,rfl,rfl,rfl,by rw [eq],tf,rfl,rfl,rfl,rfl⟩

end X
end Sinter.Assurance.Native
