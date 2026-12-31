/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Body
import Sinter.Assurance.BodyControl

/-! Static instruction and edge certificates for an arbitrary procedure.
Each point has a live set and a native address. The two successors of a
conditional may have different parallel copies and different live sets. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Assurance.Body
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step X64Stack

variable {ctx : Context} {p : AllocPlan} {fn : SinterFunc} {m : SinterModule}
  {s t : State} {st st' : ExecState} {live : List VReg} {pc q : Addr} {o : Oracle}

theorem Inv.restrict (h : Inv ctx p live st s) {after : List VReg} (sub : after ⊆ live) :
    Inv ctx p after st s :=
  { h with liveRegs := fun v hv => h.liveRegs v (sub hv) }

theorem Inv.control (h : Inv ctx p live st s) (post : StateAt s t q s.cpu.gpr) :
    Inv ctx p live st t := by
  have frame : Frame p.numSpills t := by
    have f := h.frame
    refine ⟨post.tf_false,post.ac_eq.trans f.ac,by rw [post.proc_eq]; exact f.privatePages,
      ?_,?_,by rw [post.gprs_eq]; exact f.bound⟩
    · intro i hi j hj
      simp only [post.gprs_eq,post.proc_eq,post.pkru_eq]
      exact f.read i hi j hj
    · intro i hi j hj
      simp only [post.gprs_eq,post.proc_eq,post.pkru_eq]
      exact f.write i hi j hj
  refine ⟨h.world.next post,frame,?_,h.callers,by rw [post.proc_eq]; exact h.stack,
    by rw [post.gprs_eq]; exact h.table,?_,?_⟩
  · intro v hv
    unfold locValX64
    rw [post.gprs_eq,post.proc_eq]
    exact h.liveRegs v hv
  · rw [post.gprs_eq]; exact h.pin
  · rw [post.gprs_eq]; exact h.area

/-- Equality of the observable parts of the activation between source
boundaries. This relation composes even when an edge emits zero bytes. -/
def Progress (ctx : Context) (o : Oracle) (a b : X.Stream) :=
  Reach o a b ∧ b.1.cpu.gpr.rsp = a.1.cpu.gpr.rsp ∧ b.1.cpu.gpr.rbp = a.1.cpu.gpr.rbp ∧
    ∀ x ∈ ctx.protectedWords, word b.1.proc.mm.mem x = word a.1.proc.mm.mem x

theorem Progress.refl (a : X.Stream) : Progress ctx o a a :=
  ⟨⟨0,rfl⟩,rfl,rfl,fun _ _ => rfl⟩

theorem Progress.trans {a b c : X.Stream} (h : Progress ctx o a b) (k : Progress ctx o b c) :
    Progress ctx o a c :=
  ⟨X.trans h.1 k.1,k.2.1.trans h.2.1,k.2.2.1.trans h.2.2.1,
    fun x hx => (k.2.2.2 _ hx).trans (h.2.2.2 _ hx)⟩

theorem control_progress {k : Nat} {u : X.Stream}
    (run : Reach o (s,k) u) (post : StateAt s u.1 q s.cpu.gpr) :
    Progress ctx o (s,k) u :=
  ⟨run,by rw [post.gprs_eq],by rw [post.gprs_eq],by rw [post.proc_eq]; intros; rfl⟩

inductive Exit (code : ByteArray) (pc : Addr) : Addr → Prop where
  | fall : Exit code pc pc
  | jump (d : Rel) : inText code pc (jmp d) = true →
      (pc.add (jmp d).length + delta d).canonical prof.feat.la57 = true →
      Exit code pc (pc.add (jmp d).length + delta d)

theorem Exit.run (e : Exit ctx.code pc q) (inv : Inv ctx p live st s) (atPC : s.cpu.rip = pc)
    (o : Oracle) (k : Nat) :
    ∃ u, Progress ctx o (s,k) u ∧ u.1.cpu.rip = q ∧ Inv ctx p live st u.1 := by
  cases e with
  | fall => exact ⟨_,Progress.refl _,atPC,inv⟩
  | jump d bytes can =>
    rw [← atPC] at can
    obtain ⟨u,run,post⟩ := one (branch inv.world.tf d (inv.world.fetch atPC bytes) can) o k
    exact ⟨u,control_progress run post,by rw [post.rip_eq,atPC],inv.control post⟩

def branchAddr (pc : Addr) (nz : Bool) (d : Rel) (taken : Bool) :=
  let next := (pc.add 3).add (jcc (ccOf nz) d).length
  if taken = nz then next + delta d else next

theorem test_edge {c : VReg} {r : Reg} {nz : Bool} {d : Rel}
    (inv : Inv ctx p live st s) (atPC : s.cpu.rip = pc) (mem : c ∈ live)
    (loc : place p c = some (.inl r)) (alloc : checkAllocNonAliasing fn p 10 = true)
    (test : inText ctx.code pc (test64rr r r) = true)
    (bytes : inText ctx.code (pc.add 3) (jcc (ccOf nz) d) = true)
    (can : ((pc.add 3).add (jcc (ccOf nz) d).length + delta d).canonical prof.feat.la57 = true)
    (o : Oracle) (k : Nat) :
    ∃ u, Progress ctx o (s,k) u ∧ u.1.cpu.rip = branchAddr pc nz d (rdReg st.regs c != 0) ∧
      Inv ctx p live st u.1 := by
  have val : UInt64.ofBitVec (s.cpu.gpr.get r) = rdReg st.regs c :=
    Option.some.inj ((loc_read alloc s loc).symm.trans (inv.liveRegs c mem))
  have reg : s.cpu.gpr.get r = (rdReg st.regs c).toBitVec := congrArg UInt64.toBitVec val
  have zero : (s.cpu.gpr.get r == 0) = (rdReg st.regs c == 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq,reg]
    exact ⟨fun e => UInt64.eq_of_toBitVec_eq e,fun e => by rw [e]; rfl⟩
  obtain ⟨a,first,post,flag⟩ := one (testReg inv.world.tf r (inv.world.fetch atPC test)) o k
  have mid := inv.control post
  have pos : a.1.cpu.rip = pc.add 3 := by rw [post.rip_eq,atPC]
  rw [← pos] at can
  obtain ⟨u,last,out⟩ := one (conditional mid.world.tf (ccOf nz) d (mid.world.fetch pos bytes) can) o a.2
  refine ⟨u,(control_progress first post).trans (control_progress last out),?_,mid.control out⟩
  rw [out.rip_eq,pos]
  rw [zero] at flag
  cases nz <;> simp [branchAddr,ccOf,X64Cond.code,Rflags.cond,flag]

structure Sites where
  addr : Point → Addr
  live : Point → List VReg

variable {G : Sites} {a dst : Point} {tgt off : UInt16} {cnt : UInt8}

/-- Check the symbolic result of a sequence of edge copies, including
scratch temporaries, reads of spills and an optional spill destination. -/
inductive Arc (ctx : Context) (fn : SinterFunc) (p : AllocPlan) (G : Sites)
    (live : List VReg) (pc : Addr) (tgt off : UInt16) (cnt : UInt8) : Prop where
  | mk {xs ys dst} (u : X.Program) :
      Transfer fn tgt off cnt xs ys dst →
      realizes p live (G.live dst) u (rename .var ys (xs.map Term.var)) = true →
      pins ctx u → u.ok p.numSpills = true → inText ctx.code pc u.bytes = true →
      Exit ctx.code (pc.add u.bytes.length) (G.addr dst) → Arc ctx fn p G live pc tgt off cnt

theorem Arc.run (arc : Arc ctx fn p G live pc tgt off cnt)
    (inv : Inv ctx p live st s) (atPC : s.cpu.rip = pc)
    (alloc : checkAllocNonAliasing fn p 10 = true) (sz : st.regs.size = fn.numRegs.toNat)
    (source : ∀ {xs ys dst}, Transfer fn tgt off cnt xs ys dst → st' = arrive st dst xs ys)
    (o : Oracle) (k : Nat) :
    ∃ u, Progress ctx o (s,k) u ∧ st'.funcId = st.funcId ∧ st'.regs.size = fn.numRegs.toNat ∧
      u.1.cpu.rip = G.addr (point st') ∧ Inv ctx p (G.live (point st')) st' u.1 := by
  cases arc with
  | @mk xs ys dst u edge agree safe ok loaded exit =>
    rw [source edge]
    obtain ⟨len,model⟩ := edge.models sz
    obtain ⟨t,j,run,pos,sp,bp,after,away⟩ := program_inv (st' := arrive st dst xs ys)
      alloc inv rfl model agree safe ok (inv.world.fetch atPC loaded) o k
    rw [atPC] at pos
    obtain ⟨v,last,rip,out⟩ := exit.run after pos o j
    have first : Progress ctx o (s,k) (t,j) := ⟨run,sp,bp,away⟩
    exact ⟨v,first.trans last,rfl,len,rip,out⟩

inductive Site (ctx : Context) (fn : SinterFunc) (p : AllocPlan) (G : Sites)
    (a : Point) : SinterSlot → Prop where
  | data {sl : SinterSlot} {live : List VReg} {offs : Array Nat} {cur : Nat} {bs : List UInt8} :
      scalar sl = true → supports fn p offs cur a sl live = true →
      pins ctx (describe p sl) → bodyView (X64.emitBodySlot? fn p offs) cur sl = some bs →
      inText ctx.code (G.addr a) (bs.map UInt8.toBitVec) = true →
      slotUses fn sl ++ live ⊆ G.live a →
      G.live ⟨a.block,a.pc+1⟩ ⊆ outputs sl live →
      (G.addr a).add bs.length = G.addr ⟨a.block,a.pc+1⟩ → Site ctx fn p G a sl
  | jump {t o n tok} : Arc ctx fn p G (G.live a) (G.addr a) t o n →
      Site ctx fn p G a (.br t o n tok)
  | cond {c tb ta tn fb fa fn' tok r nz d} :
      c ∈ G.live a → place p c = some (.inl r) →
      inText ctx.code (G.addr a) (test64rr r r) = true →
      inText ctx.code ((G.addr a).add 3) (jcc (ccOf nz) d) = true →
      (((G.addr a).add 3).add (jcc (ccOf nz) d).length + delta d).canonical prof.feat.la57 = true →
      Arc ctx fn p G (G.live a) (branchAddr (G.addr a) nz d true) tb ta tn →
      Arc ctx fn p G (G.live a) (branchAddr (G.addr a) nz d false) fb fa fn' →
      Site ctx fn p G a (.brCond c tb ta tn fb fa fn' tok)

def Covered (ctx : Context) (fn : SinterFunc) (p : AllocPlan) (G : Sites) (a : Point) :=
  a.block.toNat < fn.blocks.size ∧ ∃ sl, fn.getSlot? a.pc.toNat = some sl ∧ Site ctx fn p G a sl

structure AtSite (ctx : Context) (fn : SinterFunc) (p : AllocPlan) (G : Sites)
    (fi : UInt16) (st : ExecState) (u : X.Stream) : Prop where
  func : st.funcId = fi
  size : st.regs.size = fn.numRegs.toNat
  rip : u.1.cpu.rip = G.addr (point st)
  inv : Inv ctx p (G.live (point st)) st u.1

variable {fi : UInt16} {u : X.Stream}

theorem site_step (atFn : m.funcs[fi.toNat]? = some fn)
    (alloc : checkAllocNonAliasing fn p 10 = true)
    (cert : Covered ctx fn p G (point st)) (step : stepState m st = some (.next st'))
    (h : AtSite ctx fn p G fi st u) (o : Oracle) :
    ∃ v, Progress ctx o u v ∧ AtSite ctx fn p G fi st' v := by
  obtain ⟨blk,sl,slot,site⟩ := cert
  rw [← h.func] at atFn
  change st.blkId.toNat < fn.blocks.size at blk
  change fn.getSlot? st.pc.toNat = some sl at slot
  cases site with
  | data sc cert safe emit bytes sub out pc =>
    obtain ⟨next,n,t,j,src,func,b,ip,_,_,sz,run,rip,sp,bp,inv,mem⟩ :=
      allocated_slot alloc atFn blk slot h.size sc cert safe emit (h.inv.restrict sub)
        (h.inv.world.fetch h.rip bytes) o u.2
    rw [step] at src
    cases src
    have pos : point st' = ⟨st.blkId,st.pc+1⟩ := by rw [point,b,ip]
    refine ⟨(t,j),⟨⟨n,run⟩,sp,bp,mem⟩,func.trans h.func,sz,?_,?_⟩
    · rw [pos,rip,h.rip]; exact pc
    · rw [pos]; exact inv.restrict out
  | jump arc =>
    obtain ⟨v,run,eq,sz,rip,inv⟩ := arc.run h.inv h.rip alloc h.size
      (fun edge => by have a := edge.jump atFn blk slot; rw [step] at a; exact StepOutcome.next.inj (Option.some.inj a)) o u.2
    exact ⟨v,run,eq.trans h.func,sz,rip,inv⟩
  | @cond c tb ta tn fb fa fn' tok r nz d mem loc test bytes can yes no =>
    obtain ⟨w,first,rip,mid⟩ := test_edge h.inv h.rip mem loc alloc test bytes can o u.2
    cases val : rdReg st.regs c != 0 with
    | true =>
      rw [val] at rip
      obtain ⟨v,last,eq,sz,pos,inv⟩ := yes.run mid rip alloc h.size
        (fun edge => by
          have a := conditional_source atFn blk slot (by rw [val]; rfl) edge
          rw [step] at a; exact StepOutcome.next.inj (Option.some.inj a)) o w.2
      exact ⟨v,first.trans last,eq.trans h.func,sz,pos,inv⟩
    | false =>
      rw [val] at rip
      obtain ⟨v,last,eq,sz,pos,inv⟩ := no.run mid rip alloc h.size
        (fun edge => by
          have a := conditional_source atFn blk slot (by rw [val]; rfl) edge
          rw [step] at a; exact StepOutcome.next.inj (Option.some.inj a)) o w.2
      exact ⟨v,first.trans last,eq.trans h.func,sz,pos,inv⟩

/-- Uniform in the source path length, register contents, stack depth,
oracle and cursor. Only the finite site descriptions depend on code. -/
theorem path_allocated {n : Nat} (atFn : m.funcs[fi.toNat]? = some fn)
    (alloc : checkAllocNonAliasing fn p 10 = true)
    (path : Path m (Covered ctx fn p G) n st st') (h : AtSite ctx fn p G fi st u) (o : Oracle) :
    ∃ v, Progress ctx o u v ∧ AtSite ctx fn p G fi st' v :=
  path.lift Progress.refl Progress.trans (fun cert step inv => site_step atFn alloc cert step inv o) h

theorem path_checked {w : X64.X64ModWitness} {n : Nat}
    (checked : checkNativeModuleX64 m ctx.code w = true)
    (atFn : m.funcs[fi.toNat]? = some fn) (plan : p = w.funcs[fi.toNat]!.alloc)
    (path : Path m (Covered ctx fn p G) n st st') (h : AtSite ctx fn p G fi st u) (o : Oracle) :
    ∃ v, Progress ctx o u v ∧ AtSite ctx fn p G fi st' v := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atFn
  have alloc := (checkNativeModuleX64_sound _ _ _ checked).2.2.1 fi.toNat lt
  rw [getElem!_pos m.funcs fi.toNat lt,eq,← plan] at alloc
  exact path_allocated atFn alloc path h o

theorem path_linearScan {n : Nat} (atFn : m.funcs[fi.toNat]? = some fn)
    (wf : checkFuncWf m.funcs fn = true) (plan : p = linearScanAlloc fn 10 12)
    (path : Path m (Covered ctx fn p G) n st st') (h : AtSite ctx fn p G fi st u) (o : Oracle) :
    ∃ v, Progress ctx o u v ∧ AtSite ctx fn p G fi st' v :=
  path_allocated atFn (by rw [plan]; exact RegAlloc.linearScanAlloc_nonAliasing fn wf _ _ _) path h o

end Sinter.Assurance.Body
