/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86Memory
import Sinter.Cert.CfgX86Cmp
import Sinter.Cert.CfgX86Select

/-!
# Universal execution of checked x86 body slots

The description of a slot contains only operands, spill numbers and SSA
names. Check its encodings against the exact bytes of the backend. Interpret
its operands symbolically and require the live outputs to agree with the SSA
step. A store, when present, is the final instruction in the scalar template.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Sinter.Cert.Cfg.X
open Sinter.Ir Sinter.Backend Compositional ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

structure Frame (n : UInt16) (s : State) : Prop where
  tf : s.cpu.rflags.tf = false
  ac : s.cpu.rflags.ac = false
  privatePages : Private s.proc.mm.mem
  read : ∀ i, i < n → Access8 s (address s.cpu.gpr.rbp i) .read
  write : ∀ i, i < n → Access8 s (address s.cpu.gpr.rbp i) .write
  bound : ∀ i, i < n → (address s.cpu.gpr.rbp i).toNat + 8 ≤ 2^64

abbrev Cells := UInt16 → Option Term

def Tracks (ρ : Values) (z : Cells) (s : State) :=
  ∀ i e, z i = some e → UInt64.ofBitVec (word s.proc.mm.mem (address s.cpu.gpr.rbp i)) = e.val ρ

structure PureStep (s t : State) (len : Nat) : Prop where
  post : StateAt s t (s.cpu.rip.add len) t.cpu.gpr
  sp : t.cpu.gpr.rsp = s.cpu.gpr.rsp
  bp : t.cpu.gpr.rbp = s.cpu.gpr.rbp

variable {s t : State} {n : UInt16} {len : Nat} {ρ : Values} {x : Bank} {z : Cells}

theorem Frame.next (f : Frame n s) (q : PureStep s t len) : Frame n t := by
  refine ⟨q.post.tf_false,q.post.ac_eq.trans f.ac,by rw [q.post.proc_eq]; exact f.privatePages,
    ?_,?_,by rw [q.bp]; exact f.bound⟩
  · intro i hi j hj
    rw [q.bp]
    simp only [q.post.proc_eq,q.post.pkru_eq]
    exact f.read i hi j hj
  · intro i hi j hj
    rw [q.bp]
    simp only [q.post.proc_eq,q.post.pkru_eq]
    exact f.write i hi j hj

theorem Tracks.next (h : Tracks ρ z s) (q : PureStep s t len) : Tracks ρ z t := by
  unfold Tracks
  rw [q.post.proc_eq,q.bp]
  exact h

theorem pureOf {g : Gprs} {d : Reg} {v : BitVec 64}
    (hs : d ≠ rsp) (hb : d ≠ rbp)
    (q : StateAt s t (s.cpu.rip.add len) (g.set d v))
    (sp : g.get rsp = s.cpu.gpr.rsp) (bp : g.get rbp = s.cpu.gpr.rbp) :
    PureStep s t len := by
  refine ⟨by rw [q.gprs_eq]; exact q,?_,?_⟩
  · rw [q.gprs_eq]; exact (gprs_get_set_ne _ hs _).trans sp
  · rw [q.gprs_eq]; exact (gprs_get_set_ne _ hb _).trans bp

inductive Src where
  | dataOp (i : Data)
  | fetch (i : UInt16)
  | select (c y n : Reg)
  | cmp (c : CmpCond) (w : Bool) (a b : Reg)

structure Op where
  d : Reg
  src : Src

def Op.bytes (u : Op) : List Byte :=
  match u.src with
  | .dataOp i => i.bytes u.d
  | .fetch j => mov64rm u.d rbp (displacement j)
  | .select c y n => selectSeq u.d c y n
  | .cmp c w a b => cmpSeq c w u.d a b

def Op.ok (n : UInt16) (u : Op) : Bool :=
  decide (u.d ≠ rsp ∧ u.d ≠ rbp) &&
    match u.src with
    | .dataOp i => i.valid
    | .fetch j => decide (j < n)
    | .cmp .. | .select .. => true

def Op.act (z : Cells) (x : Bank) (u : Op) : Bank :=
  match u.src with
  | .dataOp i => writes x u.d (i.term x u.d)
  | .fetch j => writes x u.d (z j)
  | .select c y n => writes x u.d (do return .select (← x c) (← x y) (← x n))
  | .cmp c w a b =>
    writes (writes x rax none) u.d (do return .cmp c w (← x a) (← x b))

theorem runOp (o : Oracle) (k : Nat) (u : Op) (f : Frame n s)
    (hg : Holds ρ x (file s)) (ht : Tracks ρ z s)
    (ok : u.ok n = true) (bs : BytesAt prof.feat s s.cpu.rip u.bytes) :
    ∃ t, Reach o (s,k) t ∧ PureStep s t.1 u.bytes.length ∧
      Holds ρ (u.act z x) (file t.1) ∧
      ∀ r, r ≠ rax → u.d ≠ r → t.1.cpu.gpr.get r = s.cpu.gpr.get r := by
  obtain ⟨d,j⟩ := u
  obtain ⟨hd,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hs,hb⟩ := of_decide_eq_true hd
  cases j with
  | dataOp i =>
    obtain ⟨q,rq,g⟩ := one (i.run d f.tf valid bs) o k
    refine ⟨q,rq,pureOf hs hb g rfl rfl,hg.write ?_ ?_,?_⟩
    · intro e he
      unfold file
      rw [g.gprs_eq,gprs_get_set_self]
      exact Data.sound hg valid he
    · intro r ne
      unfold file
      rw [g.gprs_eq,gprs_get_set_ne _ ne.symm]
    · intro r _ ne
      rw [g.gprs_eq,gprs_get_set_ne _ ne]
  | fetch j =>
    obtain ⟨q,rq,g⟩ := one (load f.tf f.ac d j (f.read j (of_decide_eq_true valid)) bs) o k
    refine ⟨q,rq,pureOf hs hb g rfl rfl,hg.write ?_ ?_,?_⟩
    · intro e he
      unfold file
      rw [g.gprs_eq,gprs_get_set_self]
      exact ht _ _ he
    · intro r ne
      unfold file
      rw [g.gprs_eq,gprs_get_set_ne _ ne.symm]
    · intro r _ ne
      rw [g.gprs_eq,gprs_get_set_ne _ ne]
  | select c y n =>
    obtain ⟨q,rq,g⟩ := selectRun o k f.tf d c y n bs
    refine ⟨q,rq,pureOf hs hb g rfl rfl,hg.write ?_ ?_,?_⟩
    · intro e he
      simp only [bind,Option.bind_eq_some_iff,pure] at he
      obtain ⟨a,ha,b,hb',l,hl,eq⟩ := he
      cases eq
      rw [Term.val,← hg _ _ ha,← hg _ _ hb',← hg _ _ hl]
      unfold file
      rw [g.gprs_eq,gprs_get_set_self]
      rw [apply_ite UInt64.ofBitVec]; rfl
    · intro r ne
      unfold file
      rw [g.gprs_eq,gprs_get_set_ne _ ne.symm]
    · intro r _ ne
      rw [g.gprs_eq,gprs_get_set_ne _ ne]
  | cmp c w a b =>
    obtain ⟨q,lo,rq,g⟩ := cmpRun o k f.tf c w d a b bs
    have ht' : Holds ρ (writes x rax none) (fun r => UInt64.ofBitVec ((s.cpu.gpr.set rax lo).get r)) :=
      hg.write (by intro e he; contradiction) (by
        intro r ne
        unfold file
        rw [gprs_get_set_ne _ ne.symm])
    refine ⟨q,rq,pureOf hs hb g rfl rfl,ht'.write ?_ ?_,?_⟩
    · intro e he
      simp only [bind,Option.bind_eq_some_iff,pure] at he
      obtain ⟨l,hl,r,hr,eq⟩ := he
      cases eq
      rw [Term.val,← hg _ _ hl,← hg _ _ hr]
      unfold file
      rw [g.gprs_eq,gprs_get_set_self]
      rfl
    · intro r ne
      unfold file
      rw [g.gprs_eq,gprs_get_set_ne _ ne.symm]
    · intro r hr ne
      rw [g.gprs_eq,gprs_get_set_ne _ ne,gprs_get_set_ne _ hr.symm]

def Keeps (ops : List Op) (s t : State) : Prop :=
  ∀ r, r ≠ rax → (∀ u ∈ ops, u.d ≠ r) → t.cpu.gpr.get r = s.cpu.gpr.get r

theorem runOps (o : Oracle) (k : Nat) (us : List Op) (f : Frame n s)
    (hg : Holds ρ x (file s)) (ht : Tracks ρ z s)
    (ok : us.all (Op.ok n) = true) (bs : BytesAt prof.feat s s.cpu.rip (us.flatMap Op.bytes)) :
    ∃ t, Reach o (s,k) t ∧ PureStep s t.1 (us.flatMap Op.bytes).length ∧
      Holds ρ (us.foldl (Op.act z) x) (file t.1) ∧ Keeps us s t.1 := by
  induction us generalizing s k x with
  | nil =>
    refine ⟨(s,k),⟨0,rfl⟩,⟨?_,rfl,rfl⟩,hg,fun _ _ _ => rfl⟩
    simpa only [List.flatMap_nil,List.length_nil,addr_add_zero] using
      (show StateAt s s s.cpu.rip s.cpu.gpr from ⟨rfl,rfl,rfl,f.tf,rfl,rfl,rfl,rfl⟩)
  | cons u us ih =>
    rw [List.flatMap_cons] at bs ⊢
    obtain ⟨hu,hus⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨q,rq,hq,gq,kq⟩ := runOp o k u f hg ht hu bs.append_left
    have tail := hq.post.bytesAt bs.append_right
    rw [← hq.post.rip_eq] at tail
    obtain ⟨t,rt,pt,gt,kt⟩ := ih q.2 (f.next hq) gq (ht.next hq) hus tail
    refine ⟨t,trans rq rt,⟨?_,pt.sp.trans hq.sp,pt.bp.trans hq.bp⟩,gt,?_⟩
    · rw [List.length_append,← addr_add_add,← hq.post.rip_eq]
      exact hq.post.trans pt.post
    intro r hr ne
    exact (kt r hr (fun a ha => ne a (List.mem_cons_of_mem _ ha))).trans
      (kq r hr (ne u (List.mem_cons_self ..)))

structure Program where
  ops : List Op
  dest : Option (UInt16 × Reg) := none

def saveBytes : Option (UInt16 × Reg) → List Byte
  | none => []
  | some (j,r) => mov64mr rbp (displacement j) r

def Program.bytes (p : Program) := p.ops.flatMap Op.bytes ++ saveBytes p.dest

def Program.ok (n : UInt16) (p : Program) :=
  p.ops.all (Op.ok n) && p.dest.all fun a => decide (a.1 < n)

def Program.regs (p : Program) (x : Bank) (z : Cells) := p.ops.foldl (Op.act z) x

def Program.cells (p : Program) (x : Bank) (z : Cells) : Cells :=
  match p.dest with
  | none => z
  | some (i,r) => fun j => if i = j then p.regs x z r else z j

/-- All other memory words are preserved. In particular the caller's saved
    return address is unchanged when it lies outside the destination. -/
structure Post (n : UInt16) (s t : State) (len : Nat) (dest : Option (UInt16 × Reg)) : Prop where
  pc : t.cpu.rip = s.cpu.rip.add len
  sp : t.cpu.gpr.rsp = s.cpu.gpr.rsp
  bp : t.cpu.gpr.rbp = s.cpu.gpr.rbp
  frame : Frame n t
  thread : t.thread = s.thread
  other : ∀ a, (∀ j r, dest = some (j,r) → Apart (address s.cpu.gpr.rbp j) a) →
    word t.proc.mm.mem a = word s.proc.mm.mem a

structure Effects (p : Program) (s t : State) : Prop where
  regs : Keeps p.ops s t
  pk : t.cpu.pkru = s.cpu.pkru
  mem : t.proc.mm.mem = s.proc.mm.mem ∨ ∃ i r, ∃ v : Addr, p.dest = some (i,r) ∧
    t.proc.mm.mem = writeBytes s.proc.mm.mem (address s.cpu.gpr.rbp i) (toBytesLE v 8)

theorem runProgramEffects (o : Oracle) (k : Nat) (p : Program) (f : Frame n s)
    (hg : Holds ρ x (file s)) (ht : Tracks ρ z s) (ok : p.ok n = true)
    (bs : BytesAt prof.feat s s.cpu.rip p.bytes) :
    ∃ t, Reach o (s,k) t ∧ Post n s t.1 p.bytes.length p.dest ∧
      Holds ρ (p.regs x z) (file t.1) ∧ Tracks ρ (p.cells x z) t.1 ∧ Effects p s t.1 := by
  obtain ⟨us,dest⟩ := p
  obtain ⟨oks,od⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨q,rq,g,m,keep⟩ := runOps o k us f hg ht oks bs.append_left
  have fq := f.next g
  have tq := ht.next g
  cases dest with
  | none =>
    refine ⟨q,rq,⟨?_,g.sp,g.bp,fq,g.post.thread_eq,?_⟩,m,tq,
      keep,g.post.pkru_eq,.inl (by rw [g.post.proc_eq])⟩
    · simpa only [Program.bytes,saveBytes,List.append_nil] using g.post.rip_eq
    · intro a _
      rw [g.post.proc_eq]
  | some pair =>
    obtain ⟨i,r⟩ := pair
    have hi : i < n := of_decide_eq_true od
    have tail := g.post.bytesAt bs.append_right
    rw [← g.post.rip_eq] at tail
    obtain ⟨t,rt,pc,gr,tf,ac,pk,thread,mem⟩ :=
      one (store fq.tf fq.ac r i (fq.write i hi) tail) o q.2
    refine ⟨t,trans rq rt,⟨?_,?_,?_,?_,thread.trans g.post.thread_eq,?_⟩,?_,?_,?_⟩
    · rw [pc,g.post.rip_eq,addr_add_add,Program.bytes,List.length_append]
      rfl
    · rw [gr,g.sp]
    · rw [gr,g.bp]
    · refine ⟨tf,ac,?_,?_,?_,by rw [gr]; exact fq.bound⟩
      · rw [mem]; exact (stable fq.privatePages _ _).priv
      · intro j hj a ha
        rw [gr]
        simp only [mem,pk,writeCheck fq.privatePages]
        exact fq.read j hj a ha
      · intro j hj a ha
        rw [gr]
        simp only [mem,pk,writeCheck fq.privatePages]
        exact fq.write j hj a ha
    · intro a ha
      rw [mem,readOther fq.privatePages (by rw [g.bp]; exact ha i r rfl),g.post.proc_eq]
    · unfold file
      rw [gr]
      exact m
    · intro j e he
      dsimp only [Program.cells] at he
      rw [mem,gr]
      split at he
      · subst j
        rw [readWritten (fq.write i hi) fq.privatePages (fq.bound i hi)]
        exact m _ _ he
      · rename_i ne
        rw [readOther fq.privatePages (spill_disjoint _ i j ne)]
        exact tq _ _ he

    · refine ⟨?_,pk.trans g.post.pkru_eq,.inr ⟨i,r,q.1.cpu.gpr.get r,rfl,?_⟩⟩
      · intro a ha ne; rw [gr]; exact keep a ha ne
      · rw [mem,g.post.proc_eq,g.bp]

theorem runProgram (o : Oracle) (k : Nat) (p : Program) (f : Frame n s)
    (hg : Holds ρ x (file s)) (ht : Tracks ρ z s) (ok : p.ok n = true)
    (bs : BytesAt prof.feat s s.cpu.rip p.bytes) :
    ∃ t, Reach o (s,k) t ∧ Post n s t.1 p.bytes.length p.dest ∧
      Holds ρ (p.regs x z) (file t.1) ∧ Tracks ρ (p.cells x z) t.1 := by
  obtain ⟨t,run,post,regs,mem,_⟩ := runProgramEffects o k p f hg ht ok bs
  exact ⟨t,run,post,regs,mem⟩

abbrev Place := Reg ⊕ UInt16

def place (plan : AllocPlan) (v : VReg) : Option Place :=
  match plan.locOf v with
  | .physGpr p => some (.inl (regOf (X64.physGprOf p).toNat))
  | .spill i => some (.inr i)
  | _ => none

def valueAt (s : State) : Place → UInt64
  | .inl r => file s r
  | .inr i => UInt64.ofBitVec (word s.proc.mm.mem (address s.cpu.gpr.rbp i))

def Agree (plan : AllocPlan) (live : List VReg) (s : State) (ρ : Values) :=
  ∀ v ∈ live, ∀ a, place plan v = some a → valueAt s a = ρ v

def initial (plan : AllocPlan) (live : List VReg) (a : Place) : Option Term :=
  (live.find? fun v => decide (place plan v = some a)).map Term.var

theorem Agree.initial {plan : AllocPlan} {live : List VReg}
    (h : Agree plan live s ρ) (a : Place) (e : Term) (he : initial plan live a = some e) :
    valueAt s a = e.val ρ := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
  have hp := List.find?_some hv
  exact h v (List.mem_of_find?_eq_some hv) a (of_decide_eq_true hp)

def outputs (sl : SinterSlot) (live : List VReg) := slotDefs sl ++ live

def validates (fn : SinterFunc) (plan : AllocPlan) (sl : SinterSlot)
    (live : List VReg) (p : Program) (σ : Subst) : Bool :=
  let ini := initial plan (slotUses fn sl ++ live)
  let x := fun r => ini (.inl r)
  let z := fun i => ini (.inr i)
  (outputs sl live).all fun v =>
    match place plan v with
    | none => plan.locOf v == .erased
    | some (.inl r) => denotes (p.regs x z r) (σ v)
    | some (.inr i) => denotes (p.cells x z i) (σ v)

def checkBodySlot (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat) (cur : Nat)
    (pos : Point) (sl : SinterSlot) (live : List VReg) (p : Program) : Bool :=
  !sl.isTerminator && (test sl).isNone && p.ok plan.numSpills &&
  decide ((bodyView (X64.emitBodySlot? fn plan offs) cur sl).map (List.map UInt8.toBitVec) = some p.bytes) &&
    match target fn pos false sl with
    | some (.toPoint _ σ) => validates fn plan sl live p σ
    | _ => false

/-- One source step and a finite sequence of real instructions, for all
    operands, machine states, oracle choices and stream positions. The live
    list names values crossing the slot. The definitions are always checked. -/
theorem simulates_x64_body_slot {m : SinterModule} {fn : SinterFunc} {plan : AllocPlan}
    {offs : Array Nat} {cur : Nat} {pos : Point} {sl : SinterSlot} {live : List VReg}
    {p : Program} {st : ExecState} {bs : List UInt8}
    (cert : checkBodySlot fn plan offs cur pos sl live p = true)
    (emit : bodyView (X64.emitBodySlot? fn plan offs) cur sl = some bs)
    (hm : m.funcs[0]? = some fn) (hs : Here fn pos st)
    (hb : pos.block.toNat < fn.blocks.size) (hi : fn.getSlot? pos.pc.toNat = some sl)
    (f : Frame plan.numSpills s)
    (args : Agree plan (slotUses fn sl ++ live) s (rdReg st.regs))
    (fetch : BytesAt prof.feat s s.cpu.rip (bs.map UInt8.toBitVec)) (o : Oracle) (k : Nat) :
    ∃ st' steps t u, stepState m st = some (.next st') ∧
      runX64Steps prof o steps s k = some (t,u) ∧ Post plan.numSpills s t bs.length p.dest ∧
      Agree plan (outputs sl live) t (rdReg st'.regs) := by
  unfold checkBodySlot at cert
  simp only [Bool.and_eq_true,decide_eq_true_eq,emit,Option.map_some,Option.some.injEq,
    Option.isNone_iff_eq_none] at cert
  obtain ⟨⟨⟨⟨_,nt⟩,ok⟩,eq⟩,out⟩ := cert
  rw [eq] at fetch
  split at out <;> try contradiction
  rename_i pt σ tg
  have step := target_sound hm hs hb hi (d := .toPoint pt σ) (by rw [choose,nt]; exact tg)
  cases h : stepState m st with
  | none => rw [h] at step; contradiction
  | some res =>
    rw [h] at step
    cases res with
    | next st' =>
      obtain ⟨_,models⟩ := step
      let ini := initial plan (slotUses fn sl ++ live)
      have hg : Holds (rdReg st.regs) (fun r => ini (.inl r)) (file s) :=
        fun r => args.initial (.inl r)
      have hz : Tracks (rdReg st.regs) (fun i => ini (.inr i)) s :=
        fun i => args.initial (.inr i)
      obtain ⟨⟨t,u⟩,⟨n,run⟩,post,g,z⟩ := runProgram o k p f hg hz ok fetch
      have len : bs.length = p.bytes.length := by rw [← eq,List.length_map]
      refine ⟨st',n,t,u,rfl,run,by rw [len]; exact post,?_⟩
      intro v hv a ha
      rw [models v]
      have hv' := List.all_eq_true.mp out v hv
      rw [ha] at hv'
      cases a with
      | inl r =>
        obtain ⟨e,he,eq'⟩ := denotes_sound (rdReg st.regs) hv'
        exact (g r e he).trans eq'
      | inr i =>
        obtain ⟨e,he,eq'⟩ := denotes_sound (rdReg st.regs) hv'
        exact (z i e he).trans eq'
    | _ => contradiction

end Sinter.Cert.Cfg.X
