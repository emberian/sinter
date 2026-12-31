/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgScheduler
import Sinter.Cert.CfgX86Slots

/-! Simultaneous block arguments in the x86 process model. Stack writes
    preserve code fetch by disjointness from the spill area. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Sinter.Cert.IsaSimulation.X86
open ZellicX86 Cfg.X Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Step Trjitt.Emit.X64Encoder

def Quiet (p : Profile) (o : Oracle) := ∀ k, (o k (.between p.cpus)).val = []

theorem quiet_step {p : Profile} {o : Oracle} (quiet : Quiet p o) (s : State) (k : Nat) :
    (step p s).runStream o k = (instruction p s).runStream o (k+1) := by
  change (match envEvents p.feat s (o k (.between p.cpus)).val with
    | .running u _ => instruction p u
    | r => Pure.pure r : Req StepResult).runStream o (k+1) = _
  rw [quiet k]
  rfl

theorem process_step {p : Profile} {s : State} {P : State → Prop} (one : OneAt p s P)
    {o : Oracle} (quiet : Quiet p o) (k : Nat) :
    ∃ u t, (step p s).runStream o k = (.running u none,t) ∧ P u := by
  obtain ⟨u,t,h,post⟩ := one o (k+1)
  refine ⟨u,t,?_,post⟩
  rw [quiet_step quiet]
  change (match (instruction p s).runStream o (k+1) with
    | (.running v none,j) => some (v,j)
    | _ => none) = some (u,t) at h
  split at h <;> simp_all

/-- Compose symbolic instruction postconditions, threading the actual
    process oracle position, including flag nondeterminism. -/
inductive Trace : Nat → State → (State → Prop) → Prop
  | stop {s P} : P s → Trace 0 s P
  | cons {n s P Q} : One s P → (∀ u, P u → Trace n u Q) → Trace (n+1) s Q

theorem Trace.run {n : Nat} {s : State} {P : State → Prop} (trace : Trace n s P)
    {o : Oracle} (quiet : Quiet prof o) (k : Nat) :
    ∃ u t, ZellicX86.run prof o n s k = (.running u,[],t) ∧ P u := by
  induction trace generalizing k with
  | stop h => exact ⟨_,_,rfl,h⟩
  | cons one _ ih =>
    obtain ⟨u,t,eq,h⟩ := process_step one quiet k
    obtain ⟨v,r,steps,post⟩ := ih u h t
    exact ⟨v,r,by simp only [ZellicX86.run,eq,steps]; rfl,post⟩

/-- Interpret a move trace directly as instruction steps. There is no
    inter-instruction process transition in this semantics. -/
theorem Trace.instructions {n : Nat} {s : State} {P : State → Prop} (trace : Trace n s P)
    (o : Oracle) (k : Nat) : ∃ t j, runX64Steps prof o n s k = some (t,j) ∧ P t := by
  induction trace generalizing k with
  | stop h => exact ⟨_,_,rfl,h⟩
  | @cons n s P Q step _ ih =>
    obtain ⟨t,j,h,ht⟩ := step o k
    obtain ⟨u,l,run,p⟩ := ih t ht j
    exact ⟨u,l,by rw [Nat.add_comm,runX64Steps_add,h]; exact run,p⟩

end Sinter.Cert.IsaSimulation.X86

namespace Sinter.Cert.IsaSimulation.X86Moves
open Sinter.Ir Sinter.Backend ZellicX86 Cfg.X X86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Step Trjitt.Emit.X64Encoder

private theorem congr2 {α β γ : Type} (f : α → β → γ) {a b c d} (x : a = b) (y : c = d) :
    f a c = f b d := by rw [x,y]

def view (e : Encoding) := e.view.map UInt8.toBitVec

private theorem rr (d a : Reg) (ne : d ≠ a) :
    view (X64.encMov64rr d.val.toUInt8 a.val.toUInt8) = mov64rr d a := by
  have h : ∀ d a : Reg, d ≠ a →
      view (X64.encMov64rr d.val.toUInt8 a.val.toUInt8) = mov64rr d a := by decide +kernel
  exact h d a ne

private theorem disp (i : UInt16) :
    X64.fitsDisp8 (X64.spillDisp i) = fitsInt8 (displacement i) := by
  have lim : i.toNat < 65536 := i.toBitVec.isLt
  have d : (displacement i).toInt = X64.spillDisp i := by
    change (Int32.ofInt _).toBitVec.toInt = _
    rw [Int32.toBitVec_ofInt,BitVec.toInt_ofInt_eq_self (by decide : 0 < 32)
      (by unfold X64.spillDisp; omega) (by unfold X64.spillDisp; omega)]
  simp only [X64.fitsDisp8,fitsInt8,d]

private theorem d8 (i : UInt16) :
    (X64.disp8Byte (X64.spillDisp i)).toBitVec =
      BitVec.ofNat 8 (displacement i).toUInt32.toNat := by
  apply BitVec.eq_of_toNat_eq
  change (Int8.ofInt _).toBitVec.toNat = (BitVec.ofNat 8 (Int32.ofInt _).toBitVec.toNat).toNat
  rw [Int8.toBitVec_ofInt,Int32.toBitVec_ofInt]
  simp only [BitVec.toNat_ofInt,BitVec.toNat_ofNat]
  omega

private theorem d32 (d : Int) :
    view (X64.disp32Bytes d) = le32i (Int32.ofInt d) := by
  generalize h : Int32.ofInt d = v
  unfold X64.disp32Bytes
  rw [h]
  change [v.toUInt32.toUInt8.toBitVec, (v.toUInt32 >>> 8).toUInt8.toBitVec,
    (v.toUInt32 >>> 16).toUInt8.toBitVec, (v.toUInt32 >>> 24).toUInt8.toBitVec] = _
  simp [le32i,le32]
  refine ⟨?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat] <;> rfl

private theorem mem (r : Reg) (i : UInt16) :
    view (X64.memBaseDisp r.val.toUInt8 X64.rbp (X64.spillDisp i)) =
      encodeMemRM r.val rbp (displacement i) := by
  have fields : ∀ a : Reg,
      (X64.modrm 1 a.val.toUInt8 5).toBitVec = modrmByte 1 a.val rbp.val ∧
      (X64.modrm 2 a.val.toUInt8 5).toBitVec = modrmByte 2 a.val rbp.val := by decide +kernel
  obtain ⟨a,b⟩ := fields r
  simp only [X64.memBaseDisp,encodeMemRM,show X64.rbp &&& 7 = 5 from rfl,
    show ((5 : UInt8) != 5) = false from rfl,show ((5 : UInt8) == 4) = false from rfl,
    show (rbp.val % 8 != 5) = false from rfl, show (rbp.val % 8 == 4) = false from rfl,
    Bool.and_false,Bool.false_eq_true,↓reduceIte,disp]
  split
  · exact congr2 List.cons a (congrArg (fun x => [x]) (d8 i))
  · simp only [view,Encoding.view_append,List.map_append]
    exact congr2 List.cons b (d32 _)

private theorem loads (r : Reg) (i : UInt16) :
    view (X64.encLoad64Disp r.val.toUInt8 X64.rbp (X64.spillDisp i)) =
      mov64rm r rbp (displacement i) := by
  have head : ∀ a : Reg, view (Encoding.two (X64.rex true (a.val.toUInt8 ≥ 8) false
      (X64.rbp ≥ 8)) 0x8B) = [rexByte true (a.val ≥ 8) false (rbp.val ≥ 8),0x8B#8] := by
    decide +kernel
  simp only [X64.encLoad64Disp,view,Encoding.view_append,List.map_append]
  exact congr2 List.append (head r) (mem r i)

private theorem stores (r : Reg) (i : UInt16) :
    view (X64.encStore64Disp X64.rbp r.val.toUInt8 (X64.spillDisp i)) =
      mov64mr rbp (displacement i) r := by
  have head : ∀ a : Reg, view (Encoding.two (X64.rex true (a.val.toUInt8 ≥ 8) false
      (X64.rbp ≥ 8)) 0x89) = [rexByte true (a.val ≥ 8) false (rbp.val ≥ 8),0x89#8] := by
    decide +kernel
  simp only [X64.encStore64Disp,view,Encoding.view_append,List.map_append]
  exact congr2 List.append (head r) (mem r i)

abbrev Bytes := List ZellicX86.Byte
abbrev Loc := Reg ⊕ UInt16

def read (s : State) : Loc → BitVec 64
  | .inl r => s.cpu.gpr.get r
  | .inr i => word s.proc.mm.mem (address s.cpu.gpr.rbp i)

def Valid (n : UInt16) : Loc → Prop
  | .inl r => r ≠ rsp ∧ r ≠ rbp
  | .inr i => i < n

def Safe (n : UInt16) (s : State) (bs : Bytes) :=
  ∀ j, j < bs.length → ∀ i, i < n → ∀ k, k < 8 →
    s.cpu.rip.add j ≠ (address s.cpu.gpr.rbp i).add k

structure Stream (n : UInt16) (s : State) (bs : Bytes) : Prop where
  frame : Frame n s
  code : BytesAt prof.feat s s.cpu.rip bs
  safe : Safe n s bs

structure Next (n : UInt16) (s t : State) (len : Nat) (tail : Bytes) : Prop where
  pc : t.cpu.rip = s.cpu.rip.add len
  sp : t.cpu.gpr.rsp = s.cpu.gpr.rsp
  bp : t.cpu.gpr.rbp = s.cpu.gpr.rbp
  stream : Stream n t tail
  other : ∀ a, (∀ i, i < n → Apart (address s.cpu.gpr.rbp i) a) →
    word t.proc.mm.mem a = word s.proc.mm.mem a

variable {n : UInt16} {s t u : State} {bs tail : Bytes}

private theorem Next.trans {a b : Nat} {rest : Bytes}
    (h : Next n s t a rest) (g : Next n t u b tail) :
    Next n s u (a+b) tail :=
  ⟨by rw [g.pc,h.pc,addr_add_add],g.sp.trans h.sp,g.bp.trans h.bp,g.stream,
    fun a ha => (g.other a (by rw [h.bp]; exact ha)).trans (h.other a ha)⟩

private theorem suffix (h : Stream n s (bs ++ tail))
    (pc : t.cpu.rip = s.cpu.rip.add bs.length) (bp : t.cpu.gpr.rbp = s.cpu.gpr.rbp) :
    Safe n t tail := by
  intro j hj
  rw [pc,bp,addr_add_add]
  exact h.safe _ (by rw [List.length_append]; omega)

private theorem regNext {d : Reg} {v : BitVec 64} (h : Stream n s (bs ++ tail))
    (ok : Valid n (.inl d))
    (g : StateAt s t (s.cpu.rip.add bs.length) (s.cpu.gpr.set d v)) :
    Next n s t bs.length tail ∧
    ∀ l, read t l = if (.inl d : Loc) = l then v else read s l := by
  have q := pureOf ok.1 ok.2 g rfl rfl
  refine ⟨⟨g.rip_eq,q.sp,q.bp,⟨h.frame.next q,?_,suffix h g.rip_eq q.bp⟩,fun _ _ => by rw [g.proc_eq]⟩,?_⟩
  · rw [g.rip_eq]
    exact g.bytesAt h.code.append_right
  · rintro (r|i)
    · simp [read,g.gprs_eq,gprs_get_set_eq_ite,eq_comm]
    · simp [read,g.proc_eq,q.bp]

private theorem spillNext {i : UInt16} {v : BitVec 64} (h : Stream n s (bs ++ tail)) (hi : i < n)
    (pc : t.cpu.rip = s.cpu.rip.add bs.length) (gr : t.cpu.gpr = s.cpu.gpr)
    (tf : t.cpu.rflags.tf = false) (ac : t.cpu.rflags.ac = false)
    (pk : t.cpu.pkru = s.cpu.pkru)
    (mw : t.proc.mm.mem = writeBytes s.proc.mm.mem (address s.cpu.gpr.rbp i) (toBytesLE v 8)) :
    Next n s t bs.length tail ∧
    ∀ l, read t l = if (.inr i : Loc) = l then v else read s l := by
  have f := h.frame
  have bp : t.cpu.gpr.rbp = s.cpu.gpr.rbp := by rw [gr]
  have clear := suffix h pc bp
  refine ⟨⟨pc,by rw [gr],bp,⟨⟨tf,ac,?_,?_,?_,by rw [bp]; exact f.bound⟩,?_,clear⟩,?_⟩,?_⟩
  · rw [mw]; exact (stable f.privatePages _ _).priv
  · intro j hj a ha
    simp only [bp,mw,pk,writeCheck f.privatePages]
    exact f.read j hj a ha
  · intro j hj a ha
    simp only [bp,mw,pk,writeCheck f.privatePages]
    exact f.write j hj a ha
  · intro j hj
    have outside : ∀ k, k < (toBytesLE v 8).length →
        t.cpu.rip.add j ≠ (address s.cpu.gpr.rbp i).add k := by
      rw [← bp]
      exact fun k hk => clear _ hj _ hi _ (by simpa [toBytesLE] using hk)
    rw [mw,pk,writeCheck f.privatePages,untouched f.privatePages _ _ _ outside,pc]
    exact h.code.append_right j hj
  · intro a ha; rw [mw,readOther f.privatePages (ha i hi)]
  · rintro (r|j)
    · simp [read,gr]
    · simp only [read,bp,mw,Sum.inr.injEq]
      by_cases same : i = j
      · subst j
        rw [ite_eq_left rfl,readWritten (f.write i hi) f.privatePages (f.bound i hi)]
      · rw [ite_eq_right same,readOther f.privatePages (spill_disjoint _ i j same)]

def enc : Loc → Loc → Bytes
  | .inl a, .inl d => if d = a then [] else mov64rr d a
  | .inr a, .inl d => mov64rm d rbp (displacement a)
  | .inl a, .inr d => mov64mr rbp (displacement d) a
  | .inr a, .inr d => mov64rm rax rbp (displacement a) ++ mov64mr rbp (displacement d) rax

def cost : Loc → Loc → Nat
  | .inl a, .inl d => if d = a then 0 else 1
  | .inr _, .inr _ => 2
  | _, _ => 1

private theorem copy (a d : Loc) (va : Valid n a) (vd : Valid n d)
    (h : Stream n s (enc a d ++ tail)) :
    Trace (cost a d) s fun t => Next n s t (enc a d).length tail ∧
      ∀ l : Loc, l ≠ .inl rax → read t l = if d = l then read s a else read s l := by
  have f := h.frame
  match a, d with
  | .inl a, .inl d =>
    by_cases same : d = a
    · subst d
      simp only [enc,cost,↓reduceIte,List.nil_append,List.length_nil] at h ⊢
      refine .stop ⟨⟨(addr_add_zero _).symm,rfl,rfl,h,fun _ _ => rfl⟩,?_⟩
      intro l _
      split <;> simp_all
    · simp only [enc,cost,same,↓reduceIte] at h ⊢
      apply Trace.cons (move f.tf d a h.code.append_left)
      intro t ht
      obtain ⟨next,post⟩ := regNext h vd ht
      exact .stop ⟨next,fun l _ => post l⟩
  | .inr a, .inl d =>
    apply Trace.cons (load f.tf f.ac d a (f.read a va) h.code.append_left)
    intro t ht
    obtain ⟨next,post⟩ := regNext h vd ht
    exact .stop ⟨next,fun l _ => post l⟩
  | .inl a, .inr d =>
    apply Trace.cons (Cfg.X.store f.tf f.ac a d (f.write d vd) h.code.append_left)
    rintro t ⟨pc,gr,tf,ac,pk,_,mw⟩
    obtain ⟨next,post⟩ := spillNext h vd pc gr tf ac pk mw
    exact .stop ⟨next,fun l _ => post l⟩
  | .inr a, .inr d =>
    rw [enc,List.append_assoc] at h
    apply Trace.cons (load f.tf f.ac rax a (f.read a va) h.code.append_left)
    intro t ht
    obtain ⟨next,post⟩ := regNext h (d := rax) (by simp only [Valid]; decide) ht
    have g := next.stream.frame
    apply Trace.cons (Cfg.X.store g.tf g.ac rax d (g.write d vd) next.stream.code.append_left)
    rintro u ⟨pc,gr,tf,ac,pk,_,mw⟩
    obtain ⟨last,out⟩ := spillNext next.stream vd pc gr tf ac pk mw
    rw [enc,List.length_append]
    refine .stop ⟨next.trans last,?_⟩
    intro l ne
    have saved := post (.inl rax)
    rw [ite_eq_left rfl] at saved
    rw [out,post l,ite_eq_right (Ne.symm ne)]
    exact congrArg (fun v => if (Sum.inr d : Loc) = l then v else read s l) saved

private def raw : Loc → Loc → Encoding
  | .inl a, .inl d => X64.encMov64rr d.val.toUInt8 a.val.toUInt8
  | .inr a, .inl d => X64.encLoad64Disp d.val.toUInt8 X64.rbp (X64.spillDisp a)
  | .inl a, .inr d => X64.encStore64Disp X64.rbp a.val.toUInt8 (X64.spillDisp d)
  | .inr a, .inr d => X64.encLoad64Disp X64.rax X64.rbp (X64.spillDisp a) ++
      X64.encStore64Disp X64.rbp X64.rax (X64.spillDisp d)

private theorem raw_eq (a d : Loc) : view (raw a d) = enc a d := by
  match a,d with
  | .inl a, .inl d =>
    by_cases hd : d = a
    · subst d
      simp [raw,enc,view,X64.encMov64rr]
    · rw [raw,enc,ite_eq_right hd]; exact rr d a hd
  | .inr a, .inl d => exact loads d a
  | .inl a, .inr d => exact stores a d
  | .inr a, .inr d =>
    simp only [raw,view,Encoding.view_append,List.map_append]
    exact congr2 List.append (loads rax a) (stores rax d)

def fits (n : UInt16) : RegLoc → Prop
  | .physGpr i => i.toNat < 10
  | .spill i => i < n
  | _ => False

def reg (i : UInt8) := regOf (X64.physGprOf i).toNat

def loc : RegLoc → Loc
  | .physGpr i => .inl (reg i)
  | .spill i => .inr i
  | _ => .inl rax

private theorem nums (i : UInt8) :
    (reg i).val.toUInt8 = X64.physGprOf i ∧ reg i ≠ rsp ∧ reg i ≠ rbp ∧ reg i ≠ rax ∧ reg i ≠ rdx := by
  have h : ∀ k : Fin 256, let j := k.val.toUInt8
      (reg j).val.toUInt8 = X64.physGprOf j ∧ reg j ≠ rsp ∧ reg j ≠ rbp ∧
      reg j ≠ rax ∧ reg j ≠ rdx := by decide +kernel
  simpa using h ⟨i.toNat,i.toBitVec.isLt⟩

private theorem inj {x y : RegLoc} (a : fits n x) (b : fits n y) :
    loc x = loc y ↔ x = y := by
  have uniq : ∀ i j : Fin 10, reg i.val.toUInt8 = reg j.val.toUInt8 →
      i.val.toUInt8 = j.val.toUInt8 := by decide +kernel
  cases x <;> cases y <;> simp_all only [fits,loc,Sum.inl.injEq,Sum.inr.injEq,RegLoc.physGpr.injEq,
    RegLoc.spill.injEq,reduceCtorEq,iff_self] <;> try contradiction
  rename_i i j
  exact ⟨fun h => by simpa using uniq ⟨_,a⟩ ⟨_,b⟩ (by simpa using h),congrArg reg⟩

private theorem valid {l : RegLoc} (h : fits n l) :
    Valid n (loc l) ∧ loc l ≠ .inl rax ∧ loc l ≠ .inl rdx := by
  cases l <;> simp only [fits] at h <;> try contradiction
  · rename_i i
    obtain ⟨_,sp,bp,a,d⟩ := nums i
    exact ⟨⟨sp,bp⟩,fun eq => a (Sum.inl.inj eq),fun eq => d (Sum.inl.inj eq)⟩
  · exact ⟨h,by simp [loc],by simp [loc]⟩

abbrev File := Cfg.Scheduler.Storage (BitVec 64)
def fileOf (s : State) : File := ⟨read s ∘ loc,s.cpu.gpr.rdx⟩

structure Inv (n : UInt16) (f : File) (s : State) : Prop where
  tmp : read s (.inl rdx) = f.tmp
  live : ∀ l, fits n l → read s (loc l) = f.file l

def pair (p : AllocPlan) : ParallelMove → Loc × Loc
  | .copy a d => (loc (p.locOf a), loc (p.locOf d))
  | .save a => (loc (p.locOf a), .inl rdx)
  | .restore d => (.inl rdx, loc (p.locOf d))

def bytes (p : AllocPlan) (m : ParallelMove) := enc (pair p m).1 (pair p m).2
def count (p : AllocPlan) (m : ParallelMove) := cost (pair p m).1 (pair p m).2

variable {p : AllocPlan} {xs ys : List VReg} {f : File}

structure Edge (p : AllocPlan) (xs ys : List VReg) : Prop where
  arity : xs.length = ys.length
  distinct : (ys.map p.locOf).Nodup
  src : ∀ a ∈ xs, fits p.numSpills (p.locOf a)
  dst : ∀ d ∈ ys, fits p.numSpills (p.locOf d)

private theorem mono {P Q : State → Prop} {k : Nat} (h : Trace k s P)
    (imp : ∀ t, P t → Q t) : Trace k s Q := by
  induction h with
  | stop h => exact .stop (imp _ h)
  | cons one _ ih => exact .cons one fun t ht => ih t ht imp

private theorem bindTrace {P Q : State → Prop} {k j : Nat} (h : Trace k s P)
    (more : ∀ t, P t → Trace j t Q) : Trace (k+j) s Q := by
  induction h with
  | stop h => rw [Nat.zero_add]; exact more _ h
  | cons one _ ih =>
    rw [Nat.succ_add]
    exact .cons one fun t ht => ih t ht more

private theorem oneMove (edge : Edge p xs ys) (inv : Inv p.numSpills f s)
    {m : ParallelMove} (ok : Cfg.Scheduler.FromEdge xs ys m)
    (h : Stream p.numSpills s (bytes p m ++ tail)) :
    Trace (count p m) s fun t => Next p.numSpills s t (bytes p m).length tail ∧
      Inv p.numSpills (Cfg.Scheduler.step p p f m) t := by
  have val : Valid p.numSpills (pair p m).1 ∧ Valid p.numSpills (pair p m).2 := by
    cases m with
    | copy a d => exact ⟨(valid (edge.src _ ok.1)).1,(valid (edge.dst _ ok.2)).1⟩
    | save a => exact ⟨(valid (edge.src _ ok)).1,by simp only [pair,Valid]; decide⟩
    | restore d => exact ⟨by simp only [pair,Valid]; decide,(valid (edge.dst _ ok)).1⟩
  apply mono (copy _ _ val.1 val.2 h)
  rintro t ⟨next,post⟩
  refine ⟨next,?_,?_⟩
  · rw [post _ (by decide)]
    cases m with
    | copy a d => simpa only [pair,(valid (edge.dst d ok.2)).2.2,↓reduceIte,Cfg.Scheduler.step] using inv.tmp
    | save a => simpa only [pair,↓reduceIte,Cfg.Scheduler.step] using inv.live _ (edge.src a ok)
    | restore d => simpa only [pair,(valid (edge.dst d ok)).2.2,↓reduceIte,Cfg.Scheduler.step] using inv.tmp
  · intro l hl
    rw [post _ (valid hl).2.1, inv.live l hl]
    cases m with
    | copy a d =>
      simp only [pair,inj (edge.dst d ok.2) hl,inv.live _ (edge.src a ok.1),Cfg.Scheduler.step]
    | save a =>
      simp only [pair,Ne.symm (valid hl).2.2,↓reduceIte,Cfg.Scheduler.step]
    | restore d =>
      simp only [pair,inj (edge.dst d ok) hl,inv.tmp,Cfg.Scheduler.step]

private theorem many (edge : Edge p xs ys) (ms : List ParallelMove)
    (ok : ∀ m ∈ ms, Cfg.Scheduler.FromEdge xs ys m)
    (inv : Inv p.numSpills f s) (h : Stream p.numSpills s (ms.flatMap (bytes p) ++ tail)) :
    Trace (ms.map (count p)).sum s fun t =>
      Next p.numSpills s t (ms.flatMap (bytes p)).length tail ∧
      Inv p.numSpills (ms.foldl (Cfg.Scheduler.step p p) f) t := by
  induction ms generalizing f s with
  | nil =>
    exact .stop ⟨⟨(addr_add_zero _).symm,rfl,rfl,h,fun _ _ => rfl⟩,inv⟩
  | cons m ms ih =>
    rw [List.flatMap_cons,List.append_assoc] at h
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.foldl_cons]
    apply bindTrace (oneMove edge inv (ok _ (List.mem_cons_self ..)) h)
    rintro t ⟨next,ht⟩
    apply mono (ih (fun u hu => ok u (List.mem_cons_of_mem m hu)) ht next.stream)
    exact fun _ h => ⟨next.trans h.1,h.2⟩

private def encoding (p : AllocPlan) : ParallelMove → Encoding
  | .save a => X64.loadVRegInto p a X64.rdx
  | .restore d => X64.storeFromIntoVReg p X64.rdx d
  | .copy a d =>
    match p.locOf a, p.locOf d with
    | .physGpr i, _ => X64.storeFromIntoVReg p (X64.physGprOf i) d
    | _, .physGpr i => X64.loadVRegInto p a (X64.physGprOf i)
    | _, _ => X64.loadVRegInto p a X64.rax ++ X64.storeFromIntoVReg p X64.rax d

private theorem machine (edge : Edge p xs ys) (m : ParallelMove)
    (ok : Cfg.Scheduler.FromEdge xs ys m) :
    view (encoding p m) = bytes p m := by
  unfold bytes
  rw [← raw_eq]
  cases m with
  | save a =>
    have src := edge.src a ok
    simp only [encoding,pair,X64.loadVRegInto]
    cases e : p.locOf a <;> rw [e] at src <;> try contradiction
    · rename_i i
      simp only [loc,raw,(nums i).1]; rfl
    · rfl
  | restore d =>
    have dst := edge.dst d ok
    simp only [encoding,pair,X64.storeFromIntoVReg]
    cases e : p.locOf d <;> rw [e] at dst <;> try contradiction
    · rename_i i
      simp only [loc,raw,(nums i).1]; rfl
    · rfl
  | copy a d =>
    have src := edge.src a ok.1
    have dst := edge.dst d ok.2
    simp only [encoding,pair,X64.loadVRegInto,X64.storeFromIntoVReg]
    cases ha : p.locOf a <;> rw [ha] at src <;> try contradiction
    all_goals cases hd : p.locOf d <;> rw [hd] at dst <;> try contradiction
    all_goals simp only [loc,raw,fun i => (nums i).1]

private theorem scalarBytes (edge : Edge p xs ys) :
    view (X64.emitParallelMoves p p xs ys) =
      (scheduleParallelMoves p p xs ys false).flatMap (bytes p) := by
  have none : scheduleParallelMoves p p xs ys true = [] := by
    unfold scheduleParallelMoves
    rw [← MoveQueue.schedule_eq]
    unfold scheduleParallelMovesSpec
    have empty : (xs.zip ys).filterMap (fun z =>
        let d := p.locOf z.2
        if d.isSimd == true && d != .erased && p.locOf z.1 != d then
          some (some z.1,z.2) else none) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      rintro ⟨a,b⟩ mem
      have hb := edge.dst b (List.of_mem_zip mem).2
      dsimp only
      cases hd : p.locOf b <;> rw [hd] at hb <;> first | rfl | contradiction
    rw [empty]
    rfl
  let ms := scheduleParallelMoves p p xs ys false
  have shape : view (X64.emitParallelMoves p p xs ys) =
      ms.flatMap (fun m => view (encoding p m)) := by
    simp only [X64.emitParallelMoves,none,view,Encoding.view_append,Encoding.view_encode,
      List.flatMap_nil,List.append_nil,List.map_flatMap]
    congr 1
    funext m
    cases m <;> rfl
  rw [shape]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro m hm
  exact machine edge m (Cfg.Scheduler.schedule_operands p p xs ys false edge.arity edge.distinct m hm)

private theorem parallelTrace (edge : Edge p xs ys)
    (h : Stream p.numSpills s (view (X64.emitParallelMoves p p xs ys) ++ tail))
    : ∃ steps, Trace steps s fun t =>
      Next p.numSpills s t (view (X64.emitParallelMoves p p xs ys)).length tail ∧
      (∀ z ∈ xs.zip ys, read t (loc (p.locOf z.2)) = read s (loc (p.locOf z.1))) ∧
      (∀ l, fits p.numSpills l → l ∉ ys.map p.locOf → read t (loc l) = read s (loc l)) := by
  rw [scalarBytes edge] at h ⊢
  have inv : Inv p.numSpills (fileOf s) s := ⟨rfl,fun _ _ => rfl⟩
  have trace := many edge _ (Cfg.Scheduler.schedule_operands p p xs ys false edge.arity edge.distinct) inv h
  refine ⟨_,mono trace ?_⟩
  rintro t ⟨next,out⟩
  obtain ⟨writes,rest⟩ := Cfg.Scheduler.scheduleParallelMoves_correct p p xs ys false
    edge.arity edge.distinct (fileOf s)
  refine ⟨next,?_,fun l hl away => (out.live l hl).trans (rest l away)⟩
  rintro ⟨a,d⟩ mem
  have hd := edge.dst d (List.of_mem_zip mem).2
  have bank : (p.locOf d).isSimd = false ∧ p.locOf d ≠ .erased := by
    cases e : p.locOf d <;> rw [e] at hd <;> try contradiction
    all_goals exact ⟨rfl,by simp⟩
  exact (out.live _ hd).trans (writes (a,d) mem bank.1 bank.2)

/-- One whole emitted edge, with a suffix that is still executable at the
    continuation. Every destination gets its *original* input, including
    cycles through stack cells, and all other allocated values survive. -/
theorem parallel (edge : Edge p xs ys)
    (h : Stream p.numSpills s (view (X64.emitParallelMoves p p xs ys) ++ tail))
    {o : Oracle} (quiet : Quiet prof o) (k : Nat) :
    ∃ steps t j, ZellicX86.run prof o steps s k = (.running t,[],j) ∧
      Next p.numSpills s t (view (X64.emitParallelMoves p p xs ys)).length tail ∧
      (∀ z ∈ xs.zip ys, read t (loc (p.locOf z.2)) = read s (loc (p.locOf z.1))) ∧
      (∀ l, fits p.numSpills l → l ∉ ys.map p.locOf → read t (loc l) = read s (loc l)) := by
  obtain ⟨n,trace⟩ := parallelTrace edge h
  exact ⟨n,trace.run quiet k⟩

theorem parallelSteps (edge : Edge p xs ys)
    (h : Stream p.numSpills s (view (X64.emitParallelMoves p p xs ys) ++ tail))
    (o : Oracle) (k : Nat) :
    ∃ steps t j, runX64Steps prof o steps s k = some (t,j) ∧
      Next p.numSpills s t (view (X64.emitParallelMoves p p xs ys)).length tail ∧
      (∀ z ∈ xs.zip ys, read t (loc (p.locOf z.2)) = read s (loc (p.locOf z.1))) ∧
      (∀ l, fits p.numSpills l → l ∉ ys.map p.locOf → read t (loc l) = read s (loc l)) := by
  obtain ⟨n,trace⟩ := parallelTrace edge h
  exact ⟨n,trace.instructions o k⟩

end Sinter.Cert.IsaSimulation.X86Moves
