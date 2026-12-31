/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Steps

/-! Stack and mapping invariants for monitored SysV execution. Depth is
measured in words including the caller's return address. The reservation
is independent of the monitor budget, which is applied to every prefix. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
namespace Sinter.Assurance.Native.Loader
open Sinter.Ir Sinter.Cert ZellicX86 Cfg.X Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

variable {L : Layout} {s t : State} {pc q v : Addr} {g f : Gprs} {xs : List Addr}

/-- Access to a page does not imply canonicality of a linear address.
Only the addresses used by stack instructions have to be canonical. -/
def Canonical (L : Layout) :=
  ∀ a : Addr, L.stack.start ≤ a.toNat → a.toNat < L.sp.toNat + 8 →
    a.canonical profile.feat.la57 = true

def top (L : Layout) (n : Nat) : Addr := L.sp + 8 - BitVec.ofNat 64 (8*n)

theorem top_succ (L : Layout) (n : Nat) : top L (n+1) = top L n - 8 := by
  rw [top,top,Nat.mul_succ,BitVec.ofNat_add,BitVec.sub_sub]
  rfl

theorem top_one (L : Layout) : top L 1 = L.sp := BitVec.add_sub_cancel _ _

theorem top_nat (h : L.Placed) {n : Nat} (lo : 0 < n) (fit : 8*n ≤ L.reserve+8) :
    (top L n).toNat + 8*n = L.sp.toNat + 8 := by
  have bound : L.reserve ≤ L.sp.toNat := h.2.1
  have limit := L.sp.isLt
  cases n with
  | zero => contradiction
  | succ n =>
    have eq : (BitVec.ofNat 64 (8*n)).toNat = 8*n :=
      Nat.mod_eq_of_lt (by omega)
    have le : BitVec.ofNat 64 (8*n) ≤ L.sp := by rw [BitVec.le_def,eq]; omega
    rw [top,Nat.mul_succ,Nat.add_comm (8*n),BitVec.ofNat_add,← BitVec.sub_sub,
      show L.sp + 8 - BitVec.ofNat 64 8 = L.sp from BitVec.add_sub_cancel _ _,
      BitVec.toNat_sub_of_le le,eq]
    omega

theorem top_byte (h : L.Placed) {n i : Nat} (lo : 0 < n) (fit : 8*n ≤ L.reserve+8) (lt : i < 8) :
    ((top L n).add i).toNat + 8*n = L.sp.toNat + 8 + i := by
  have bound := (L.separated h).window.1
  have reserved : L.reserve ≤ L.sp.toNat := h.2.1
  simp only [Layout.stack] at bound
  have eq := top_nat h lo fit
  rw [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

def Slots (L : Layout) (mem : ZellicX86.Memory) : List Addr → Prop
  | [] => True
  | x :: rest => word mem (top L (rest.length+1)) = x ∧ Slots L mem rest

theorem Slots.below {mem : ZellicX86.Memory} {n : Nat}
    (slots : Slots L mem xs) (h : L.Placed) (priv : Private mem)
    (lt : xs.length < n) (fit : 8*n ≤ L.reserve+8) :
    Slots L (writeBytes mem (top L n) (toBytesLE v 8)) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at lt
    refine ⟨?_,ih slots.2 (by omega)⟩
    rw [readOther priv _ v]
    · exact slots.1
    intro i hi j hj same
    have a := top_byte h (Nat.succ_pos xs.length) (by omega) hi
    have b := top_byte h (by omega) fit hj
    rw [same] at a
    omega

structure World (L : Layout) (s : State) : Prop where
  placed : L.Placed
  canonical : Canonical L
  tf : s.cpu.rflags.tf = false
  ac : s.cpu.rflags.ac = false
  sh : s.thread.shstk = none
  pk : s.cpu.pkru = 0
  pages : Stable L.memory s.proc.mm.mem
  text : ImageAt (XRead s) xBase L.code
  data : Contents (XRead s) L.vs

theorem World.next (h : World L s) (post : StateAt s t pc g) : World L t := by
  refine ⟨h.placed,h.canonical,post.tf_false,post.ac_eq.trans h.ac,by rw [post.thread_eq,h.sh],
    post.pkru_eq.trans h.pk,?_,?_,?_⟩
  · rw [post.proc_eq]; exact h.pages
  · unfold XRead; rw [post.proc_eq]; exact h.text
  · unfold XRead; rw [post.proc_eq]; exact h.data

theorem World.access (h : World L s) {n : Nat} (lo : 0 < n) (fit : 8*n ≤ L.reserve+8)
    {kind : Access} (data : kind = .read ∨ kind = .write) : X.Accessible s (top L n) kind := by
  intro i hi
  have byte := top_byte h.placed lo fit hi
  have low : L.stack.start ≤ ((top L n).add i).toNat := by simp only [Layout.stack]; omega
  refine ⟨h.canonical _ low (by omega),?_⟩
  rw [h.pk,h.pages.check L.privatePages]
  rcases data with rfl | rfl
  · exact L.readable _
  · apply L.writable low
    simp only [Layout.stack]
    omega

private theorem keep_image {mem : ZellicX86.Memory} {n : Nat} {origin : Nat} {img : ByteArray}
    (h : L.Placed) (priv : Private mem) (lo : 1 < n) (fit : 8*n ≤ L.reserve+8)
    (limit : origin + img.size ≤ 2^64) (sep : (Placement.Span.mk origin img.size).apart L.stack)
    (contents : ImageAt mem.readByte origin img) :
    ImageAt (writeBytes mem (top L n) (toBytesLE v 8)).readByte origin img := by
  intro i b atI
  have lt := (getElem?_eq_some_iff.mp atI).choose
  rw [untouched priv,contents i b atI]
  intro j hj eq
  simp only [ZellicX86.toBytesLE,List.length_map,List.length_range] at hj
  have addr := top_byte h (by omega) fit hj
  rw [← eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at addr
  simp only [Placement.Span.apart,Layout.stack] at sep
  omega

theorem World.pushed (h : World L s) (post : X64Stack.Pushed s t q v)
    {n : Nat} (lo : 1 < n) (fit : 8*n ≤ L.reserve+8)
    (eq : s.cpu.gpr.rsp - 8 = top L n) (iso : LogicalRelation.Isolated L.vs) : World L t := by
  have sep := L.separated h.placed
  refine ⟨h.placed,h.canonical,post.tf,post.ac,by rw [post.thread,h.sh],post.pk.trans h.pk,?_,?_,?_⟩
  · rw [post.mem]
    have st := stable h.pages.priv (s.cpu.gpr.rsp - 8) (toBytesLE v 8)
    exact ⟨st.priv,st.map.trans h.pages.map⟩
  · unfold XRead
    rw [post.mem,eq]
    exact keep_image h.placed h.pages.priv lo fit sep.code.1 sep.codeStack h.text
  · intro i a got
    unfold XRead
    rw [post.mem,eq]
    have apart := sep.window.2 i a got
    exact keep_image h.placed h.pages.priv lo fit (iso i a got).2.1
      (by unfold Placement.Span.apart at apart ⊢; omega) (h.data i a got)

/-- A local byte check at the real virtual address. The image can span
any number of pages and need not start at the selected function. -/
def bytes (code : ByteArray) (pc : Addr) (bs : List Byte) : Bool :=
  (List.range bs.length).all fun i =>
    let a := pc.add i
    a.canonical profile.feat.la57 && decide (xBase ≤ a.toNat) &&
      decide ((code[a.toNat - xBase]?).map UInt8.toBitVec = bs[i]?)

theorem World.fetch (h : World L s) (pos : s.cpu.rip = pc) {bs : List Byte}
    (code : bytes L.code pc bs = true) : BytesAt profile.feat s s.cpu.rip bs := by
  intro i hi
  have got := List.all_eq_true.mp code i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.getElem?_eq_getElem hi] at got
  obtain ⟨⟨can,low⟩,read⟩ := got
  obtain ⟨b,atB,eq⟩ := Option.map_eq_some_iff.mp read
  have bound := (getElem?_eq_some_iff.mp atB).choose
  rw [pos,h.pk,h.pages.check L.privatePages]
  refine ⟨can,by rw [L.fetch low (by omega)]; rfl,?_⟩
  have hit := h.text _ _ atB
  rw [Nat.add_sub_cancel' low,BitVec.ofNat_toNat,BitVec.setWidth_eq] at hit
  exact hit.trans eq

structure Live (L : Layout) (s : State) (pc : Addr) (g : Gprs) (xs : List Addr) : Prop where
  world : World L s
  rip : s.cpu.rip = pc
  regs : s.cpu.gpr = g
  sp : g.rsp = top L xs.length
  bound : 8*xs.length ≤ L.reserve+8
  stack : Slots L s.proc.mm.mem xs

namespace Live

theorem start (h : L.Placed) (m : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (can : Canonical L) :
    Live L L.state (BitVec.ofNat 64 (xBase+L.entry)) L.state.cpu.gpr [0x100] :=
  ⟨⟨h,can,rfl,rfl,rfl,rfl,⟨L.privatePages,rfl⟩,L.text h m,L.contents h iso⟩,
    rfl,rfl,(top_one L).symm,by simp,by rw [Slots,List.length_nil,top_one]; exact ⟨L.returnWord h,trivial⟩⟩

theorem next (h : Live L s pc g xs) (post : StateAt s t q f) (sp : f.rsp = g.rsp) :
    Live L t q f xs :=
  ⟨h.world.next post,post.rip_eq,post.gprs_eq,sp.trans h.sp,h.bound,by rw [post.proc_eq]; exact h.stack⟩

theorem room (h : Live L s pc g xs) (nonempty : 0 < xs.length)
    (fit : 8*xs.length ≤ L.reserve) :
    8 ≤ s.cpu.gpr.rsp.toNat ∧ s.cpu.gpr.rsp ≤ L.sp ∧
    X.Accessible s (s.cpu.gpr.rsp - 8) .write := by
  have eq := top_nat h.world.placed nonempty h.bound
  have bound : L.reserve ≤ L.sp.toNat := h.world.placed.2.1
  rw [h.regs,h.sp,BitVec.le_def,← top_succ]
  exact ⟨by omega,by omega,h.world.access (by omega) (by omega) (.inr rfl)⟩

private theorem savedWord {mem : ZellicX86.Memory} {a : Addr}
    (priv : Private mem) (mapped : ∀ p, (mem.map p).isSome) (fit : a.toNat + 8 ≤ 2^64) :
    word (writeBytes mem a (toBytesLE v 8)) a = v := by
  suffices readBytes (writeBytes mem a (toBytesLE v 8)) a 8 = toBytesLE v 8 by
    rw [word,this]; exact Scalar.packedX_eq v
  apply List.ext_getElem
  · simp [readBytes,byteAddrs,ZellicX86.toBytesLE]
  intro i hi hi'
  simp only [readBytes,byteAddrs,List.getElem_map,List.getElem_range]
  exact written priv _ _ _ hi' (by simpa [ZellicX86.toBytesLE] using fit) (mapped _)

theorem push (h : Live L s pc g xs) (nonempty : 0 < xs.length) (fit : 8*xs.length ≤ L.reserve)
    (post : X64Stack.Pushed s t q v) (iso : LogicalRelation.Isolated L.vs) :
    Live L t q (g.set rsp (g.rsp-8)) (v::xs) := by
  have eq : s.cpu.gpr.rsp - 8 = top L (xs.length+1) := by rw [h.regs,h.sp,top_succ]
  have bound : 8*(xs.length+1) ≤ L.reserve+8 := by omega
  refine ⟨h.world.pushed post (by omega) bound eq iso,post.rip,by rw [post.regs,h.regs],
    ?_,bound,?_⟩
  · rw [List.length_cons,top_succ,← h.sp]; rfl
  rw [post.mem,eq]
  have index := top_nat h.world.placed (by omega) bound
  have max := L.sp.isLt
  exact ⟨savedWord h.world.pages.priv (by intro p; rw [h.world.pages.map]; rfl) (by omega),
    h.stack.below h.world.placed h.world.pages.priv (by omega) bound⟩

theorem read (h : Live L s pc g (v::xs)) :
    X.Accessible s s.cpu.gpr.rsp .read ∧ word s.proc.mm.mem s.cpu.gpr.rsp = v := by
  rw [h.regs,h.sp]
  exact ⟨h.world.access (by simp) h.bound (.inl rfl),h.stack.1⟩

theorem pop (h : Live L s pc g (v::xs)) (post : StateAt s t q f) (sp : f.rsp = g.rsp+8) :
    Live L t q f xs := by
  have b := h.bound
  rw [List.length_cons] at b
  refine ⟨h.world.next post,post.rip_eq,post.gprs_eq,?_,by omega,by rw [post.proc_eq]; exact h.stack.2⟩
  rw [sp,h.sp,List.length_cons,top_succ,BitVec.sub_add_cancel]

end Live
end Sinter.Assurance.Native.Loader
