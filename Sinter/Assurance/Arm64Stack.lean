/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Run

/-! Linked calls in the emitted recursive count procedure. Its allocator
    picks no callee-saved data registers and no spills. The two occupied
    words are the saved link at +8 and the saved table pointer at +16. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Cert Sinter.Backend Sinter.Cert.Compositional
open Examples

def Above (base : Nat) (s t : ArmState) :=
  ∀ a : BitVec 64, base ≤ a.toNat → a.toNat + 8 ≤ 2^64 →
    t.mem.read_bytes 8 a = s.mem.read_bytes 8 a

abbrev addr (b off : Nat) := BitVec.ofNat 64 b + BitVec.ofNat 64 off

theorem addr_eq {b off : Nat} (lim : b + off < 2^64) : (addr b off).toNat = b+off := by
  rw [addr,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim]

/-- The lowered link chain for count. The SSA frames all resume at its
    increment instruction, with a single live-in, the return value.
    X29 is never used or changed. The outer link belongs to the host. -/
def ArmStackFramesInv (s : ArmState) (base : Nat) : List CallFrame → Prop
  | [] => base = armStackTop.toNat
  | fr :: tail =>
    fr.callerFunc = 1 ∧ fr.callerBlk = 1 ∧ fr.resumePc = 3 ∧ fr.retDst = 4 ∧
    base + 64 ≤ 2^64 ∧ base % 16 = 0 ∧
    s.mem.read_bytes 8 (addr base 8) = (if tail.isEmpty then 0x100 else 60) ∧
    s.mem.read_bytes 8 (addr base 16) = 0 ∧ ArmStackFramesInv s (base + 64) tail

theorem ArmStackFramesInv.keep {s t : ArmState} {fs : List CallFrame} {base : Nat}
    (h : ArmStackFramesInv s base fs) (mem : Above base s t) :
    ArmStackFramesInv t base fs := by
  induction fs generalizing base with
  | nil => exact h
  | cons f fs ih =>
    obtain ⟨a,b,c,d,lim,al,lr,tb,tail⟩ := h
    have at8 := addr_eq (show base + 8 < 2^64 by omega)
    have at16 := addr_eq (show base + 16 < 2^64 by omega)
    exact ⟨a,b,c,d,lim,al,(mem _ (by rw [at8]; omega) (by rw [at8]; omega)).trans lr,
      (mem _ (by rw [at16]; omega) (by rw [at16]; omega)).trans tb,
      ih tail (fun a lo hi => mem a (by omega) hi)⟩

namespace Recursive

structure Saved (b : Nat) (s t : ArmState) : Prop where
  link : t.mem.read_bytes 8 (addr b 8) = G s 30
  table : t.mem.read_bytes 8 (addr b 16) = G s 19
  older : Above (b+64) s t

variable {b : Nat} {s t u : ArmState}

theorem save_pair (lim : b + 64 < 2^64)
    (mem : t.mem = (s.mem.write_bytes 8 (addr b 8) (G s 30)).write_bytes 8 (addr b 16) (G s 19)) :
    Saved b s t := by
  have x := addr_eq (show b + 8 < 2^64 by omega)
  have y := addr_eq (show b + 16 < 2^64 by omega)
  have use8 : (addr b 8).toNat + 8 ≤ 2^64 := by omega
  have use16 : (addr b 16).toNat + 8 ≤ 2^64 := by omega
  constructor
  · rw [mem,mem_read_write_disjoint _ 8 8 _ _ _ (by decide) (by decide) use16 use8 (by omega)]
    exact mem_read8_write8_same _ _ _ use8
  · rw [mem]
    exact mem_read8_write8_same _ _ _ use16
  · intro a lo hi
    rw [mem,mem_read_write_disjoint _ 8 8 _ _ _ (by decide) (by decide) use16 hi (by omega),
      mem_read_write_disjoint _ 8 8 _ _ _ (by decide) (by decide) use8 hi (by omega)]

theorem Saved.keep (lim : b + 64 < 2^64) (h : Saved b s t) (same : Above b t u) :
    Saved b s u := by
  have x := addr_eq (show b + 8 < 2^64 by omega)
  have y := addr_eq (show b + 16 < 2^64 by omega)
  exact ⟨(same _ (by rw [x]; omega) (by rw [x]; omega)).trans h.link,
    (same _ (by rw [y]; omega) (by rw [y]; omega)).trans h.table,
    fun a lo hi => (same a (by omega) hi).trans (h.older a lo hi)⟩

structure Pushed (b : Nat) (s t : ArmState) : Prop extends Saved b s t where
  ready : At count 44 t
  sp : G t 31 = BitVec.ofNat 64 b
  arg : G t 1 = G s 1
  platform : G t 18 = G s 18
  fp : G t 29 = G s 29

theorem push (h : At count 28 s) (lim : b+64 < 2^64) (al : b % 16 = 0)
    (sp : G s 31 = BitVec.ofNat 64 (b+64)) :
    Arm64Reach s (Pushed b s) := by
  obtain ⟨a,ma,ga⟩ := h.adjust true 64 (by decide) (by static_word)
  have sa : G (stepi s) 31 = BitVec.ofNat 64 b := by
    rw [ga,ite_eq_left rfl,sp,BitVec.ofNat_add,ite_eq_left rfl,BitVec.add_sub_cancel]
  obtain ⟨c,mc,gc⟩ := a.save 30 8 (by decide) (by decide) (by decide)
    (aligned (by omega) al sa) (by static_word)
  obtain ⟨d,md,gd⟩ := c.save 19 16 (by decide) (by decide) (by decide)
    (aligned (by omega) al ((gc _).trans sa)) (by static_word)
  obtain ⟨e,me,ge⟩ := d.mov190 (by static_word)
  apply advance
  apply advance
  apply advance
  apply Arm64Reach.one
  refine ⟨save_pair lim ?_,e,?_,?_,?_,?_⟩
  · rw [me,md,mc,ma,gc,sa,gc,ga,ga]
    rfl
  · rw [ge,ite_eq_right (by decide : (31 : BitVec 5) ≠ 19),gd,gc,sa]
  all_goals simp [ge,gd,gc,ga]


structure Exit (sp : Nat) (rv : BitVec 64) (s t : ArmState) : Prop where
  ok : read_err t = .None
  pos : read_pc t = G s 30
  prog : t.program = Scalar.armImage (code count)
  result : G t 0 = rv
  stack : G t 31 = BitVec.ofNat 64 sp
  platform : G t 18 = G s 18
  table : G t 19 = G s 19
  fp : G t 29 = G s 29
  older : Above sp s t

theorem pop {pc : Nat} (site : pc = 68 ∨ pc = 88) (h : At count pc t)
    (lim : b+64 < 2^64) (al : b % 16 = 0) (sp : G t 31 = BitVec.ofNat 64 b)
    (platform : G t 18 = G s 18) (fp : G t 29 = G s 29) (saved : Saved b s t) :
    Arm64Reach t (Exit (b+64) (G t 1) s) := by
  obtain ⟨a,ma,ga⟩ := h.mov01 (by rcases site with rfl|rfl <;> static_word)
  have sa : G (stepi t) 31 = BitVec.ofNat 64 b := by
    rw [ga,ite_eq_right (by decide : (31 : BitVec 5) ≠ 0),sp]
  obtain ⟨c,mc,gc⟩ := a.restore 30 8 (by decide) (by decide) (by decide)
    (aligned (by omega) al sa) (by rcases site with rfl|rfl <;> static_word)
  have sc : G (stepi (stepi t)) 31 = BitVec.ofNat 64 b := by
    rw [gc,ite_eq_right (by decide : (31 : BitVec 5) ≠ BitVec.ofNat 5 (30 : UInt8).toNat),sa]
  obtain ⟨d,md,gd⟩ := c.restore 19 16 (by decide) (by decide) (by decide)
    (aligned (by omega) al sc) (by rcases site with rfl|rfl <;> static_word)
  obtain ⟨e,me,ge⟩ := d.adjust false 64 (by decide) (by rcases site with rfl|rfl <;> static_word)
  obtain ⟨ok,pos,pr,mf,gf⟩ := e.ret (by rcases site with rfl|rfl <;> static_word)
  apply advance
  apply advance
  apply advance
  apply advance
  apply Arm64Reach.one
  refine ⟨ok,?_,pr,?_,?_,?_,?_,?_,?_⟩
  · simp [pos,ge,gd,gc,ga,ma]
    exact (show t.mem.read_bytes 8 (G t 31 + 8) = G s 30 by rw [sp]; exact saved.link)
  · simp [gf,ge,gd,gc,ga]
  · simp [gf,ge,gd,gc,ga,BitVec.ofNat_add,show G t 31#5 = _ from sp]
  · simp [gf,ge,gd,gc,ga]; exact platform
  · simp [gf,ge,gd,gc,ga,mc,ma]
    exact (show t.mem.read_bytes 8 (G t 31 + 16) = G s 19 by rw [sp]; exact saved.table)
  · simp [gf,ge,gd,gc,ga]; exact fp
  · intro a lo hi
    rw [mf,me,md,mc,ma]
    exact saved.older _ lo hi


/-- The BL at byte 56 enters the same procedure at byte 28. -/
theorem descend (h : At count 48 t) :
    Arm64Reach t fun v =>
      At count 28 v ∧ G v 30 = 60 ∧ G v 1 = G t 1 - 1 ∧
      G v 31 = G t 31 ∧ G v 18 = G t 18 ∧ G v 29 = G t 29 ∧ v.mem = t.mem := by
  obtain ⟨a,ma,ga⟩ := h.dec1 (by static_word)
  obtain ⟨c,mc,gc⟩ := a.mov019 (by static_word)
  obtain ⟨d,md,gd⟩ := c.jump true 28 (by static_word) (by decide) (by decide) (by decide)
  apply advance
  apply advance
  apply Arm64Reach.one
  refine ⟨d,?_⟩
  simp [gd,gc,ga,md,mc,ma]

/-- The caller first takes the returned X0, then increments it. -/
theorem resume (h : At count 60 t) :
    Arm64Reach t fun v =>
      At count 68 v ∧ G v 1 = G t 0 + 1 ∧ G v 31 = G t 31 ∧
      G v 18 = G t 18 ∧ G v 29 = G t 29 ∧ v.mem = t.mem := by
  obtain ⟨a,ma,ga⟩ := h.mov10 (by static_word)
  obtain ⟨c,mc,gc⟩ := a.inc1 (by static_word)
  apply advance
  apply Arm64Reach.one
  refine ⟨c,?_⟩
  simp [gc,ga,mc,ma]

theorem call (n sp : Nat) (h : At count 28 s) (lim : sp < 2^64)
    (al : sp % 16 = 0) (room : 64 * (n+1) ≤ sp)
    (base : G s 31 = BitVec.ofNat 64 sp) (arg : G s 1 = BitVec.ofNat 64 n) :
    Arm64Reach s (Exit sp (BitVec.ofNat 64 n) s) := by
  induction n generalizing sp s with
  | zero =>
    obtain ⟨b,rfl⟩ : ∃ b, sp = b+64 := ⟨sp-64,by omega⟩
    apply (push h lim (by omega) base).trans
    intro t frame
    obtain ⟨a,ma,ga⟩ := frame.ready.cbz1 88 (by static_word) (by decide) (by decide) (by decide)
    rw [ite_eq_left (show G t 1 = 0 from frame.arg.trans arg)] at a
    apply advance
    have saved := frame.toSaved.keep lim (u := stepi t) (fun q _ _ => by rw [ma])
    have done := pop (.inr rfl) a lim (by omega) ((ga _).trans frame.sp)
      ((ga _).trans frame.platform) ((ga _).trans frame.fp) saved
    rw [ga,frame.arg,arg] at done
    exact done
  | succ n ih =>
    obtain ⟨b,rfl⟩ : ∃ b, sp = b+64 := ⟨sp-64,by omega⟩
    apply (push h lim (by omega) base).trans
    intro t frame
    obtain ⟨a,ma,ga⟩ := frame.ready.cbz1 88 (by static_word) (by decide) (by decide) (by decide)
    have nz : G t 1 ≠ 0 := by
      rw [frame.arg,arg,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      simp
    rw [ite_eq_right nz] at a
    apply advance
    apply (descend a).trans
    rintro v ⟨ready,link,x,spv,pv,fv,mv⟩
    have next : G v 1 = BitVec.ofNat 64 n := by
      rw [x,ga,frame.arg,arg,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have vbase := spv.trans ((ga _).trans frame.sp)
    apply (ih b ready (by omega) (by omega) (by omega) vbase next).trans
    intro w child
    have cont : At count 60 w := ⟨child.ok,child.pos.trans link,child.prog⟩
    apply (resume cont).trans
    rintro z ⟨rz,xz,spz,pz,fz,mz⟩
    have saved : Saved b s z := frame.toSaved.keep lim (by
      intro q lo hi
      rw [mz,child.older _ lo hi,mv,ma])
    have platform := pz.trans (child.platform.trans (pv.trans ((ga _).trans frame.platform)))
    have fp := fz.trans (child.fp.trans (fv.trans ((ga _).trans frame.fp)))
    have done := pop (.inl rfl) rz lim (by omega) (spz.trans child.stack) platform fp saved
    rw [xz,child.result] at done
    rw [BitVec.ofNat_add (x := n)]
    exact done

/-- Interior calls preserve all previously suspended frames. -/
theorem nested {fs : List CallFrame} (n sp : Nat) (inv : ArmStackFramesInv s sp fs)
    (h : At count 28 s) (lim : sp < 2^64) (al : sp % 16 = 0)
    (room : 64 * (n+1) ≤ sp)
    (base : G s 31 = BitVec.ofNat 64 sp) (arg : G s 1 = BitVec.ofNat 64 n) :
    Arm64Reach s fun t => Exit sp (BitVec.ofNat 64 n) s t ∧ ArmStackFramesInv t sp fs :=
  (call n sp h lim al room base arg).mono fun _ e => ⟨e,inv.keep e.older⟩

end Recursive

namespace Examples

theorem count_arm (x : UInt64) (room : x.toNat < 2048)
    (w : Arm64.Arm64ModWitness) (ar : Array ArenaView)
    (zero : w.funcs[count.entryFunc.toNat]!.entryOff = 0) :
    ∃ n, let t := run n (armModuleCallEntry count (code count) w [x] ar)
      Returned x t ∧ G t 18 = G (armModuleCallEntry count (code count) w [x] ar) 18 := by
  obtain ⟨start,arg,lr,base,res⟩ := relay_step count (.inr rfl) x w ar zero
  obtain ⟨n,out,_⟩ := Recursive.nested (fs := []) x.toNat 131072 rfl start
    (by decide) (by decide) (by omega) base arg
  refine ⟨7+n,?_⟩
  dsimp only
  rw [run_plus,IsaSimulation.arm_run n]
  refine ⟨⟨out.ok,?_,out.pos.trans lr,?_⟩,out.platform.trans res⟩
  · simpa [read_gpr,G,← input_eq] using out.result
  · simpa [read_gpr,G,armStackTop] using out.stack

end Examples
end Sinter.Assurance
