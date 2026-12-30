/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.NativeIsaSim
import Sinter.Cert.CfgScheduler

/-! Simultaneous substitution on an AArch64 scalar block edge. X14 holds
    the broken cycle. X13 can be overwritten by any spill-to-spill copy.
    Execution uses the actual code bytes and Arm.Exec.stepi. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Sinter.Cert.IsaSimulation

theorem arm_run (n : Nat) (s : ArmState) : run n s = runArm64Steps n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_plus, ih]; rfl

namespace ArmMoves
open Sinter.Ir Sinter.Backend Compositional Cfg.Scheduler

abbrev Val := BitVec 64
abbrev File := Storage Val

def reg (i : UInt8) := BitVec.ofNat 5 (Arm64.physGprOf i).toNat

def contents (s : ArmState) : RegLoc → Val
  | .physGpr i => r (.GPR (reg i)) s
  | .spill j => s.mem.read_bytes 8 (r (.GPR 29#5) s + BitVec.ofNat 64 (Arm64.spillByteOff j))
  | _ => 0

def file (s : ArmState) : File := ⟨contents s,r (.GPR 14#5) s⟩

structure Frame (p : AllocPlan) (fb : Nat) (init : ArmState) (pc : Nat) (s : ArmState) : Prop where
  ok : read_err s = .None
  pos : read_pc s = BitVec.ofNat 64 pc
  prog : s.program = init.program
  sp : r (.GPR 31#5) s = armStackTop - BitVec.ofNat 64 fb
  fp : Arm64.spills p = true → r (.GPR 29#5) s = armStackTop - BitVec.ofNat 64 fb
  lr : r (.GPR 30#5) s = r (.GPR 30#5) init
  reserved : ∀ j, j = 16#5 ∨ j = 18#5 ∨ j = 19#5 → r (.GPR j) s = r (.GPR j) init

structure Inv (p : AllocPlan) (fb : Nat) (init : ArmState) (pc : Nat) (f : File)
    (s : ArmState) : Prop extends Frame p fb init pc s where
  tmp : r (.GPR 14#5) s = f.tmp
  locs : ∀ v, p.locOf v ≠ .erased → locValArm64 p s v = some (f.file (p.locOf v))

variable {p : AllocPlan} {fb pc : Nat} {init s : ArmState} {f : File}

private theorem value (bound : ScalarLocs p fb) (v : VReg) (ne : p.locOf v ≠ .erased) :
    locValArm64 p s v = some (contents s (p.locOf v)) := by
  have b := bound v
  unfold locValArm64
  cases e : p.locOf v <;> rw [e] at b
  · simp [contents,reg,UInt8.lt_iff_toNat_lt,b]
  · contradiction
  · simp [contents,b.1]
  · contradiction
  · contradiction

private theorem phys (i : UInt8) :
    reg i ≠ 14#5 ∧ reg i ≠ 29#5 ∧ reg i ≠ 30#5 ∧ reg i ≠ 31#5 := by
  have h : ∀ i : Fin 256, let d := reg i.val.toUInt8
      d ≠ 14#5 ∧ d ≠ 29#5 ∧ d ≠ 30#5 ∧ d ≠ 31#5 := by decide +kernel
  simpa using h ⟨i.toNat, i.toBitVec.isLt⟩

theorem reserved_ne (i : UInt8) {j : BitVec 5} (h : j = 16 ∨ j = 18 ∨ j = 19) : j ≠ reg i := by
  have all : ∀ k : Fin 256, let q := reg k.val.toUInt8
      16#5 ≠ q ∧ 18#5 ≠ q ∧ 19#5 ≠ q := by decide +kernel
  have ns : 16#5 ≠ reg i ∧ 18#5 ≠ reg i ∧ 19#5 ≠ reg i := by
    simpa using all ⟨_,i.toBitVec.isLt⟩
  rcases h with rfl|rfl|rfl
  · exact ns.1
  · exact ns.2.1
  · exact ns.2.2

private theorem unique {i j : UInt8} (a : i.toNat < 16) (b : j.toNat < 16)
    (eq : reg i = reg j) : i = j := by
  have h : ∀ i j : Fin 16, reg i.val.toUInt8 = reg j.val.toUInt8 →
      i.val.toUInt8 = j.val.toUInt8 := by decide +kernel
  simpa using h ⟨_,a⟩ ⟨_,b⟩ (by simpa using eq)

private theorem off (bound : ScalarLocs p fb) (small : fb ≤ 4080) (v : VReg) :
    match p.locOf v with | .spill sl => Arm64.spillByteOff sl / 8 < 4096 | _ => True := by
  have h := bound v
  cases e : p.locOf v <;> try trivial
  rw [e] at h
  unfold Arm64.spillByteOff
  omega

private theorem store (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (inv : Inv p fb init pc f s) (src : Arm64.AReg) (d : VReg) (v : Val)
    (lt : src.toNat < 31) (hv : r (.GPR (BitVec.ofNat 5 src.toNat)) s = v)
    (bytes : ArmBytesAt s pc (Arm64.storeFromIntoVReg p src d).view) :
    Arm64Reach s fun t => Inv p fb init (pc + (Arm64.storeFromIntoVReg p src d).view.length)
      {f with file := fun l => if p.locOf d = l then v else f.file l} t := by
  apply (step_arm_storeFromIntoVReg p fb s pc src d lt small (bound d)
    inv.ok inv.pos inv.sp inv.fp bytes).mono
  rintro t ⟨ok,pos,pr,sp,fp,lr,regs,written,kept⟩
  refine ⟨⟨ok,pos,pr.trans inv.prog,sp.trans inv.sp,fun h => fp.trans (inv.fp h),
    lr.trans inv.lr,?_⟩,?_,?_⟩
  · intro j hj
    rw [regs]
    cases p.locOf d <;> try exact inv.reserved j hj
    rename_i i
    exact (ite_eq_right (reserved_ne i hj)).trans (inv.reserved j hj)
  · rw [regs]
    cases p.locOf d <;> try exact inv.tmp
    rename_i i
    dsimp only
    have ne := Ne.symm (phys i).1
    unfold reg at ne
    rw [ite_eq_right ne]
    exact inv.tmp
  · intro x nx
    dsimp only
    split
    next same =>
      have eq : locValArm64 p t x = locValArm64 p t d := by unfold locValArm64; rw [same]
      rw [eq,written (by rwa [same]),hv]
    next ne =>
      rw [kept x (Ne.symm ne),inv.locs x nx]
      have bx := bound x
      cases e : p.locOf x <;> rw [e] at bx <;> first | assumption | trivial

private theorem scratch (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (inv : Inv p fb init pc f s) (a : VReg) (readable : p.locOf a ≠ .erased)
    (dst : UInt8) (temp : dst = 13 ∨ dst = 14)
    (bytes : ArmBytesAt s pc (Arm64.loadVRegInto p a dst).view) :
    Arm64Reach s fun t =>
      Inv p fb init (pc + (Arm64.loadVRegInto p a dst).view.length)
        {f with tmp := if dst = 14 then f.file (p.locOf a) else f.tmp} t ∧
      r (.GPR (BitVec.ofNat 5 dst.toNat)) t = f.file (p.locOf a) := by
  apply (step_arm_loadVRegInto p s pc a dst _ (by rcases temp with rfl|rfl <;> decide)
    (inv.locs a readable) (off bound small a) inv.ok inv.pos bytes).mono
  rintro t ⟨ok,pos,pr,mem,regs⟩
  have keep (j) (ne : j ≠ BitVec.ofNat 5 dst.toNat) := (regs j).trans (ite_eq_right ne)
  refine ⟨⟨⟨ok,pos,pr.trans inv.prog,?_,?_,?_,?_⟩,?_,?_⟩,(regs _).trans (ite_eq_left rfl)⟩
  · exact (keep _ (by rcases temp with rfl|rfl <;> decide)).trans inv.sp
  · exact fun h => (keep _ (by rcases temp with rfl|rfl <;> decide)).trans (inv.fp h)
  · exact (keep _ (by rcases temp with rfl|rfl <;> decide)).trans inv.lr
  · intro j hj
    apply Eq.trans _ (inv.reserved j hj)
    exact keep j (by rcases temp with rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> decide)
  · rw [regs,inv.tmp]
    rcases temp with rfl|rfl <;> rfl
  · intro v ne
    exact (locValArm64_pres_of_scratch (scratch := dst) mem
      (by rcases temp with rfl|rfl <;> simp) keep).trans (inv.locs v ne)

private theorem toReg (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (inv : Inv p fb init pc f s) (a d : VReg) (readable : p.locOf a ≠ .erased)
    (i : UInt8) (dst : p.locOf d = .physGpr i)
    (bytes : ArmBytesAt s pc (Arm64.loadVRegInto p a (Arm64.physGprOf i)).view) :
    Arm64Reach s fun t =>
      Inv p fb init (pc + (Arm64.loadVRegInto p a (Arm64.physGprOf i)).view.length)
        (step p p f (.copy a d)) t := by
  have bi := bound d
  rw [dst] at bi
  apply (step_arm_loadVRegInto p s pc a _ _ (arm_physGprOf_lt_31 i)
    (inv.locs a readable) (off bound small a) inv.ok inv.pos bytes).mono
  rintro t ⟨ok,pos,pr,mem,regs⟩
  have keep (j) (ne : reg i ≠ j) := (regs j).trans (ite_eq_right (Ne.symm ne))
  obtain ⟨t14,t29,t30,t31⟩ := phys i
  refine ⟨⟨ok,pos,pr.trans inv.prog,(keep _ t31).trans inv.sp,
    fun h => (keep _ t29).trans (inv.fp h),(keep _ t30).trans inv.lr,
    fun j h => (keep _ (reserved_ne i h).symm).trans (inv.reserved j h)⟩,
    (keep _ t14).trans inv.tmp,?_⟩
  intro v ne
  have hv := inv.locs v ne
  rw [value bound v ne] at hv ⊢
  have eq := Option.some.inj hv
  have bv := bound v
  simp only [step,dst]
  cases e : p.locOf v <;> rw [e] at bv eq ne
  case physGpr j =>
    simp only [contents] at eq ⊢
    rw [regs,eq]
    have iff : reg j = reg i ↔ i = j :=
      ⟨fun h => unique bi bv h.symm,fun h => by rw [h]⟩
    simp only [← show reg i = BitVec.ofNat 5 (Arm64.physGprOf i).toNat from rfl, iff,RegLoc.physGpr.injEq]
  case spill j =>
    simp only [contents] at eq ⊢
    simp [keep _ t29,mem,eq]
  all_goals contradiction

/-- Byte projection of the scalar bank of emitParallelMoves. -/
def encoding (p : AllocPlan) : ParallelMove → Encoding
  | .save a => Arm64.loadVRegInto p a Arm64.x14
  | .restore d => Arm64.storeFromIntoVReg p Arm64.x14 d
  | .copy a d =>
    match p.locOf a, p.locOf d with
    | .physGpr i, _ => Arm64.storeFromIntoVReg p (Arm64.physGprOf i) d
    | _, .physGpr i => Arm64.loadVRegInto p a (Arm64.physGprOf i)
    | _, _ => Arm64.loadVRegInto p a Arm64.x13 ++ Arm64.storeFromIntoVReg p Arm64.x13 d

private theorem aligned (bound : ScalarLocs p fb) (m : ParallelMove) :
    (encoding p m).view.length % 4 = 0 := by
  cases m with
  | save a => exact arm_loadVRegInto_len4 p a _ (scalarLoc bound a)
  | restore d => exact arm_storeFromIntoVReg_len4 p _ d (scalarLoc bound d)
  | copy a d =>
    simp only [encoding]
    split
    · exact arm_storeFromIntoVReg_len4 p _ d (scalarLoc bound d)
    · exact arm_loadVRegInto_len4 p a _ (scalarLoc bound a)
    · rw [Encoding.view_append,List.length_append,Nat.add_mod,
        arm_loadVRegInto_len4 p a _ (scalarLoc bound a),
        arm_storeFromIntoVReg_len4 p _ d (scalarLoc bound d)]

private theorem one (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (inv : Inv p fb init pc f s) {xs ys : List VReg}
    (readable : ∀ a ∈ xs, p.locOf a ≠ .erased)
    (m : ParallelMove) (fromEdge : FromEdge xs ys m)
    (bytes : ArmBytesAt s pc (encoding p m).view) :
    Arm64Reach s fun t => Inv p fb init (pc + (encoding p m).view.length) (step p p f m) t := by
  cases m with
  | save a =>
    exact (scratch bound small inv a (readable _ fromEdge) Arm64.x14 (.inr rfl) bytes).mono
      (fun _ h => h.1)
  | restore d => exact store bound small inv Arm64.x14 d f.tmp (by decide) inv.tmp bytes
  | copy a d =>
    have read := readable _ fromEdge.1
    simp only [encoding] at bytes ⊢
    generalize ha : p.locOf a = la at bytes ⊢
    generalize hd : p.locOf d = ld at bytes ⊢
    have sa := scalarLoc bound a
    have sd := scalarLoc bound d
    rw [ha] at sa
    rw [hd] at sd
    cases la with
    | physGpr i =>
      have eq := inv.locs a read
      rw [value bound a read,ha] at eq
      exact store bound small inv (Arm64.physGprOf i) d _ (arm_physGprOf_lt_31 i)
        (by rw [ha]; exact Option.some.inj eq) bytes
    | erased => contradiction
    | spill j =>
      cases ld with
      | physGpr i => exact toReg bound small inv a d read i hd bytes
      | spill _ | erased =>
        dsimp only at bytes ⊢
        rw [Encoding.view_append] at bytes ⊢
        have al := arm_loadVRegInto_len4 p a Arm64.x13 (scalarLoc bound a)
        apply (scratch bound small inv a read Arm64.x13 (.inl rfl) (bytes.append_left al)).trans
        rintro t ⟨h,src⟩
        have post := store bound small h Arm64.x13 d _ (by decide) src
          ((bytes.append_right al).of_program_eq (h.prog.trans inv.prog.symm))
        rw [List.length_append,← Nat.add_assoc]
        exact post
      | _ => contradiction
    | _ => contradiction

private theorem many (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    {xs ys : List VReg} (readable : ∀ a ∈ xs, p.locOf a ≠ .erased)
    (ms : List ParallelMove) (valid : ∀ m ∈ ms, FromEdge xs ys m)
    (inv : Inv p fb init pc f s)
    (bytes : ArmBytesAt s pc (ms.encode (encoding p)).view) :
    Arm64Reach s fun t => Inv p fb init (pc + (ms.encode (encoding p)).view.length)
      (ms.foldl (step p p) f) t := by
  induction ms generalizing pc s f with
  | nil => exact Arm64Reach.refl inv
  | cons m ms ih =>
    change ArmBytesAt s pc (encoding p m ++ ms.encode (encoding p)).view at bytes
    rw [Encoding.view_append] at bytes
    have al := aligned bound m
    apply (one bound small inv readable m (valid _ (List.mem_cons_self ..)) (bytes.append_left al)).trans
    intro t h
    have run := ih (fun u hu => valid u (List.mem_cons_of_mem m hu)) h
      ((bytes.append_right al).of_program_eq (h.prog.trans inv.prog.symm))
    simpa only [Encoding.view_encode,List.flatMap_cons,List.length_append,List.foldl_cons,
      Nat.add_assoc] using run

private theorem scalarBytes (bound : ScalarLocs p fb) (xs ys : List VReg) :
    (Arm64.emitParallelMoves p p xs ys).view =
      ((scheduleParallelMoves p p xs ys false).encode (encoding p)).view := by
  have none : scheduleParallelMoves p p xs ys true = [] := by
    unfold scheduleParallelMoves
    rw [← MoveQueue.schedule_eq]
    unfold scheduleParallelMovesSpec
    have skip (y : VReg) : (p.locOf y).isSimd = false := by
      have hy := scalarLoc bound y
      cases e : p.locOf y <;> rw [e] at hy <;> first | rfl | contradiction
    simp only [skip]
    have empty : (xs.zip ys).filterMap (fun _ => (none : Option (Option VReg × VReg))) = [] := by
      exact List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp [empty,scheduleParallelMovesSpec.loop]
  unfold Arm64.emitParallelMoves
  simp only [none,Encoding.view_append,Encoding.view_encode,List.flatMap_nil,List.append_nil]
  congr 1
  funext m
  cases m <;> rfl

theorem moves_aligned (bound : ScalarLocs p fb) (xs ys : List VReg) :
    (Arm64.emitParallelMoves p p xs ys).view.length % 4 = 0 := by
  rw [scalarBytes bound,Encoding.view_encode]
  induction scheduleParallelMoves p p xs ys false with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,List.length_append,Nat.add_mod,aligned bound,ih]

/-- Execute an arbitrary scalar edge. X14 is initially unconstrained.
    All reads, including reads from overwritten spill slots, observe the
    pre-edge file. The result includes the continuation PC and frame. -/
theorem parallel (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (xs ys : List VReg) (arity : xs.length = ys.length)
    (distinct : (ys.map p.locOf).Nodup)
    (readable : ∀ a ∈ xs, p.locOf a ≠ .erased)
    (frame : Frame p fb s pc s)
    (bytes : ArmBytesAt s pc (Arm64.emitParallelMoves p p xs ys).view) :
    ∃ n, let t := _root_.run n s
      Frame p fb s (pc + (Arm64.emitParallelMoves p p xs ys).view.length) t ∧
      (∀ pair ∈ xs.zip ys, p.locOf pair.2 ≠ .erased →
        locValArm64 p t pair.2 = locValArm64 p s pair.1) ∧
      (∀ v, p.locOf v ∉ ys.map p.locOf → locValArm64 p t v = locValArm64 p s v) := by
  rw [scalarBytes bound] at bytes ⊢
  have inv : Inv p fb s pc (file s) s := ⟨frame,rfl,fun v ne => value bound v ne⟩
  obtain ⟨n,h⟩ := many bound small readable _ (schedule_operands p p xs ys false arity distinct) inv bytes
  obtain ⟨writes,rest⟩ := scheduleParallelMoves_correct p p xs ys false arity distinct (file s)
  refine ⟨n,?_⟩
  rw [arm_run]
  · refine ⟨h.toFrame,?_,?_⟩
    · rintro ⟨a,d⟩ mem ne
      have bank : (p.locOf d).isSimd = false := by
        have hd := scalarLoc bound d
        cases e : p.locOf d <;> rw [e] at hd <;> first | rfl | contradiction
      rw [h.locs d ne,inv.locs a (readable a (List.of_mem_zip mem).1)]
      exact congrArg some (writes (a,d) mem bank ne)
    · intro v away
      by_cases dead : p.locOf v = .erased
      · simp [locValArm64,dead]
      · rw [h.locs v dead,inv.locs v dead,rest _ away]

end ArmMoves
end Sinter.Cert.IsaSimulation
