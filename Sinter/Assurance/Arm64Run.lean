/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Control
import Sinter.Assurance.Arm64Examples
import Sinter.Cert.CfgArm
import Sinter.Cert.ModuleEntry

/-! Symbolic execution rules at static offsets in a concrete text image.
    PCs, displacements and register numbers are static. Inputs, memory,
    link addresses and the number of loop iterations remain symbolic. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Cert Sinter.Backend Sinter.Cert.Compositional
open Sinter.Cert.Cfg.A

abbrev G (s : ArmState) (j : BitVec 5) : BitVec 64 := r (.GPR j) s

structure At (m : SinterModule) (pc : Nat) (s : ArmState) : Prop where
  ok : read_err s = .None
  pos : read_pc s = BitVec.ofNat 64 pc
  prog : s.program = Scalar.armImage (Examples.code m)

def WordAt (m : SinterModule) (pc : Nat) (w : UInt32) :=
  (Scalar.armImage (Examples.code m)).find? (BitVec.ofNat 64 pc) = some w.toBitVec

theorem count_image : Scalar.armImage (Examples.code Examples.count) =
    [(0, 0xd10103ff), (4, 0xf9000bf3), (8, 0xaa0003f3), (12, 0xaa1303e0),
     (16, 0xf9400bf3), (20, 0x910103ff), (24, 0x14000001), (28, 0xd10103ff),
     (32, 0xf90007fe), (36, 0xf9000bf3), (40, 0xaa0003f3), (44, 0xb4000161),
     (48, 0xd1000421), (52, 0xaa1303e0), (56, 0x97fffff9), (60, 0xaa0003e1),
     (64, 0x91000421), (68, 0xaa0103e0), (72, 0xf94007fe), (76, 0xf9400bf3),
     (80, 0x910103ff), (84, 0xd65f03c0), (88, 0xaa0103e0), (92, 0xf94007fe),
     (96, 0xf9400bf3), (100, 0x910103ff), (104, 0xd65f03c0)] := by
  decide +kernel

theorem loop_image : Scalar.armImage (Examples.code Examples.loop) =
    [(0, 0xd10103ff), (4, 0xf9000bf3), (8, 0xaa0003f3), (12, 0xaa1303e0),
     (16, 0xf9400bf3), (20, 0x910103ff), (24, 0x14000001), (28, 0xb4000061),
     (32, 0xd1000421), (36, 0x17fffffe), (40, 0xaa0103e0), (44, 0xd65f03c0)] := by
  decide +kernel

scoped macro "static_word" : tactic =>
  `(tactic| (unfold WordAt; (first | rw [count_image] | rw [loop_image]); decide +kernel))

variable {m : SinterModule} {s : ArmState} {pc : Nat}

theorem At.fetch (h : At m pc s) {w : UInt32} (hw : WordAt m pc w) :
    fetch_inst (BitVec.ofNat 64 pc) s = some w.toBitVec := by
  unfold fetch_inst
  rw [h.prog]
  exact hw

theorem At.data (h : At m pc s) (w : UInt32) (d : ZellicX86.Reg) (i : Data)
    (hw : WordAt m pc w) (dec : decode_raw_inst w.toBitVec = some (i.inst d)) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = name d then i.value s else G s j := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ h.ok h.pos (h.fetch hw) dec]
  obtain ⟨ok,pos,pr,mem,g⟩ := i.run s d
  exact ⟨⟨ok.trans h.ok,by rw [pos,h.pos,BitVec.ofNat_add]; rfl,pr.trans h.prog⟩,mem,g⟩

theorem At.adjust (h : At m pc s) (sub : Bool) (n : Nat) (size : n ≤ 4080)
    (hw : WordAt m pc (Arm64.encAddSubImm true sub 31 31 n.toUInt32)) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = 31 then
      (if sub then G s 31 - BitVec.ofNat 64 n else G s 31 + BitVec.ofNat 64 n) else G s j := by
  obtain ⟨ok,pos,pr,mem,g⟩ := step_arm_addSubImm_sp s pc sub n size h.ok h.pos (h.fetch hw)
  exact ⟨⟨ok,pos,pr.trans h.prog⟩,mem,g⟩

theorem aligned {sp : Nat} (lim : sp < 2^64) (al : sp % 16 = 0)
    (eq : G s 31 = BitVec.ofNat 64 sp) : CheckSPAlignment s := by
  unfold CheckSPAlignment
  change Aligned ((G s 31).setWidth 64) 4
  rw [BitVec.setWidth_eq,eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb',Nat.mod_eq_of_lt lim,al]

theorem At.save (h : At m pc s) (i : UInt8) (off : Nat) (lt : i.toNat < 31)
    (div : off % 8 = 0) (small : off / 8 < 4096) (al : CheckSPAlignment s)
    (hw : WordAt m pc (Arm64.encStr64UOff i 31 off)) :
    At m (pc+4) (stepi s) ∧
    (stepi s).mem = s.mem.write_bytes 8 (G s 31 + BitVec.ofNat 64 off)
      (G s (BitVec.ofNat 5 i.toNat)) ∧ ∀ j, G (stepi s) j = G s j := by
  obtain ⟨ok,pos,pr,mem,g⟩ := step_arm_str64UOff s pc i 31 off lt (by decide)
    div small (fun _ => al) h.ok h.pos (h.fetch hw)
  exact ⟨⟨ok,pos,pr.trans h.prog⟩,mem,g⟩

theorem At.restore (h : At m pc s) (i : UInt8) (off : Nat) (lt : i.toNat < 31)
    (div : off % 8 = 0) (small : off / 8 < 4096) (al : CheckSPAlignment s)
    (hw : WordAt m pc (Arm64.encLdr64UOff i 31 off)) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = BitVec.ofNat 5 i.toNat then
      s.mem.read_bytes 8 (G s 31 + BitVec.ofNat 64 off) else G s j := by
  obtain ⟨ok,pos,pr,mem,g⟩ := step_arm_ldr64UOff s pc i 31 off lt (by decide)
    div small (fun _ => al) h.ok h.pos (h.fetch hw)
  exact ⟨⟨ok,pos,pr.trans h.prog⟩,mem,g⟩

theorem At.ret (h : At m pc s) (hw : WordAt m pc Arm64.encRet) :
    read_err (stepi s) = .None ∧ read_pc (stepi s) = G s 30 ∧
    (stepi s).program = Scalar.armImage (Examples.code m) ∧
    (stepi s).mem = s.mem ∧ ∀ j, G (stepi s) j = G s j := by
  obtain ⟨ok,pos,pr,mem,g⟩ := step_arm_ret s pc h.ok h.pos (h.fetch hw)
  exact ⟨ok,pos,pr.trans h.prog,mem,g⟩

theorem At.jump (h : At m pc s) (link : Bool) (dest : Nat)
    (hw : WordAt m pc (if link then Arm64.encBl ((dest : Int)-pc) else Arm64.encB ((dest : Int)-pc)))
    (al : pc % 4 = dest % 4) (lo : pc ≤ dest + 134217728) (hi : dest < pc + 134217728) :
    At m dest (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if link && j == 30 then BitVec.ofNat 64 (pc+4) else G s j := by
  rw [Control.transfer s link pc dest h.ok h.pos (h.fetch hw) al lo hi]
  obtain ⟨e,_,pr⟩ := h
  unfold read_err at e
  cases link <;> refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp [G,state_simp_rules,minimal_theory,e,pr]
  intro j
  split
  · subst j; exact r_of_w_same
  · exact r_of_w_different (by simp [*])

theorem At.cbz1 (h : At m pc s) (dest : Nat)
    (hw : WordAt m pc (Control.testWord 1 false ((dest : Int)-pc)))
    (al : pc % 4 = dest % 4) (lo : pc ≤ dest + 1048576) (hi : dest < pc + 1048576) :
    At m (if G s 1 = 0 then dest else pc+4) (stepi s) ∧
      (stepi s).mem = s.mem ∧ ∀ j, G (stepi s) j = G s j := by
  rw [Control.test s 1 false pc dest (by decide) h.ok h.pos (h.fetch hw) al lo hi]
  obtain ⟨e,_,pr⟩ := h
  unfold read_err at e
  change At _ _ (write_pc (BitVec.ofNat 64 (if (G s 1 != 0) = false then dest else pc+4)) s) ∧ _
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp [G,state_simp_rules,minimal_theory,e,pr]

theorem At.dec1 (h : At m pc s) (hw : WordAt m pc 0xd1000421) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = 1 then G s 1 - 1 else G s j :=
  h.data _ 1 (.imm true 1 1) hw (by decide +kernel)

theorem At.inc1 (h : At m pc s) (hw : WordAt m pc 0x91000421) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = 1 then G s 1 + 1 else G s j :=
  h.data _ 1 (.imm false 1 1) hw (by decide +kernel)

theorem At.mov01 (h : At m pc s) (hw : WordAt m pc 0xaa0103e0) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = 0 then G s 1 else G s j :=
  h.data _ 0 (.mov 1) hw (by decide +kernel)

theorem At.mov10 (h : At m pc s) (hw : WordAt m pc 0xaa0003e1) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = 1 then G s 0 else G s j :=
  h.data _ 1 (.mov 0) hw (by decide +kernel)

def mov (dst src : BitVec 5) : ArmInst :=
  .DPR (.Logical_shifted_reg {
    sf := 1, opc := 1, shift := 0, N := 0,
    Rm := src, imm6 := 0, Rn := 31, Rd := dst})

theorem At.copy (h : At m pc s) (dst src : BitVec 5) (w : UInt32)
    (hw : WordAt m pc w) (dec : decode_raw_inst w.toBitVec = some (mov dst src))
    (nd : dst ≠ 31#5) (ns : src ≠ 31#5) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = dst then G s src else G s j := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ h.ok h.pos (h.fetch hw) dec]
  obtain ⟨e,pos,pr⟩ := h
  unfold read_err at e
  unfold read_pc at pos
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp [mov,exec_inst,G,state_simp_rules,minimal_theory,bitvec_rules,e,pos,pr,ns,nd,
      BitVec.ofNat_add]
  intro j
  split
  · subst j; exact r_of_w_same
  · rw [r_of_w_different (by simp [*]),r_of_w_different (by simp)]

theorem At.mov190 (h : At m pc s) (hw : WordAt m pc 0xaa0003f3) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = 19 then G s 0 else G s j :=
  h.copy 19 0 _ hw (by decide +kernel) (by decide) (by decide)

theorem At.mov019 (h : At m pc s) (hw : WordAt m pc 0xaa1303e0) :
    At m (pc+4) (stepi s) ∧ (stepi s).mem = s.mem ∧
    ∀ j, G (stepi s) j = if j = 0 then G s 19 else G s j :=
  h.copy 0 19 _ hw (by decide +kernel) (by decide) (by decide)

theorem advance {P : ArmState → Prop} (h : Arm64Reach (stepi s) P) : Arm64Reach s P :=
  (Arm64Reach.one (s := s) (P := (· = stepi s)) rfl).trans (by rintro _ rfl; exact h)

def Returned (rv : UInt64) (s : ArmState) :=
  read_err s = .None ∧ read_gpr 64 0 s = rv.toBitVec ∧
    read_pc s = 0x100#64 ∧ read_gpr 64 31 s = armStackTop

open Examples in
/-- One proof for every trip count, including a zero-trip loop. -/
theorem loop_header (n : Nat) (h : At loop 28 s) (lim : n < 2^64)
    (x : G s 1 = BitVec.ofNat 64 n) :
    Arm64Reach s fun t => read_err t = .None ∧ read_pc t = G s 30 ∧
      G t 0 = 0 ∧ G t 31 = G s 31 ∧ G t 18 = G s 18 ∧ t.mem = s.mem := by
  induction n generalizing s with
  | zero =>
    obtain ⟨b,mb,gb⟩ := h.cbz1 40 (by static_word) (by decide) (by decide) (by decide)
    rw [ite_eq_left (show G s 1 = 0 from x)] at b
    obtain ⟨c,mc,gc⟩ := b.mov01 (by static_word)
    obtain ⟨e,pos,_,md,gd⟩ := c.ret (by static_word)
    apply advance
    apply advance
    apply Arm64Reach.one
    simp [e,pos,gd,gc,gb,md,mc,mb,show G s 1#5 = _ from x]
  | succ n ih =>
    have ne : G s 1 ≠ 0 := by
      rw [x,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim]
      simp
    obtain ⟨b,mb,gb⟩ := h.cbz1 40 (by static_word) (by decide) (by decide) (by decide)
    rw [ite_eq_right ne] at b
    obtain ⟨c,mc,gc⟩ := b.dec1 (by static_word)
    obtain ⟨d,md,gd⟩ := c.jump false 28 (by static_word) (by decide) (by decide) (by decide)
    apply advance
    apply advance
    apply advance
    have next : G (stepi (stepi (stepi s))) 1 = BitVec.ofNat 64 n := by
      simp [gd,gc,gb,BitVec.ofNat_add,BitVec.add_sub_cancel,show G s 1#5 = _ from x]
    apply (ih d (by omega) next).mono
    intro t post
    simpa [gd,gc,gb,md,mc,mb] using post

namespace Examples

theorem input_eq (x : UInt64) : x.toBitVec = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- The relay is the first seven words of both images. Its table
    pointer is preserved through the tail transfer. -/
theorem relay_step (m : SinterModule) (which : m = loop ∨ m = count) (x : UInt64)
    (w : Arm64.Arm64ModWitness) (ar : Array ArenaView)
    (zero : w.funcs[m.entryFunc.toNat]!.entryOff = 0) :
    let start := armModuleCallEntry m (code m) w [x] ar
    let t := run 7 start
    At m 28 t ∧ G t 1 = BitVec.ofNat 64 x.toNat ∧ G t 30 = 0x100 ∧
      G t 31 = armStackTop ∧ G t 18 = G start 18 := by
  let u := armModuleCallEntry m (code m) w [x] ar
  have a : At m 0 u := by
    refine ⟨?_,?_,?_⟩
    · with_unfolding_all rfl
    · rw [← zero]
      exact (armModuleCallEntry_registers m (code m) w [x] ar).1
    · with_unfolding_all rfl
  have sp : G u 31 = armStackTop := by with_unfolding_all rfl
  obtain ⟨b,_,gb⟩ := a.adjust true 64 (by decide) (by rcases which with rfl|rfl <;> static_word)
  have bs : G (stepi u) 31 = BitVec.ofNat 64 131008 := by rw [gb,ite_eq_left rfl,sp]; rfl
  obtain ⟨c,_,gc⟩ := b.save 19 16 (by decide) (by decide) (by decide)
    (aligned (by decide) (by decide) bs) (by rcases which with rfl|rfl <;> static_word)
  obtain ⟨d,_,gd⟩ := c.mov190 (by rcases which with rfl|rfl <;> static_word)
  obtain ⟨e,_,ge⟩ := d.mov019 (by rcases which with rfl|rfl <;> static_word)
  have es : G (stepi (stepi (stepi (stepi u)))) 31 = BitVec.ofNat 64 131008 := by
    rw [ge,ite_eq_right (by decide : (31 : BitVec 5) ≠ 0),gd,
      ite_eq_right (by decide : (31 : BitVec 5) ≠ 19),gc,bs]
  obtain ⟨f,_,gf⟩ := e.restore 19 16 (by decide) (by decide) (by decide)
    (aligned (by decide) (by decide) es) (by rcases which with rfl|rfl <;> static_word)
  obtain ⟨g,_,gg⟩ := f.adjust false 64 (by decide) (by rcases which with rfl|rfl <;> static_word)
  obtain ⟨h,_,gh⟩ := g.jump false 28 (by rcases which with rfl|rfl <;> static_word)
    (by decide) (by decide) (by decide)
  change At m 28 (run 7 u) ∧ G (run 7 u) 1 = BitVec.ofNat 64 x.toNat ∧
    G (run 7 u) 30 = 0x100 ∧ G (run 7 u) 31 = armStackTop ∧ G (run 7 u) 18 = G u 18
  refine ⟨h,?_,?_,?_,?_⟩ <;>
    simp only [run] <;>
    simp [gh,gg,gf,ge,gd,gc,gb] <;> try with_unfolding_all rfl

/-- Tail transfer through the ordinary frame setup/teardown followed by
    an arbitrary number of backward jumps. -/
theorem loop_arm (x : UInt64) (w : Arm64.Arm64ModWitness) (ar : Array ArenaView)
    (zero : w.funcs[loop.entryFunc.toNat]!.entryOff = 0) :
    ∃ n, let t := run n (armModuleCallEntry loop (code loop) w [x] ar)
      Returned 0 t ∧ G t 18 = G (armModuleCallEntry loop (code loop) w [x] ar) 18 := by
  obtain ⟨start,arg,lr,base,res⟩ := relay_step loop (.inl rfl) x w ar zero
  obtain ⟨n,ok,pos,val,sp,platform,_⟩ := loop_header x.toNat start x.toNat_lt arg
  refine ⟨7+n,?_⟩
  dsimp only
  rw [run_plus,IsaSimulation.arm_run n]
  exact ⟨⟨ok,by simpa [read_gpr,G] using val,pos.trans lr,by simpa [read_gpr,G] using sp.trans base⟩,
    platform.trans res⟩

end Examples
end Sinter.Assurance
