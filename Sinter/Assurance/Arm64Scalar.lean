/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Run

/-! Register-resident selects and word transfers. Every instruction is
    fetched from the supplied bytes. The data memory and flags are live
    Arm state throughout. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.Scalar
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional
open Sinter.Cert.IsaSimulation

abbrev idx (d : UInt8) := BitVec.ofNat 5 d.toNat
abbrev bytes (w : UInt32) := (Encoding.word w).view

private theorem len (w : UInt32) : (bytes w).length % 4 = 0 := by
  rw [show (bytes w).length = 4 from rfl]

/-- The value selected by CMP/CSEL depends on Z after CMP, independently
    of the incoming flags. Inputs and output may share a location. -/
theorem select {fn : SinterFunc} {p : AllocPlan} {fo : Array Nat} {pc : Nat}
    {dst cond yes no : VReg} {d c a b : UInt8} {s : ArmState} {enc : Encoding}
    (ld : p.locOf dst = .physGpr d) (lc : p.locOf cond = .physGpr c)
    (la : p.locOf yes = .physGpr a) (lb : p.locOf no = .physGpr b)
    (em : Arm64.emitBodySlot? fn p fo pc (.select .i64 dst cond yes no) = some enc)
    (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (bs : ArmBytesAt s pc enc.view) :
    let t := stepi (stepi s)
    read_err t = .None ∧ read_pc t = BitVec.ofNat 64 (pc+8) ∧
    t.program = s.program ∧ t.mem = s.mem ∧
    ∀ j, G t j = if j = ArmMoves.reg d then
      (if G s (ArmMoves.reg c) ≠ 0 then G s (ArmMoves.reg a) else G s (ArmMoves.reg b))
      else G s j := by
  have shape : enc.view = bytes (Arm64.encCmpReg true (Arm64.physGprOf c) 31) ++
      bytes (Arm64.encCsel64 (Arm64.physGprOf d) (Arm64.physGprOf a) (Arm64.physGprOf b) 1) := by
    simp only [Arm64.emitBodySlot?,Arm64.emitBodySlotWith?,Arm64.gprInput,Arm64.gprOutput,
      ld,lc,la,lb] at em
    cases em
    rfl
  rw [shape] at bs
  obtain ⟨e,q,pr,mem,z,g⟩ := step_arm_cmp_zr s pc _ (arm_physGprOf_lt_31 c) ok pos
    (bs.append_left (len _)).single_wBytes
  obtain ⟨e',q',pr',mem',g'⟩ := step_arm_csel_ne _ _ _ _ _ (arm_physGprOf_lt_31 d)
    (arm_physGprOf_lt_31 a) (arm_physGprOf_lt_31 b) e q
    ((bs.append_right (len _)).of_program_eq pr).single_wBytes
  refine ⟨e',q',pr'.trans pr,mem'.trans mem,?_⟩
  intro j
  simp only [G,ArmMoves.reg,g',z,g]
  have bit (t y n : BitVec 64) :
      (if (if t = 0#64 then 1#1 else 0#1) = 1#1 then n else y) =
        (if t ≠ 0 then y else n) := by
    by_cases e : t = 0#64
    · subst t; rfl
    · rw [ite_eq_right e,ite_eq_right (by decide : ¬0#1 = 1#1)]
      exact (ite_eq_left (show t ≠ 0 from e)).symm
  exact congrArg (fun v : BitVec 64 => if j = ArmMoves.reg d then v else G s j)
    (bit (G s (ArmMoves.reg c)) (G s (ArmMoves.reg a)) (G s (ArmMoves.reg b)))

structure Stream (s : ArmState) (pc : Nat) (ws : List UInt32) : Prop where
  ok : read_err s = .None
  pos : read_pc s = BitVec.ofNat 64 pc
  text : ArmBytesAt s pc (ws.flatMap bytes)

variable {s t : ArmState} {pc : Nat} {w : UInt32} {ws : List UInt32}

theorem Stream.fetch (h : Stream s pc (w::ws)) :
    fetch_inst (BitVec.ofNat 64 pc) s = some w.toBitVec :=
  (ArmBytesAt.append_left (bs1 := bytes w) (bs2 := ws.flatMap bytes) h.text (len _)).single_wBytes

theorem Stream.tail (h : Stream s pc (w::ws)) (e : read_err t = .None)
    (q : read_pc t = BitVec.ofNat 64 (pc+4)) (pr : t.program = s.program) :
    Stream t (pc+4) ws :=
  ⟨e,q,(ArmBytesAt.append_right (bs1 := bytes w) (bs2 := ws.flatMap bytes) h.text (len _)).of_program_eq pr⟩

theorem Stream.load (i base : UInt8) (disp : Nat)
    (h : Stream s pc (Arm64.encLdr64UOff i base disp :: ws))
    (lt : i.toNat < 31) (blt : base.toNat < 31)
    (div : disp % 8 = 0) (small : disp/8 < 4096) :
    Stream (stepi s) (pc+4) ws ∧ (stepi s).program = s.program ∧ (stepi s).mem = s.mem ∧
      ∀ j, G (stepi s) j = if j = idx i then
        s.mem.read_bytes 8 (G s (idx base) + BitVec.ofNat 64 disp) else G s j := by
  obtain ⟨err,pos,pr,mem,g⟩ := step_arm_ldr64UOff s pc i base disp lt (by omega) div small
    (fun e => by subst base; exfalso; exact (by decide : ¬Arm64.xsp.toNat < 31) blt) h.ok h.pos h.fetch
  exact ⟨h.tail err pos pr,pr,mem,g⟩

theorem Stream.bin (d a b : ZellicX86.Reg) (op : Cfg.A.Bin) (h : Stream s pc (w :: ws))
    (dec : decode_raw_inst w.toBitVec = some ((Cfg.A.Data.bin op a b).inst d)) :
    Stream (stepi s) (pc+4) ws ∧ (stepi s).program = s.program ∧ (stepi s).mem = s.mem ∧
      ∀ j, G (stepi s) j = if j = Cfg.A.name d then (Cfg.A.Data.bin op a b).value s
        else G s j := by
  have inst := stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ h.ok h.pos h.fetch dec
  obtain ⟨e,pos,pr,mem,g⟩ := Cfg.A.Data.run s d (.bin op a b)
  rw [← inst] at e pos pr mem g
  exact ⟨h.tail (e.trans h.ok) (by rw [pos,h.pos,BitVec.ofNat_add]; rfl) pr,pr,mem,g⟩

def masked : List UInt32 :=
  [Arm64.encLdr64UOff 14 19 8,Arm64.encAndReg true 13 13 14,Arm64.encLdr64UOff 15 19 0,
   Arm64.encAddReg true 15 15 13]

def Ordinary (j : BitVec 5) := j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15

theorem ordinary (i : UInt8) : Ordinary (ArmMoves.reg i) := by
  have all : ∀ k : Fin 256, let j := ArmMoves.reg k.val.toUInt8
      j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by decide +kernel
  simpa [Ordinary] using all ⟨i.toNat,i.toBitVec.isLt⟩

structure Address (s t : ArmState) (addr : BitVec 64) (base : UInt8) (off : Nat) : Prop where
  prog : t.program = s.program
  mem : t.mem = s.mem
  keep : ∀ j, Ordinary j → G t j = G s j
  ptr : G t (idx base) + BitVec.ofNat 64 off = addr

theorem masked_addr (h : Stream s pc (masked ++ ws)) (v : ArenaView) (x : UInt64)
    (input : G s 13 = x.toBitVec)
    (mask : s.mem.read_bytes 8 (G s 19 + 8) = v.maskPow2Minus1.toBitVec)
    (base : s.mem.read_bytes 8 (G s 19) = v.basePtr.toBitVec) :
    let t := stepi (stepi (stepi (stepi s)))
    Stream t (pc+16) ws ∧ Address s t (Cfg.maskedAddress v x 0) 15 0 := by
  simp only [masked,List.cons_append,List.nil_append] at h
  obtain ⟨a,pa,ma,ga⟩ := Stream.load 14 19 8 h (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b,pb,mb,gb⟩ := Stream.bin 13 13 14 .and a (by decide +kernel)
  obtain ⟨c,prc,mc,gc⟩ := Stream.load 15 19 0 b (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d,pd,md,gd⟩ := Stream.bin 15 15 13 .add c (by decide +kernel)
  have gb' : ∀ j, G (stepi (stepi s)) j =
      if j = 13 then G (stepi s) 13 &&& G (stepi s) 14 else G (stepi s) j := gb
  have gd' : ∀ j, G (stepi (stepi (stepi (stepi s)))) j =
      if j = 15 then G (stepi (stepi (stepi s))) 15 + G (stepi (stepi (stepi s))) 13
      else G (stepi (stepi (stepi s))) j := gd
  refine ⟨d,?_,md.trans (mc.trans (mb.trans ma)),?_,?_⟩
  · exact pd.trans (prc.trans (pb.trans pa))
  · rintro j ⟨n,m,k⟩
    simp only [gd',gc,gb',ga]
    rw [ite_eq_right k,ite_eq_right (show j ≠ idx 15 from k),ite_eq_right n,ite_eq_right (show j ≠ idx 14 from m)]
  · have x13 : G s 13#5 = x.toBitVec := input
    have x19 : s.mem.read_bytes 8 (G s 19#5 + 8#64) = v.maskPow2Minus1.toBitVec := mask
    have data : s.mem.read_bytes 8 (G s 19#5) = v.basePtr.toBitVec := base
    simp [gd',gc,gb',ga,idx,mc,mb,ma,x13,x19,data,Cfg.maskedAddress,ZellicX86.Addr.add,
      ArenaView.maskedOff]

def access (store : Bool) (i base : UInt8) (off : Nat) :=
  if store then Arm64.encStr64UOff (Arm64.physGprOf i) base off
  else Arm64.encLdr64UOff (Arm64.physGprOf i) base off

/-- Exact store footprint, load result, and register frame.
    The write address is captured before a possible destination alias. -/
structure Effect (s t : ArmState) (pc : Nat) (a : BitVec 64) (store : Bool) (i : UInt8) : Prop where
  ok : read_err t = .None
  pos : read_pc t = BitVec.ofNat 64 pc
  prog : t.program = s.program
  mem : t.mem = if store then s.mem.write_bytes 8 a (G s (ArmMoves.reg i)) else s.mem
  data : G t (ArmMoves.reg i) = if store then G s (ArmMoves.reg i) else s.mem.read_bytes 8 a
  keep : ∀ j, Ordinary j → j ≠ ArmMoves.reg i → G t j = G s j

theorem Effect.platform {a : BitVec 64} {store : Bool} {i : UInt8}
    (h : Effect s t pc a store i) :
    G t 16 = G s 16 ∧ G t 18 = G s 18 ∧ G t 19 = G s 19 ∧ G t 31 = G s 31 := by
  have ne : 31#5 ≠ ArmMoves.reg i := by
    have lt := arm_physGprOf_lt_31 i
    intro eq
    have := congrArg BitVec.toNat eq
    simp [ArmMoves.reg,Nat.mod_eq_of_lt (by omega : (Arm64.physGprOf i).toNat < 32)] at this
    omega
  exact ⟨h.keep _ (by unfold Ordinary; decide) (ArmMoves.reserved_ne _ (.inl rfl)),
    h.keep _ (by unfold Ordinary; decide) (ArmMoves.reserved_ne _ (.inr (.inl rfl))),
    h.keep _ (by unfold Ordinary; decide) (ArmMoves.reserved_ne _ (.inr (.inr rfl))),
    h.keep _ (by unfold Ordinary; decide) ne⟩

theorem finish {a : BitVec 64} {base i : UInt8} {off : Nat} {store : Bool}
    (h : Address s t a base off) (lt : base.toNat < 31)
    (div : off % 8 = 0) (small : off/8 < 4096)
    (stream : Stream t pc [access store i base off]) :
    Effect s (stepi t) (pc+4) a store i := by
  cases store with
  | false =>
    obtain ⟨end',pr,mem,g⟩ := Stream.load (Arm64.physGprOf i) base off stream
      (arm_physGprOf_lt_31 i) lt div small
    refine ⟨end'.ok,end'.pos,pr.trans h.prog,mem.trans h.mem,?_,?_⟩
    · rw [g,h.ptr,h.mem]
      exact ite_eq_left rfl
    · intro j oj ne
      exact (g j).trans ((ite_eq_right ne).trans (h.keep _ oj))
  | true =>
    obtain ⟨ok,pos,pr,mem,g⟩ := step_arm_str64UOff t pc (Arm64.physGprOf i) base off
      (arm_physGprOf_lt_31 i) (by omega) div small
      (fun e => by subst base; exfalso; exact (by decide : ¬Arm64.xsp.toNat < 31) lt)
      stream.ok stream.pos stream.fetch
    refine ⟨ok,pos,pr.trans h.prog,?_,(g _).trans (h.keep _ (ordinary i)),
      fun j oj _ => (g _).trans (h.keep _ oj)⟩
    change (stepi t).mem = t.mem.write_bytes 8 (G t (idx base) + BitVec.ofNat 64 off)
      (G t (ArmMoves.reg i)) at mem
    rw [mem,h.ptr,h.mem,h.keep _ (ordinary i)]
    rfl

/-- An isolated frame word survives a store even for unaligned masked
    indices. The updated SSA word agrees with the physical memory. -/
theorem Effect.store {v : ArenaView} {x val : UInt64} {disp : UInt32} {i : UInt8}
    (h : Effect s t pc (Cfg.maskedAddress v x disp) true i)
    (src : G s (ArmMoves.reg i) = val.toBitVec)
    (slot : BitVec 64) (sep : Cfg.Isolated slot v) :
    t.mem.read_bytes 8 slot = s.mem.read_bytes 8 slot ∧
    t.mem.read_bytes 8 (Cfg.maskedAddress v x disp) =
      ((v.writeMasked .w64 x disp val).readMasked .w64 true x disp).toBitVec := by
  obtain ⟨bound,disj⟩ := sep.masked x disp .w64
  rw [h.mem,ite_eq_left rfl,src]
  refine ⟨mem_read_write_disjoint _ _ _ _ _ _ (by decide) (by decide) bound sep.stack disj.symm,?_⟩
  rw [mem_read8_write8_same _ _ _ bound]
  exact congrArg UInt64.toBitVec
    (Slab.baReadU64LE_write_self _ _ val (v.maskedOff_in_bounds sep.wf x disp .w64)).symm


def slot (store : Bool) (arg data tok out : VReg) (disp : UInt32) : SinterSlot :=
  if store then .sliceStore .w64 out 0 arg data tok disp
  else .sliceLoad .w64 true data 0 arg tok disp

variable {fn : SinterFunc} {p : AllocPlan} {fo : Array Nat} {enc : Encoding}
    {arg data tok out : VReg} {j i : UInt8} {store : Bool}

private theorem mask_shape (a : p.locOf arg = .physGpr j) (d : p.locOf data = .physGpr i)
    (em : Arm64.emitBodySlot? fn p fo pc (slot store arg data tok out 0) = some enc) :
    enc.view = (Arm64.encMov64 13 (Arm64.physGprOf j)).view ++
      (masked ++ [access store i 15 0]).flatMap bytes := by
  let pre := (Arm64.gprInput p arg 13).1 ++ Arm64.encMov64 13 (Arm64.gprInput p arg 13).2 ++
    Encoding.word (Arm64.encLdr64UOff 14 19 8) ++ Encoding.word (Arm64.encAndReg true 13 13 14) ++
    Encoding.word (Arm64.encLdr64UOff 15 19 0)
  let add := Encoding.word (Arm64.encAddReg true 15 15 13)
  cases store with
  | false =>
    change some (pre ++ add ++ Encoding.word (Arm64.encLdr64UOff (Arm64.gprOutput p data).1 15 0) ++
      (Arm64.gprOutput p data).2) = some enc at em
    cases em
    simp [pre,add,Arm64.gprInput,Arm64.gprOutput,a,d,masked,access,bytes,List.append_assoc]
  | true =>
    change some (pre ++ (Arm64.gprInput p data 0).1 ++ add ++
      Encoding.word (Arm64.encStr64UOff (Arm64.gprInput p data 0).2 15 0)) = some enc at em
    cases em
    simp [pre,add,Arm64.gprInput,a,d,masked,access,bytes,List.append_assoc]

/-- Ordinary arena zero, full word at displacement zero. The address is
    masked even when its high bits are nonzero. No restriction on aliases
    between the physical index and the data register. -/
theorem masked_word (v : ArenaView) (x : UInt64)
    (a : p.locOf arg = .physGpr j) (d : p.locOf data = .physGpr i)
    (em : Arm64.emitBodySlot? fn p fo pc (slot store arg data tok out 0) = some enc)
    (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (bs : ArmBytesAt s pc enc.view) (input : G s (ArmMoves.reg j) = x.toBitVec)
    (mask : s.mem.read_bytes 8 (G s 19 + 8) = v.maskPow2Minus1.toBitVec)
    (base : s.mem.read_bytes 8 (G s 19) = v.basePtr.toBitVec) :
    Arm64Reach s fun u => Effect s u (pc+enc.length) (Cfg.maskedAddress v x 0) store i := by
  have shape := mask_shape a d em
  rw [shape] at bs
  have al : (Arm64.encMov64 13 (Arm64.physGprOf j)).view.length % 4 = 0 := by
    unfold Arm64.encMov64
    split
    · rfl
    · split <;> exact len _
  apply (step_arm_encMov64 s pc 13 _ (by decide) (arm_physGprOf_lt_31 j)
    ok pos (bs.append_left al)).trans
  rintro t ⟨err,q,pr,mem,g⟩
  have g' : ∀ l, G t l = if l = 13 then G s (ArmMoves.reg j) else G s l := g
  have keep (l) (h : l ≠ 13) := (g' l).trans (ite_eq_right h)
  have k := keep 19 (by decide)
  obtain ⟨tail,h⟩ := masked_addr (ws := [access store i 15 0])
    ⟨err,q,(bs.append_right al).of_program_eq pr⟩ v x
    (by rw [g',ite_eq_left rfl,input]) (by rw [mem,k]; exact mask) (by rw [mem,k]; exact base)
  have full := Address.mk (h.prog.trans pr) (h.mem.trans mem)
    (fun l hl => (h.keep l hl).trans (keep l hl.1)) h.ptr
  apply advance
  apply advance
  apply advance
  apply advance
  apply Arm64Reach.one
  rw [← Encoding.view_length,shape,List.length_append,← Nat.add_assoc]
  exact finish full (by decide) (by decide) (by decide) tail

open Trjitt.Tactics.LnsymSim in
private theorem add_decode (i : UInt8) :
    decode_raw_inst (Arm64.encAddReg true 13 16 (Arm64.physGprOf i)).toBitVec =
      some (.DPR (.Add_sub_shifted_reg {
        sf := 1,op := 0,S := 0,shift := 0,Rm := ArmMoves.reg i,imm6 := 0,Rn := 16,Rd := 13 })) := by
  have reg : ((Arm64.physGprOf i &&& 31).toUInt32).toBitVec = (ArmMoves.reg i).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec,UInt8.toNat_toUInt32,UInt8.toNat_and,ArmMoves.reg,
      show (31 : UInt8).toNat = 2^5 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  have eq : (Arm64.encAddReg true 13 16 (Arm64.physGprOf i)).toBitVec =
      0x8b000000#32 ||| ((ArmMoves.reg i).setWidth 32 <<< 16) ||| 0x200#32 ||| 13#32 := by
    change ((0x8b000000 : UInt32) ||| ((Arm64.physGprOf i &&& 31).toUInt32 <<< 16) |||
      0x200 ||| 13).toBitVec = _
    simp only [UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,reg]
    rfl
  rw [eq]
  generalize ArmMoves.reg i = ri
  trjitt_lnsym_decode

theorem direct_addr (h : Stream s pc (Arm64.encAddReg true 13 16 (Arm64.physGprOf j) :: ws))
    (v : ArenaView) (x : UInt64) (disp : UInt32)
    (input : G s (ArmMoves.reg j) = x.toBitVec) (pin : G s 16 = v.basePtr.toBitVec)
    (inRange : v.maskedOff x disp = x.toNat + disp.toNat) :
    Stream (stepi s) (pc+4) ws ∧ Address s (stepi s) (Cfg.maskedAddress v x disp) 13 disp.toNat := by
  have ne : ArmMoves.reg j ≠ 31#5 := by
    have lt := arm_physGprOf_lt_31 j
    intro eq
    have := congrArg BitVec.toNat eq
    simp [ArmMoves.reg,Nat.mod_eq_of_lt (by omega : (Arm64.physGprOf j).toNat < 32)] at this
    omega
  have step := stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ h.ok h.pos h.fetch (add_decode j)
  have g : ∀ k, G (stepi s) k = if k = 13 then G s 16 + G s (ArmMoves.reg j) else G s k := by
    intro k
    rw [step]
    simp [G,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,ne]
    split
    · subst k; exact r_of_w_same
    · rw [r_of_w_different (by simp [*]),r_of_w_different (by simp)]
  have state : read_err (stepi s) = .None ∧ read_pc (stepi s) = BitVec.ofNat 64 (pc+4) ∧
      (stepi s).program = s.program ∧ (stepi s).mem = s.mem := by
    rw [step]
    have ok := h.ok
    have pos := h.pos
    unfold read_err at ok
    unfold read_pc at pos
    simp [exec_inst,state_simp_rules,minimal_theory,bitvec_rules,ne,ok,pos,BitVec.ofNat_add]
  obtain ⟨ok,q,pr,mem⟩ := state
  refine ⟨h.tail ok q pr,pr,mem,fun k hk => (g k).trans (ite_eq_right hk.1),?_⟩
  rw [g,ite_eq_left (show idx 13 = 13 from rfl),pin,input,Cfg.maskedAddress,ZellicX86.Addr.add,
    inRange,BitVec.ofNat_add,Examples.input_eq x,BitVec.add_assoc]

/-- First payload word in arena zero. The pinned path uses ADD and an
    unsigned immediate. This is a different instruction class from the
    unsupported indexed word at displacement zero. -/
theorem direct_word (v : ArenaView) (x : UInt64)
    (a : p.locOf arg = .physGpr j) (d : p.locOf data = .physGpr i)
    (em : Arm64.heapBodySlot? fn p fo pc (slot store arg data tok out 8) = some enc)
    (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (bs : ArmBytesAt s pc enc.view) (input : G s (ArmMoves.reg j) = x.toBitVec)
    (pin : G s 16 = v.basePtr.toBitVec)
    (inRange : v.maskedOff x 8 = x.toNat + 8) :
    Effect s (stepi (stepi s)) (pc+enc.length) (Cfg.maskedAddress v x 8) store i := by
  have shape : enc.view = [Arm64.encAddReg true 13 16 (Arm64.physGprOf j),
      access store i 13 8].flatMap bytes := by
    cases store <;>
      simp only [slot,Arm64.heapBodySlot?,Arm64.heapBodySlotWith?,
        show Sinter.Perceus.directAccess .w64 0 8 = true from rfl,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,Arm64.gprInput,Arm64.gprOutput,a,d] at em <;>
      cases em <;> rfl
  rw [shape] at bs
  obtain ⟨tail,addr⟩ := direct_addr (ws := [access store i 13 8])
    ⟨ok,pos,bs⟩ v x 8 input pin inRange
  rw [← Encoding.view_length,shape]
  exact finish addr (by decide) (by decide) (by decide) tail

/-- If the memory holds the source bytes at every valid word window,
    a word load produces the SSA value for the selected window. -/
theorem Effect.load {v : ArenaView} {x : UInt64} {disp : UInt32} {i : UInt8}
    (h : Effect s t pc (Cfg.maskedAddress v x disp) false i)
    (wf : v.wf = true)
    (image : ∀ k : Nat, k + 8 ≤ v.bytes.size →
      s.mem.read_bytes 8 (v.basePtr.toBitVec + BitVec.ofNat 64 k) =
        (Slab.baReadU64LE v.bytes k).toBitVec) :
    G t (ArmMoves.reg i) = (v.readMasked .w64 true x disp).toBitVec ∧ t.mem = s.mem := by
  exact ⟨h.data.trans (image _ (v.maskedOff_in_bounds wf x disp .w64)),h.mem⟩

end Sinter.Assurance.Scalar
