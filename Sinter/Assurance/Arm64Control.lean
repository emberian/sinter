/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.IsaSimulation

/-! Relocation and simultaneous SSA substitution on ordinary AArch64 edges.
    All offsets in the witness are absolute byte offsets within the image. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional
open Sinter.Cert.IsaSimulation Trjitt.Tactics.LnsymSim

def ArmLive (p : AllocPlan) (s : ArmState) (rs : Array UInt64) (live : List VReg) :=
  ∀ v ∈ live, locValArm64 p s v = some (rdReg rs v).toBitVec

namespace Control

theorem relocate (pc dest : Nat) :
    BitVec.ofNat 64 pc + BitVec.ofInt 64 ((dest : Int) - pc) = BitVec.ofNat 64 dest := by
  rw [← BitVec.ofInt_natCast,← BitVec.ofInt_add,Int.add_comm,Int.sub_add_cancel,BitVec.ofInt_natCast]

theorem transfer (s : ArmState) (link : Bool) (pc dest : Nat)
    (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (word : fetch_inst (BitVec.ofNat 64 pc) s =
      some (if link then Arm64.encBl ((dest : Int) - pc) else Arm64.encB ((dest : Int) - pc)).toBitVec)
    (align : pc % 4 = dest % 4) (lo : pc ≤ dest + 134217728) (hi : dest < pc + 134217728) :
    stepi s = write_pc (BitVec.ofNat 64 dest)
      (if link then write_gpr 64 30 (BitVec.ofNat 64 (pc + 4)) s else s) := by
  rw [IsaSimulation.Control.branch s link ((dest : Int) - pc) ok (by rw [pos]; exact word)
    (by omega) (by omega),pos,relocate,BitVec.ofNat_add]

private theorem cbOff (d : Int) (align : d % 4 = 0) (lo : -1048576 ≤ d) (hi : d < 1048576) :
    (((Int32.ofInt (d / 4)).toBitVec.setWidth 19 ++ 0#2).signExtend 64) =
      BitVec.ofInt 64 d := by
  have eq : ((Int32.ofInt (d / 4)).toBitVec.setWidth 19 ++ 0#2) = BitVec.ofInt 21 d := by
    apply BitVec.eq_of_toNat_eq
    rw [Int32.toBitVec_ofInt, BitVec.toNat_append, BitVec.toNat_setWidth,
      BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat,Nat.zero_mod,Nat.or_zero]
    omega
  rw [eq]
  change BitVec.ofInt 64 (BitVec.ofInt 21 d).toInt = _
  rw [BitVec.toInt_ofInt_eq_self (by decide : 0 < 21) (by omega) (by omega)]

def testWord (a : UInt8) (nz : Bool) (d : Int) :=
  Arm64.encCbz64 a d ||| (if nz then 0x01000000 else 0)

private theorem cbDecode (a : UInt8) (nz : Bool) (d : Int) :
    decode_raw_inst (testWord a nz d).toBitVec = some (.BR (.Compare_branch {
      sf := 1, op := if nz then 1 else 0, Rt := a.toBitVec.setWidth 5,
      imm19 := (Int32.ofInt (d / 4)).toBitVec.setWidth 19 })) := by
  have mask (i : Int32) : (i.toUInt32 &&& 0x7ffff).toBitVec =
      (i.toBitVec.setWidth 19).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    change (i.toBitVec &&& 0x7ffff#32).toNat = _
    rw [BitVec.toNat_and,show (0x7ffff#32).toNat = 2^19 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    omega
  have reg : (a &&& 31).toUInt32.toBitVec = (a.toBitVec.setWidth 5).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec,UInt8.toNat_toUInt32,UInt8.toNat_and,
      show (31 : UInt8).toNat = 2^5 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_setWidth,UInt8.toNat_toBitVec]
    omega
  have eq : (testWord a nz d).toBitVec =
      ((if nz then 0xb5000000#32 else 0xb4000000#32) |||
       (((Int32.ofInt (d / 4)).toBitVec.setWidth 19).setWidth 32 <<< 5) |||
       (a.toBitVec.setWidth 5).setWidth 32) := by
    change ((((0xb4000000 : UInt32) ||| ((Int32.ofInt (d/4)).toUInt32 &&& 0x7ffff) <<< 5 |||
      (a &&& 31).toUInt32) ||| (if nz then 0x01000000 else 0))).toBitVec = _
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,mask,reg]
    generalize (Int32.ofInt (d / 4)).toBitVec.setWidth 19 = imm
    rw [BitVec.or_comm, ← BitVec.or_assoc, ← BitVec.or_assoc]
    cases nz <;> rfl
  rw [eq]
  generalize (Int32.ofInt (d / 4)).toBitVec.setWidth 19 = imm
  generalize a.toBitVec.setWidth 5 = rt
  cases nz <;> simp only [Bool.false_eq_true,↓reduceIte] <;> trjitt_lnsym_decode

/-- CBZ and CBNZ, including negative displacements. -/
theorem test (s : ArmState) (a : UInt8) (nz : Bool) (pc dest : Nat)
    (lt : a.toNat < 31)
    (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (word : fetch_inst (BitVec.ofNat 64 pc) s = some (testWord a nz ((dest : Int) - pc)).toBitVec)
    (align : pc % 4 = dest % 4) (lo : pc ≤ dest + 1048576) (hi : dest < pc + 1048576) :
    stepi s = write_pc (BitVec.ofNat 64
      (if (r (.GPR (a.toBitVec.setWidth 5)) s != 0) = nz then dest else pc + 4)) s := by
  have ne : a.toBitVec.setWidth 5 ≠ 31#5 := by
    intro h
    have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (by omega : a.toNat < 32)] at this
    omega
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ ok pos word (cbDecode ..)]
  have off := cbOff ((dest : Int) - pc) (by omega) (by omega) (by omega)
  rw [Int32.toBitVec_ofInt] at off
  cases nz <;> by_cases z : r (.GPR (a.toBitVec.setWidth 5)) s = 0 <;>
    simp [exec_inst,BR.exec_compare_branch,BR.Compare_branch_inst.condition_holds,
      BR.Compare_branch_inst.branch_taken_pc,read_gpr_zr,ne,read_gpr,BitVec.zero,z,
      off,pos,relocate,BitVec.ofNat_add] <;>
    first | rfl | (split <;> first | rfl | contradiction | (split <;> first | rfl | contradiction | rw [BitVec.ofNat_add]))

variable {p : AllocPlan} {rs : Array UInt64} {s t : ArmState} {pc fb dest : Nat}
  {xs ys live : List VReg}

private theorem bind_other (ds : List VReg) (vs : List UInt64) (rs : Array UInt64)
    (v : VReg) (h : v ∉ ds) : rdReg (bindParams rs ds vs) v = rdReg rs v := by
  induction ds generalizing vs rs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons x vs =>
      rw [show bindParams rs (d::ds) (x::vs) = bindParams (wrReg rs d x) ds vs from rfl,
        ih _ _ (fun m => h (List.mem_cons_of_mem _ m))]
      exact rdRegAt_wrRegAt_ne rs (fun e => h (by rw [e]; simp)) _

private theorem bind_written (ds : List VReg) (vs : List UInt64) (rs : Array UInt64)
    (nodup : ds.Nodup) {v : VReg} {x : UInt64} (hit : (v,x) ∈ ds.zip vs)
    (lt : v.toNat < rs.size) : rdReg (bindParams rs ds vs) v = x := by
  induction ds generalizing vs rs with
  | nil => simp at hit
  | cons d ds ih =>
    cases vs with
    | nil => simp at hit
    | cons y vs =>
      rw [show bindParams rs (d::ds) (y::vs) = bindParams (wrReg rs d y) ds vs from rfl]
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nodup
      rcases List.mem_cons.mp hit with eq|tail
      · cases eq
        rw [bind_other _ _ _ _ ne]
        exact rdRegAt_wrRegAt_self _ _ _ lt
      · exact ih _ _ nd tail (by rw [wrReg_size]; exact lt)

private theorem zip_hit (xs ys : List VReg) (eq : xs.length = ys.length)
    (v : VReg) (hv : v ∈ ys) (f : VReg → UInt64) :
    ∃ a, (a,v) ∈ xs.zip ys ∧ (v,f a) ∈ ys.zip (xs.map f) := by
  induction ys generalizing xs with
  | nil => contradiction
  | cons y ys ih =>
    cases xs with
    | nil => simp at eq
    | cons a xs =>
      rcases List.mem_cons.mp hv with rfl|h
      · exact ⟨a,by simp,by simp⟩
      obtain ⟨b,u,w⟩ := ih xs (by simpa using eq) h
      exact ⟨b,List.mem_cons_of_mem _ u,List.mem_cons_of_mem _ w⟩

/-- Location constraints on a scalar edge. The last clause protects
    dominating values live through the transfer. -/
structure Edge (p : AllocPlan) (rs : Array UInt64) (xs ys live : List VReg) : Prop where
  arity : xs.length = ys.length
  distinct : (ys.map p.locOf).Nodup
  bounds : ∀ v ∈ ys, v.toNat < rs.size
  allocated : ∀ v ∈ live, p.locOf v ≠ .erased
  apart : ∀ v ∈ live, v ∉ ys → p.locOf v ∉ ys.map p.locOf

theorem bind_edge (edge : Edge p rs xs ys live)
    (before : ArmLive p s rs (xs ++ live.filter fun v => !ys.contains v))
    (copies : ∀ z ∈ xs.zip ys, p.locOf z.2 ≠ .erased →
      locValArm64 p t z.2 = locValArm64 p s z.1)
    (keep : ∀ v, p.locOf v ∉ ys.map p.locOf → locValArm64 p t v = locValArm64 p s v) :
    ArmLive p t (bindParams rs ys (xs.map (rdReg rs))) live := by
  intro v hv
  by_cases h : v ∈ ys
  · obtain ⟨a,hit,vals⟩ := zip_hit xs ys edge.arity v h (rdReg rs)
    rw [bind_written _ _ _ (edge.distinct.of_map p.locOf (fun _ _ h eq => h (congrArg _ eq))) vals (edge.bounds _ h)]
    exact (copies _ hit (edge.allocated _ hv)).trans
      (before _ (List.mem_append_left _ (List.of_mem_zip hit).1))
  · rw [bind_other _ _ _ _ h,keep _ (edge.apart v hv h)]
    exact before _ (by simp [hv,h])

private theorem frame_pc (h : ArmMoves.Frame p fb s pc t) (q : Nat) :
    ArmMoves.Frame p fb s q (write_pc (BitVec.ofNat 64 q) t) := by
  obtain ⟨e,_,g,b,f,l,h⟩ := h
  unfold read_err at e
  constructor <;> simp only [state_simp_rules,minimal_theory,e,g,b,f,l,h] <;> assumption

private theorem loc_pc (a : BitVec 64) (s : ArmState) (v : VReg) :
    locValArm64 p (write_pc a s) v = locValArm64 p s v := by
  unfold locValArm64
  cases p.locOf v <;> simp [state_simp_rules,minimal_theory]

def edgeBytes (p : AllocPlan) (xs ys : List VReg) (pc dest : Nat) (fall : Bool) :=
  let moves := Arm64.emitParallelMoves p p xs ys
  if fall then moves else moves ++ Encoding.word (Arm64.encB ((dest : Int) - (pc + moves.length : Nat)))

structure Target (pc dest : Nat) (fall : Bool) : Prop where
  aligned : pc % 4 = dest % 4
  lower : pc ≤ dest + 134217728
  upper : dest < pc + 134217728
  next : fall = true → pc = dest

/-- Register and spill cycles, with or without a final B. The PC used
    for the displacement is the end of the complete move sequence. -/
theorem edge_steps {fall : Bool} (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (edge : Edge p rs xs ys live)
    (before : ArmLive p s rs (xs ++ live.filter fun v => !ys.contains v))
    (frame : ArmMoves.Frame p fb s pc s)
    (target : Target (pc + (Arm64.emitParallelMoves p p xs ys).length) dest fall)
    (bytes : ArmBytesAt s pc (edgeBytes p xs ys pc dest fall).view) :
    Arm64Reach s fun u => ArmMoves.Frame p fb s dest u ∧
      ArmLive p u (bindParams rs ys (xs.map (rdReg rs))) live := by
  have al := ArmMoves.moves_aligned bound xs ys
  have src : ∀ a ∈ xs, p.locOf a ≠ .erased := by
    intro a ha bad
    have read := before a (List.mem_append_left _ ha)
    simp [locValArm64,bad] at read
  have moves : ArmBytesAt s pc (Arm64.emitParallelMoves p p xs ys).view := by
    cases fall
    · simp only [edgeBytes,Bool.false_eq_true,↓reduceIte,Encoding.view_append] at bytes
      exact bytes.append_left al
    · exact bytes
  obtain ⟨n,h,sub,rest⟩ := ArmMoves.parallel bound small xs ys edge.arity edge.distinct src frame moves
  have post := bind_edge edge before sub rest
  rw [Encoding.view_length] at h
  cases fall with
  | true =>
    rw [target.next rfl] at h
    exact ⟨n,by rw [← arm_run]; exact ⟨h,post⟩⟩
  | false =>
    simp only [edgeBytes,Bool.false_eq_true,↓reduceIte,Encoding.view_append] at bytes
    have b := (bytes.append_right al).of_program_eq h.prog
    rw [Encoding.view_length] at b
    have step := transfer _ false _ dest h.ok h.pos b.single_wBytes target.aligned target.lower target.upper
    refine ⟨n+1,?_⟩
    change _ ∧ _
    rw [← arm_run,run_plus]
    simp only [show run 1 (run n s) = stepi (run n s) from rfl,step,Bool.false_eq_true,↓reduceIte]
    refine ⟨frame_pc h _,?_⟩
    intro v hv
    rw [loc_pc]
    exact post v hv

/-- The actual ordinary branch emitter, including a zero-byte fallthrough. -/
theorem br {fn : SinterFunc} {fo bo : Array Nat} {bi : Nat} {info : BranchInfo}
    {block : SinterBlock} {tgt off tok : UInt16} {cnt : UInt8} {enc : Encoding}
    (lookup : fn.blocks[tgt.toNat]? = some block)
    (actual : fn.getArgs off cnt = some xs)
    (formal : fn.getArgs block.paramsOff block.paramsCnt = some ys)
    (ordinary : info.redirect tgt = tgt) (label : bo[tgt.toNat]? = some dest)
    (emitted : Arm64.emitTermSlot? fn p fo bo pc (.br tgt off cnt tok) bi info = some enc)
    (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (edge : Edge p rs xs ys live)
    (before : ArmLive p s rs (xs ++ live.filter fun v => !ys.contains v))
    (frame : ArmMoves.Frame p fb s pc s)
    (target : Target (pc + (Arm64.emitParallelMoves p p xs ys).length) dest (info.falls bi tgt))
    (bytes : ArmBytesAt s pc enc.view) :
    Arm64Reach s fun u => ArmMoves.Frame p fb s dest u ∧
      ArmLive p u (bindParams rs ys (xs.map (rdReg rs))) live := by
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp lookup
  have eq : enc = edgeBytes p xs ys pc dest (info.falls bi tgt) := by
    cases e : info.falls bi tgt <;>
      simp only [Arm64.emitTermSlot?,actual,lt,↓reduceDIte,formal,Option.getD_some,ordinary,e,
        Bool.false_eq_true,↓reduceIte,label,Option.some.injEq] at emitted <;>
      rw [← emitted] <;> simp [edgeBytes,e]
  rw [eq] at bytes
  exact edge_steps bound small edge before frame target bytes

end Control
end Sinter.Assurance
