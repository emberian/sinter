/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Infer

/-! The ordinary unary tail relay allocates one frame to save the
descriptor register. It restores this register and SP before branching.
All offsets below are relative to the complete emitted code image. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Sinter.Assurance.Native.ArmLoader.Relay
open Sinter.Ir Sinter.Cert Sinter.Backend

inductive Op where
  | down | save | pin | pass | restore | up
  | jump (disp : BitVec 26)

def Op.inst : Op → ArmInst
  | .down => .DPI (.Add_sub_imm {sf := 1, op := 1,S := 0,sh := 0,imm12 := 64,Rn := 31,Rd := 31})
  | .up => .DPI (.Add_sub_imm {sf := 1, op := 0,S := 0,sh := 0,imm12 := 64,Rn := 31,Rd := 31})
  | .save => .LDST (.Reg_unsigned_imm {size := 3,V := 0,opc := 0,imm12 := 2,Rn := 31,Rt := 19})
  | .restore => .LDST (.Reg_unsigned_imm {size := 3,V := 0,opc := 1,imm12 := 2,Rn := 31,Rt := 19})
  | .pin => mov 19 0
  | .pass => mov 0 19
  | .jump disp => Cfg.A.jumpInst disp

abbrev Bank := BitVec 5 → Address
def set (g : Bank) (j : BitVec 5) (v : Address) : Bank := fun i => if i = j then v else g i

def Op.regs (g : Bank) (m : _root_.Memory) : Op → Bank
  | .down => set g 31 (g 31 - 64)
  | .up => set g 31 (g 31 + 64)
  | .pin => set g 19 (g 0)
  | .pass => set g 0 (g 19)
  | .restore => set g 19 (m.read_bytes 8 (g 31 + 16))
  | _ => g

def Op.mem (g : Bank) (m : _root_.Memory) : Op → _root_.Memory
  | .save => m.write_bytes 8 (g 31 + 16) (g 19)
  | _ => m

def Op.dest (pc : Address) : Op → Address
  | .jump d => pc + (d ++ 0#2).signExtend 64
  | _ => pc + 4

def Op.safe (top : Address) (g : Bank) : Op → Prop
  | .save => (g 31).toNat % 16 = 0 ∧ (g 31).toNat + 24 ≤ top.toNat
  | .restore => (g 31).toNat % 16 = 0
  | _ => True

private theorem gput (s : ArmState) (i j : BitVec 5) (x : Address) :
    r (.GPR i) (w (.GPR j) x s) = if i = j then x else r (.GPR i) s := by
  split
  · subst j; exact r_of_w_same
  · exact r_of_w_different (by simp [*])

variable {s t u : ArmState} {code : ByteArray} {pc : Address} {vs : Arenas} {top : Address}

private theorem Op.run (op : Op) (h : ReadyAt code s pc) (fits : op.safe top (G s)) :
    let t := exec_inst op.inst s
    ReadyAt code t (op.dest pc) ∧ G t = op.regs (G s) s.mem ∧
    t.mem = op.mem (G s) s.mem ∧ ∀ j, read_sfp 64 j t = read_sfp 64 j s := by
  have err := h.ok
  have pos := h.pos
  unfold read_err at err
  unfold read_pc at pos
  have align : (G s 31).toNat % 16 = 0 → CheckSPAlignment s :=
    fun ha => aligned (G s 31).isLt ha (by simp)
  dsimp only
  cases op
  case' save => have al := align fits.1
  case' restore => have al := align fits
  all_goals
    refine ⟨⟨?_,?_,?_,h.room⟩,?_,?_,?_⟩
    all_goals try apply funext
    all_goals simp [Op.inst,Op.regs,Op.mem,Op.dest,set,mov,Cfg.A.jumpInst,exec_inst,
      state_simp_rules,minimal_theory,bitvec_rules,h.prog,G,gput,
      Memory.State.read_mem_bytes_eq_mem_read_bytes,relocate,BitVec.add_assoc, *]

  intro i
  rw [Memory.write_mem_bytes_eq_mem_write_bytes]

private theorem footprint (op : Op) (fits : op.safe top (G s))
    (mem : t.mem = op.mem (G s) s.mem) : Footprint arm vs top s t := by
  cases op <;> try exact A.unchanged mem
  have range := fits.2
  have := top.isLt
  have bound : (G s 31 + 16).toNat = (G s 31).toNat + 16 := by
    rw [BitVec.toNat_add]
    change ((G s 31).toNat + 16) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine A.store (addr := G s 31 + 16) (n := 8) (val := G s 19) mem ?_ ?_
  · change G s 31 ≤ _
    rw [BitVec.le_def,bound]; omega
  · rw [bound]; omega

def check (code : ByteArray) (target : Address) : Address → List Op → Bool
  | pc, [] => pc == target
  | pc, op::ops => indexed code pc op.inst && check code target (op.dest pc) ops

def Effect (top : Address) (out : Bank) (after : _root_.Memory) :
    Bank → _root_.Memory → List Op → Prop
  | g, m, [] => g = out ∧ m = after
  | g, m, op::ops =>
    op.safe top g ∧ Effect top out after (op.regs g m) (op.mem g m) ops

theorem execute {ops : List Op} {dest : Address} {out : Bank} {after : _root_.Memory}
    (ready : ReadyAt code s pc) (bs : check code dest pc ops = true)
    (effect : Effect top out after (G s) s.mem ops) :
    ∃ t, Path arm vs top s t ∧ ReadyAt code t dest ∧ G t = out ∧ t.mem = after ∧
      ∀ j, read_sfp 64 j t = read_sfp 64 j s := by
  induction ops generalizing pc s with
  | nil =>
    have eq : pc = dest := beq_iff_eq.mp bs
    exact ⟨s,.stop ready.ok,eq ▸ ready,effect.1,effect.2,fun _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨word,rest⟩ := Bool.and_eq_true_iff.mp bs
    obtain ⟨fits,tail⟩ := effect
    obtain ⟨next,regs,mem,vec⟩ := op.run ready fits
    rw [← regs,← mem] at tail
    obtain ⟨t,path,last,g,m,v⟩ := ih next rest tail
    exact ⟨t,.cons ready.ok (ready.exec word) (footprint op fits mem) path,last,g,m,
      fun j => (v j).trans (vec j)⟩

def relay (d : BitVec 26) : List Op := [.down,.save,.pin,.pass,.restore,.up,.jump d]

def validates (code : ByteArray) (entry target : Nat) :=
  let d := (Slab.baReadU32LE code (entry+24)).toBitVec.setWidth 26
  decide (entry < code.size) &&
    check code (BitVec.ofNat 64 target) (BitVec.ofNat 64 entry) (relay d)

def slot (sp : Address) := sp - 64 + 16

theorem slot_bound (sp : Address) (room : 64 ≤ sp.toNat) :
    (slot sp).toNat = sp.toNat - 48 := by
  rw [slot,BitVec.toNat_add,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact room)]
  change (sp.toNat - 64 + 16) % 2^64 = _
  have := sp.isLt
  omega

theorem effect (g : Bank) (m : _root_.Memory) (d : BitVec 26)
    (room : 64 ≤ (g 31).toNat) (al : (g 31).toNat % 16 = 0) :
    Effect (g 31) g (m.write_bytes 8 (slot (g 31)) (g 19)) g m (relay d) := by
  have low : (g 31 - 64).toNat = (g 31).toNat - 64 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact room)
  have aligned : (g 31 - 64).toNat % 16 = 0 := by omega
  have below : (g 31 - 64).toNat + 24 ≤ (g 31).toNat := by omega
  have bound : (slot (g 31)).toNat + 8 ≤ 2^64 := by
    rw [slot_bound _ room]
    have := (g 31).isLt
    omega
  have same := Compositional.mem_read8_write8_same m _ (g 19) bound
  unfold slot at same ⊢
  refine ⟨trivial,⟨aligned,below⟩,trivial,trivial,aligned,trivial,trivial,?_,rfl⟩
  change set (set (set (set (set g 31 (g 31 - 64)) 19 (g 0)) 0 (g 0)) 19
    ((m.write_bytes 8 (g 31 - 64 + 16) (g 19)).read_bytes 8 (g 31 - 64 + 16))) 31
    (g 31 - 64 + 64) = g
  rw [same,BitVec.sub_add_cancel]
  funext j
  by_cases h : j = 31
  · subst j; rfl
  by_cases i : j = 19
  · subst j; rfl
  by_cases k : j = 0
  · subst j; rfl
  simp only [set,ite_eq_right h,ite_eq_right i,ite_eq_right k]

private theorem preserve {L : Layout} (p : L.Placed) (iso : LogicalRelation.Isolated L.vs)
    (room : 64 ≤ L.reserve) (data : Contents (ARead s) L.vs)
    {x : Address} (mem : t.mem = s.mem.write_bytes 8 (slot L.sp) x) :
    Contents (ARead t) L.vs := by
  intro i v hv j b hb
  have top := L.sp.isLt
  have base : L.reserve ≤ L.sp.toNat := p.2.1
  have bound := (iso i v hv).2.1
  have apart := p.2.2.window.2 i v hv
  simp only [Placement.Span.apart] at apart
  have byte := (getElem?_eq_some_iff.mp hb).choose
  have word := slot_bound L.sp (by omega)
  have pos : (BitVec.ofNat 64 (v.basePtr.toNat + j)).toNat = v.basePtr.toNat + j :=
    Nat.mod_eq_of_lt (by omega)
  refine Eq.trans ?_ (data i v hv j b hb)
  change t.mem.read_bytes 1 _ = s.mem.read_bytes 1 _
  rw [mem,Compositional.mem_read_write_disjoint _ 8 1 _ _ _ (by decide) (by decide)
    (by omega) (by omega) (by omega)]

/-- A chain reuses the same 64-byte interval. The write to its save
slot is preserved in the actual history, even though the caller's
registers and arena bytes agree at the next entry. -/
theorem transfer {L : Layout} {entry target : Nat}
    (p : L.Placed) (iso : LogicalRelation.Isolated L.vs) (room : 64 ≤ L.reserve)
    (unary : L.args.length = 1) (atEntry : Arrival L entry s)
    (ok : validates L.code entry target = true) :
    ∃ t, Path arm L.vs (arm.sp L.state) s t ∧ Arrival L target t := by
  have sp : G s 31 = L.sp := by rw [atEntry.regs]; with_unfolding_all rfl
  have low : 64 ≤ (G s 31).toNat := by rw [sp]; exact Nat.le_trans room p.2.1
  obtain ⟨_,bs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨t,path,ready,regs,mem,vec⟩ := execute (vs := L.vs)
    atEntry.ready bs (effect _ _ _ low atEntry.stack.align)
  rw [sp] at path mem
  refine ⟨t,?_,ready,regs.trans atEntry.regs,fun j => (vec j).trans (atEntry.vec j),
    preserve p iso room atEntry.data mem,?_,?_⟩
  · with_unfolding_all exact path
  · rw [regs]; exact atEntry.stack.align
  · intro j hj; omega

end Sinter.Assurance.Native.ArmLoader.Relay
