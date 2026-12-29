/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgMoves
import Sinter.Cert.CfgX86Cmp

/-!
# Fused comparison and branch

Use slot 15 of the certificate file for ZF or Z. It is outside the
caller-saved allocation pool. Ordinary instructions see an unknown value
there and discard the flag afterwards. Only CMP can introduce a symbolic
flag, and only a real conditional jump can consume it.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Sinter.Cert.Cfg.Flags
open Sinter.Ir Sinter.Backend Compositional ZellicX86

inductive Ins (I D : Type) where
  | ordinary (i : I)
  | cmp (a b : Reg)
  | jump (eq taken : Bool) (disp : D)

variable {I D S : Type}

def forget (x : Bank) := writes x 15 none
def view (f : File) (zero : Bool) : File :=
  fun r => if r = 15 then (if zero then 1 else 0) else f r

theorem hide {x : Bank} {ρ : Values} {f : File} {z : Bool}
    (h : Holds ρ x (view f z)) : Holds ρ (forget x) f := by
  intro r e he
  by_cases eq : r = 15
  · simp [forget,writes,eq] at he
  · simp only [forget,writes,eq,↓reduceIte] at he
    simpa [view,eq] using h _ _ he

theorem showRegs {x : Bank} {ρ : Values} {f : File} (z : Bool)
    (h : Holds ρ x f) : Holds ρ (forget x) (view f z) :=
  h.write (by intro _ he; contradiction) (by intro r ne; simp [view,ne])

structure Ops (I D : Type) where
  base : ISA I
  cmp : ByteArray → Addr → Reg → Reg → Option Addr
  jump : ByteArray → Addr → Bool → Bool → D → Option Addr

def isa (a : Ops I D) : ISA (Ins I D) where
  base := a.base.base
  args := forget a.base.args
  ret := a.base.ret
  step := fun code c u i =>
    match i with
    | .ordinary op =>
      (a.base.step code c ⟨u.addr,forget u.bank⟩ op).map fun v => ⟨v.addr,forget v.bank⟩
    | .cmp r q =>
      let x := forget u.bank
      (a.cmp code u.addr r q).map fun pc =>
        ⟨pc,writes x 15 (do return .cmp .eq false (← x r) (← x q))⟩
    | .jump eq taken disp =>
      if checksGuard u.bank 15 (if taken then eq else !eq) c then
        (a.jump code u.addr eq taken disp).map fun pc => ⟨pc,forget u.bank⟩
      else none

structure Effects {code : ByteArray} (a : Ops I D) (m : Semantics a.base code S) where
  zero : S → Bool
  cmp : ∀ {s p q r b}, m.ready s p → a.cmp code p r b = some q →
    ∃ t, m.reach s t ∧ m.ready t q ∧ m.file t = m.file s ∧
      (if zero t then 1 else 0) = evalCmp .eq false (m.file s r) (m.file s b)
  jump : ∀ {s p q eq taken d}, m.ready s p → a.jump code p eq taken d = some q →
    zero s = (if taken then eq else !eq) →
    ∃ t, m.reach s t ∧ m.ready t q ∧ m.file t = m.file s

def lift {code : ByteArray} {a : Ops I D} (m : Semantics a.base code S) (e : Effects a m) :
    Semantics (isa a) code S where
  entry := m.entry
  reach := m.reach
  refl := m.refl
  trans := m.trans
  ready := m.ready
  file := fun s => view (m.file s) (e.zero s)
  final := m.final
  start := fun args h => ⟨(m.start args h).1,showRegs _ (m.start args h).2⟩
  finish := fun h ok => m.finish h ok
  advance := by
    intro s c u i v ρ hs hc hg ok
    have raw := hide hg
    cases i with
    | ordinary i =>
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨t,rt,ht,gt⟩ := m.advance (u := ⟨u.addr,forget u.bank⟩) (v := w) hs hc raw hw
      exact ⟨t,rt,ht,showRegs _ gt⟩
    | cmp r b =>
      obtain ⟨pc,addr,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨t,rt,ht,files,flag⟩ := e.cmp hs addr
      refine ⟨t,rt,ht,raw.write ?_ ?_⟩
      · intro z hz
        simp only [bind,Option.bind_eq_some_iff,pure] at hz
        obtain ⟨l,hl,y,hy,eq⟩ := hz
        cases eq
        rw [Term.val,← raw _ _ hl,← raw _ _ hy]
        exact flag
      · intro j ne
        simp [view,ne,files]
    | jump eq taken d =>
      dsimp only [isa] at ok
      by_cases test : checksGuard u.bank 15 (if taken then eq else !eq) c = true
      case neg => simp [test] at ok
      simp only [test,↓reduceIte] at ok
      obtain ⟨pc,addr,rfl⟩ := Option.map_eq_some_iff.mp ok
      have flag := Holds.test hg hc test
      have z : e.zero s = (if taken then eq else !eq) := by
        cases he : e.zero s <;> simpa [view,he] using flag
      obtain ⟨t,rt,ht,files⟩ := e.jump hs addr z
      refine ⟨t,rt,ht,?_⟩
      rw [files]
      intro j term hj
      by_cases ne : j = 15
      · simp [forget,writes,ne] at hj
      · simpa [view,ne] using raw j term hj

def xOps : Ops X.Ins X.Rel where
  base := X.isa
  cmp := fun code pc r b =>
    if X.loaded code pc (X.cmpBytes false r b) then some (pc.add 3) else none
  jump := fun code pc eq taken off =>
    let bs := X.jcc (X.ccOf (!eq)) off
    let next := pc.add bs.length
    let dst := next + X.delta off
    if X.loaded code pc bs && dst.canonical X.prof.feat.la57 then
      some (if taken then dst else next)
    else none

def xEffects (code : ByteArray) (o : Oracle) : Effects xOps (X.machine code o) where
  zero := fun p => p.1.cpu.rflags.zf
  cmp := by
    intro s p q r b h ok
    change X.Ready code s.1 p at h
    obtain ⟨bs,rfl⟩ := X.checked ok
    obtain ⟨t,rt,g,v⟩ := X.one (X.compareRegs h.tf .eq false r b (h.bytes bs)) o s.2
    rw [h.rip] at g
    refine ⟨t,rt,h.next g rfl rfl,?_,?_⟩
    · change X.file t.1 = X.file s.1
      unfold X.file
      rw [g.gprs_eq]
    · apply UInt64.eq_of_toBitVec_eq
      rw [apply_ite UInt64.toBitVec]
      exact v
  jump := by
    intro s p q eq taken d h ok flag
    change X.Ready code s.1 p at h
    obtain ⟨ck,rfl⟩ := X.checked ok
    obtain ⟨bs,can⟩ := Bool.and_eq_true_iff.mp ck
    rw [← h.rip] at can
    obtain ⟨t,rt,g⟩ := X.one (X.conditional h.tf (X.ccOf (!eq)) d (h.bytes bs) can) o s.2
    have cond : {s.1.cpu.rflags with rf := false}.cond (X.ccOf (!eq)).code = taken := by
      cases eq <;> cases taken <;> simp [X.ccOf,Trjitt.Emit.X64Encoder.X64Cond.code,Rflags.cond,flag]
    rw [cond,h.rip] at g
    refine ⟨t,rt,h.next g rfl rfl,?_⟩
    change X.file t.1 = X.file s.1
    unfold X.file
    rw [g.gprs_eq]

def cmpInst (a b : Reg) : ArmInst :=
  .DPR (.Add_sub_shifted_reg {sf := 1, op := 1, S := 1, shift := 0, Rm := A.name b, imm6 := 0, Rn := A.name a, Rd := 31})

def bCond (eq : Bool) (d : BitVec 19) : ArmInst :=
  .BR (.Cond_branch_imm {imm19 := d, o0 := 0, cond := if eq then 0 else 1})

def aOps : Ops A.Ins (BitVec 19) where
  base := A.isa
  cmp := fun code pc a b =>
    if A.loaded code pc (cmpInst a b) then some (pc + 4) else none
  jump := fun code pc eq taken d =>
    if A.loaded code pc (bCond eq d) then
      some (if taken then pc + (d ++ 0#2).signExtend 64 else pc + 4)
    else none

def z (s : ArmState) := decide (read_flag .Z s = 1)

theorem armCmp (s : ArmState) (a b : Reg) :
    exec_inst (cmpInst a b) s = write_pstate
      (AddWithCarry (A.get s a) (~~~A.get s b) 1#1).2 (write_pc (read_pc s + 4) s) := by
  simp [cmpInst,exec_inst,DPR.exec_add_sub_shifted_reg,write_gpr_zr,read_gpr_zr,A.name_ne,
    A.get,read_gpr,shift_reg,decode_shift,BitVec.zero]

theorem zEq (s : ArmState) (a b : Reg) :
    (if z (exec_inst (cmpInst a b) s) then 1 else 0) =
      evalCmp .eq false (A.file s a) (A.file s b) := by
  rw [armCmp]
  let x := A.get s a
  let y := A.get s b
  have ze : (AddWithCarry x (~~~y) 1#1).2.z =
      (if (AddWithCarry x (~~~y) 1#1).1 = 0 then 1 else 0) := by rfl
  have eq : (x-y = 0) ↔ (x == y) = true := by
    rw [← Trjitt.Tactics.ZellicX86Sim.bitvec_sub_eq_zero_iff,beq_iff_eq]
  have h : read_flag .Z (write_pstate (AddWithCarry x (~~~y) 1#1).2
      (write_pc (read_pc s + 4) s)) = (if x == y then 1 else 0) := by
    simp [read_flag,write_pstate,state_simp_rules,ze,fst_AddWithCarry_eq_sub_neg,BitVec.not_not,eq]
    have iff : x - y = 0#64 ↔ x = y := eq.trans beq_iff_eq
    simp only [iff]
  unfold z
  rw [h]
  change (if decide ((if x == y then 1#1 else 0) = 1) then 1 else 0 : UInt64) =
    (if x == y then 1 else 0)
  cases x == y <;> rfl

theorem armBranch (s : ArmState) (eq taken : Bool) (d : BitVec 19)
    (hf : z s = (if taken then eq else !eq)) :
    exec_inst (bCond eq d) s = write_pc
      (if taken then read_pc s + (d ++ 0#2).signExtend 64 else read_pc s + 4) s := by
  cases eq <;> cases taken <;>
    simp [bCond,exec_inst,BR.exec_cond_branch_imm,BR.Cond_branch_imm_inst.condition_holds,
      BR.Cond_branch_imm_inst.branch_taken_pc,z,BitVec.lsb] at hf ⊢ <;> simp [hf]

def aEffects (code : ByteArray) : Effects aOps (A.machine code) where
  zero := z
  cmp := by
    intro s p q a b h ok
    change A.Ready code s p at h
    obtain ⟨bs,rfl⟩ := X.checked ok
    refine ⟨stepi s,⟨1,rfl⟩,?_,?_,?_⟩
    · rw [h.exec bs,armCmp]
      change A.Ready _ _ _
      have he := h.err
      unfold read_err at he
      constructor <;> simp [state_simp_rules,h.sp,h.fp,h.lr,h.program,he] <;> exact h.pos
    · rw [h.exec bs,armCmp]
      change A.file _ = A.file s
      funext i
      simp [A.file,A.get,state_simp_rules]
    · rw [h.exec bs]
      exact zEq s a b
  jump := by
    intro s p q eq taken d h ok hf
    change A.Ready code s p at h
    obtain ⟨bs,rfl⟩ := X.checked ok
    refine ⟨stepi s,⟨1,rfl⟩,?_⟩
    rw [h.exec bs,armBranch s eq taken d hf,h.pos]
    exact h.setPC _

#trjitt_verify_axioms lift
#trjitt_verify_axioms xEffects
#trjitt_verify_axioms aEffects
end Sinter.Cert.Cfg.Flags
