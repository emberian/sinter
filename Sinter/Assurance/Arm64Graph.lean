/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.BodyControl
import Sinter.Assurance.Arm64Alu
import Sinter.Cert.ModuleEntry

/-! ARM body paths. A conditional dispatch and the moves of the selected
edge are one SSA step. Register and spill cycles use the actual scheduler. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
namespace Sinter.Assurance.ArmGraph
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional
open Sinter.Cert.IsaSimulation Sinter.Cert.Cfg Body

structure Sites where
  addr : Point → Nat
  live : Point → List VReg

variable {p : AllocPlan} {fb pc dest : Nat} {init s t : ArmState} {G : Sites}
  {a : Point} {fn : SinterFunc} {m : SinterModule} {st st' : ExecState} {fi : UInt16}
  {live : List VReg} {tgt off : UInt16} {cnt : UInt8}

/-- Replay bounds the register bank and slot indices. The scalar template
additionally needs a word-only allocation and space in the current frame. -/
theorem frame_bounds (alloc : checkAllocNonAliasing fn p 16 16 = true)
    (scalar : ∀ v, (p.locOf v).isSimd = false)
    (room : ∀ i : UInt16, i < p.numSpills → 64 + 8 * i.toNat + 8 ≤ fb) : ScalarLocs p fb := by
  unfold checkAllocNonAliasing checkStorage at alloc
  simp only [Id.run,pure,Pure.pure] at alloc
  split at alloc <;> try contradiction
  split at alloc <;> try contradiction
  rename_i h
  simp only [Bool.not_eq_true',Bool.not_eq_false] at h
  clear alloc
  intro v
  have sc := scalar v
  by_cases lt : v.toNat < p.locs.size
  · have hv := List.all_eq_true.mp h p.locs[v.toNat] (by
      exact Array.mem_toList_iff.mpr (Array.getElem_mem lt))
    simp only [AllocPlan.locOf,dite_eq_left lt] at sc ⊢
    cases e : p.locs[v.toNat] <;> rw [e] at hv sc <;>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hv ⊢ <;>
      first | contradiction | trivial | exact hv.2 | exact ⟨hv,room _ hv⟩
  · simp [AllocPlan.locOf,lt]

theorem resetFrame (h : ArmMoves.Frame p fb init pc s) :
    ArmMoves.Frame p fb s pc s :=
  ⟨h.ok,h.pos,rfl,h.sp,h.fp,rfl,fun _ _ => rfl⟩

theorem composeFrame (h : ArmMoves.Frame p fb init pc s)
    (k : ArmMoves.Frame p fb s dest t) : ArmMoves.Frame p fb init dest t :=
  ⟨k.ok,k.pos,k.prog.trans h.prog,k.sp,k.fp,k.lr.trans h.lr,
    fun j hj => (k.reserved j hj).trans (h.reserved j hj)⟩

def branchAddr (pc dest : Nat) (nz taken : Bool) := if taken = nz then dest else pc + 4

theorem test_edge {i : UInt8} {c : VReg} {nz : Bool}
    (h : ArmMoves.Frame p fb init pc s)
    (input : ArmLive p s st.regs live) (mem : c ∈ live) (loc : p.locOf c = .physGpr i)
    (bytes : ArmBytesAt init pc
      (Encoding.word (Control.testWord (Arm64.physGprOf i) nz ((dest : Int) - pc))).view)
    (al : pc % 4 = dest % 4) (lo : pc ≤ dest + 1048576) (hi : dest < pc + 1048576) :
    ArmMoves.Frame p fb init (branchAddr pc dest nz (rdReg st.regs c != 0)) (stepi s) ∧
    ArmLive p (stepi s) st.regs live := by
  have eq : (Arm64.physGprOf i).toBitVec.setWidth 5 = BitVec.ofNat 5 (Arm64.physGprOf i).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have read := input c mem
  simp only [locValArm64,loc] at read
  split at read <;> try contradiction
  have val := Option.some.inj read
  have step := Control.test s _ nz pc dest (arm_physGprOf_lt_31 i) h.ok h.pos
    (bytes.of_program_eq h.prog).single_wBytes al lo hi
  rw [eq,val] at step
  change stepi s = write_pc (BitVec.ofNat 64 (branchAddr pc dest nz (rdReg st.regs c != 0))) s at step
  rw [step]
  constructor
  · obtain ⟨e,_,g,b,f,l,r⟩ := h
    unfold read_err at e
    constructor <;> simp only [state_simp_rules,minimal_theory,e,g,b,f,l,r] <;> assumption
  · intro v hv
    refine Eq.trans ?_ (input v hv)
    unfold locValArm64
    cases p.locOf v <;> simp [state_simp_rules,minimal_theory]

inductive Arc (init : ArmState) (fn : SinterFunc) (p : AllocPlan) (G : Sites)
    (live : List VReg) (pc : Nat) (tgt off : UInt16) (cnt : UInt8) : Prop where
  | mk {xs ys dst fall} : Transfer fn tgt off cnt xs ys dst →
      xs.length = ys.length → (ys.map p.locOf).Nodup →
      (∀ v ∈ G.live dst, p.locOf v ≠ .erased) →
      (∀ v ∈ G.live dst, v ∉ ys → p.locOf v ∉ ys.map p.locOf) →
      xs ++ (G.live dst).filter (fun v => !ys.contains v) ⊆ live →
      Control.Target (pc + (Arm64.emitParallelMoves p p xs ys).length) (G.addr dst) fall →
      ArmBytesAt init pc (Control.edgeBytes p xs ys pc (G.addr dst) fall).view →
      Arc init fn p G live pc tgt off cnt

structure AtSite (init : ArmState) (fn : SinterFunc) (p : AllocPlan) (fb : Nat) (G : Sites)
    (fi : UInt16) (st : ExecState) (s : ArmState) : Prop where
  func : st.funcId = fi
  size : st.regs.size = fn.numRegs.toNat
  frame : ArmMoves.Frame p fb init (G.addr (point st)) s
  regs : ArmLive p s st.regs (G.live (point st))

theorem Arc.run (arc : Arc init fn p G live pc tgt off cnt)
    (frame : ArmMoves.Frame p fb init pc s) (input : ArmLive p s st.regs live)
    (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (func : st.funcId = fi) (sz : st.regs.size = fn.numRegs.toNat)
    (source : ∀ {xs ys dst}, Transfer fn tgt off cnt xs ys dst → st' = arrive st dst xs ys) :
    Arm64Reach s (AtSite init fn p fb G fi st') := by
  cases arc with
  | @mk xs ys dst fall edge arity nd placed apart before target bytes =>
    rw [source edge]
    have e : Control.Edge p st.regs xs ys (G.live dst) :=
      ⟨arity,nd,by rw [sz]; exact edge.bound,placed,apart⟩
    apply (Control.edge_steps bound small e (fun v hv => input v (before hv))
      (resetFrame frame) target (bytes.of_program_eq frame.prog)).mono
    rintro u ⟨post,out⟩
    exact ⟨func,(edge.models sz).1,composeFrame frame post,out⟩

inductive Site (init : ArmState) (fn : SinterFunc) (p : AllocPlan) (G : Sites)
    (a : Point) : SinterSlot → Prop where
  | data {op : A.Bin} {dst x : VReg} {y : Alu.Right} :
      dst.toNat < fn.numRegs.toNat →
      (dst ∈ G.live ⟨a.block,a.pc+1⟩ → p.locOf dst ≠ .erased) →
      (∀ v ∈ G.live ⟨a.block,a.pc+1⟩, v ≠ dst → p.locOf v ≠ p.locOf dst) →
      x :: (y.uses ++ (G.live ⟨a.block,a.pc+1⟩).filter (· != dst)) ⊆ G.live a →
      ArmBytesAt init (G.addr a) (Alu.template p op dst x y).view →
      G.addr ⟨a.block,a.pc+1⟩ = G.addr a + (Alu.template p op dst x y).length →
      Site init fn p G a (Alu.slot op dst x y)
  | jump {t o n tok} : Arc init fn p G (G.live a) (G.addr a) t o n →
      Site init fn p G a (.br t o n tok)
  | cond {c tb ta tn fb fa fn' tok i nz} {dest : Nat} :
      c ∈ G.live a → p.locOf c = .physGpr i →
      ArmBytesAt init (G.addr a)
        (Encoding.word (Control.testWord (Arm64.physGprOf i) nz ((dest : Int) - G.addr a))).view →
      G.addr a % 4 = dest % 4 → G.addr a ≤ dest + 1048576 → dest < G.addr a + 1048576 →
      Arc init fn p G (G.live a) (branchAddr (G.addr a) dest nz true) tb ta tn →
      Arc init fn p G (G.live a) (branchAddr (G.addr a) dest nz false) fb fa fn' →
      Site init fn p G a (.brCond c tb ta tn fb fa fn' tok)

def Covered (init : ArmState) (fn : SinterFunc) (p : AllocPlan) (G : Sites) (a : Point) :=
  a.block.toNat < fn.blocks.size ∧ ∃ sl, fn.getSlot? a.pc.toNat = some sl ∧ Site init fn p G a sl

theorem arithmetic {op : A.Bin} {dst x : VReg} {y : Alu.Right}
    (atFn : m.funcs[st.funcId.toNat]? = some fn) (bound : st.blkId.toNat < fn.blocks.size)
    (slot : fn.getSlot? st.pc.toNat = some (Alu.slot op dst x y)) :
    stepState m st = some (.next {st with
      pc := st.pc + 1,
      regs := wrReg st.regs dst (Alu.value op (rdReg st.regs x) (y.val st.regs))}) := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atFn
  have hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by rw [eq]; exact bound
  unfold stepState stepWith
  rw [dite_eq_left lt,dite_eq_left hb,eq,slot]
  cases y with
  | reg v => simp only [Alu.slot,Alu.Right.val,Alu.result]
  | imm n =>
    simp only [Alu.slot,Alu.Right.val,Int32.toBitVec_ofBitVec,Alu.result,sext]

theorem site_step (atFn : m.funcs[fi.toNat]? = some fn)
    (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (cert : Covered init fn p G (point st)) (step : stepState m st = some (.next st'))
    (h : AtSite init fn p fb G fi st s) :
    Arm64Reach s (AtSite init fn p fb G fi st') := by
  obtain ⟨blk,sl,slot,site⟩ := cert
  rw [← h.func] at atFn
  change st.blkId.toNat < fn.blocks.size at blk
  change fn.getSlot? st.pc.toNat = some sl at slot
  cases site with
  | @data op dst x y lt used apart sub bytes pc =>
    have eq := arithmetic atFn blk slot
    rw [step] at eq
    rw [StepOutcome.next.inj (Option.some.inj eq)]
    apply (Alu.simulates_body_slot_arm64 (rs := st.regs)
      (Alu.emit fn p #[] _ op dst x y) bound small h.frame
      (by rw [h.size]; exact lt) used apart (fun v hv => h.regs _ (sub hv))
      (bytes.of_program_eq h.frame.prog)).mono
    rintro u ⟨frame,regs⟩
    rw [← pc] at frame
    exact ⟨h.func,(wrReg_size ..).trans h.size,frame,regs⟩
  | jump arc =>
    exact arc.run h.frame h.regs bound small h.func h.size
      (fun edge => StepOutcome.next.inj (Option.some.inj (step.symm.trans (edge.jump atFn blk slot))))
  | @cond c tb ta tn f fa fn' tok i nz dest mem loc bytes al lo hi yes no =>
    obtain ⟨frame,regs⟩ := test_edge (dest := dest) (nz := nz) (st := st) h.frame h.regs mem loc bytes al lo hi
    apply (Arm64Reach.one (s := s) (P := fun t => t = stepi s) rfl).trans
    rintro _ rfl
    cases val : rdReg st.regs c != 0 with
    | true =>
      rw [val] at frame
      exact yes.run frame regs bound small h.func h.size (fun edge =>
        StepOutcome.next.inj (Option.some.inj (step.symm.trans
          (conditional_source atFn blk slot (by rw [val]; rfl) edge))))
    | false =>
      rw [val] at frame
      exact no.run frame regs bound small h.func h.size (fun edge =>
        StepOutcome.next.inj (Option.some.inj (step.symm.trans
          (conditional_source atFn blk slot (by rw [val]; rfl) edge))))

theorem path_checked {w : Arm64.Arm64ModWitness} {code : ByteArray} {n : Nat}
    (checked : checkNativeModuleArm64 m code w = true) (image : init.program = Scalar.armImage code)
    (atFn : m.funcs[fi.toNat]? = some fn) (plan : p = w.funcs[fi.toNat]!.alloc)
    (scalar : ∀ v, (p.locOf v).isSimd = false)
    (room : ∀ i : UInt16, i < p.numSpills → 64 + 8 * i.toNat + 8 ≤ fb) (small : fb ≤ 4080)
    (path : Path m (Covered init fn p G) n st st') (h : AtSite init fn p fb G fi st s) :
    Arm64Reach s fun t => AtSite init fn p fb G fi st' t ∧ t.program = Scalar.armImage code := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atFn
  have alloc := (checkNativeModuleArm64_sound _ _ _ checked).2.2.2.2.2.1 fi.toNat lt
  rw [getElem!_pos m.funcs fi.toNat lt,eq,← plan] at alloc
  have bound := frame_bounds alloc scalar room
  induction path generalizing s with
  | stop => exact .refl ⟨h,h.frame.prog.trans image⟩
  | next cert step _ ih =>
    apply (site_step atFn bound small cert step h).trans
    exact fun _ inv => ih inv

end Sinter.Assurance.ArmGraph
