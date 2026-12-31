/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Loaded
import Sinter.Assurance.NativeEdges
import Sinter.Assurance.NativeCalls

/-! A graph certificate uses offsets in the emitted image. Arm.Exec runs
at the mapped address. Relative branches commute with this translation.
Every simulated instruction also preserves the caller's protected state
and contributes an actual edge to the monitored execution. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Sinter.Assurance.Native.ArmLoader
open Sinter.Ir Sinter.Cert Sinter.Backend Cfg
open Sinter.Cert.Cfg.A

variable {code : ByteArray} {s t u : ArmState} {pc : Address}

def relocate (p : Address) := BitVec.ofNat 64 aBase + p

private theorem member {xs : Program} {raw : BitVec 32} (h : xs.find? pc = some raw) :
    (pc,raw) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    unfold Map.find? at h
    split at h
    · cases h; simp [*]
    · exact List.mem_cons_of_mem _ (ih h)

structure ReadyAt (code : ByteArray) (s : ArmState) (pc : Address) : Prop where
  ok : read_err s = .None
  pos : read_pc s = relocate pc
  prog : s.program = program code
  room : aBase + code.size ≤ 2^64

theorem ReadyAt.exec (h : ReadyAt code s pc) {i : ArmInst} (ok : loaded code pc i = true) :
    stepi s = exec_inst i s := by
  obtain ⟨raw,lookup,dec⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true ok)
  have mem := member lookup
  simp only [Scalar.armImage,List.mem_map,List.mem_range,Prod.mk.injEq] at mem
  obtain ⟨j,bound,rfl,rfl⟩ := mem
  apply stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ h.ok h.pos _ dec
  rw [relocate,← BitVec.ofNat_add]
  exact fetch h.prog h.room j (by omega)

/-- A register-only path preserves all the platform and callee saves,
including the link register. The path is composable even before choosing
an enclosing call's stack top. -/
structure Segment (s t : ArmState) : Prop where
  path : ∀ vs top, arm.valid s → Path arm vs top s t
  mem : t.mem = s.mem
  gpr : ∀ j : BitVec 5, 18 ≤ j.toNat → G t j = G s j
  vec : ∀ j, read_sfp 64 j t = read_sfp 64 j s

theorem Segment.refl (s) : Segment s s :=
  ⟨fun _ _ ok => .stop ok,rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem Segment.trans (h : Segment s t) (k : Segment t u) : Segment s u := by
  refine ⟨?_,k.mem.trans h.mem,fun j hj => (k.gpr j hj).trans (h.gpr j hj),
    fun j => (k.vec j).trans (h.vec j)⟩
  intro vs top ok
  have p := h.path vs top ok
  have valid : arm.valid t := by
    clear h k ok
    induction p with
    | stop v => exact v
    | cons _ _ _ _ ih => exact ih
  exact p.trans (k.path vs top valid)

private theorem one (step : stepi s = t) (out : read_err t = .None)
    (mem : t.mem = s.mem) (regs : ∀ j : BitVec 5, 18 ≤ j.toNat → G t j = G s j)
    (vec : ∀ j, read_sfp 64 j t = read_sfp 64 j s) : Segment s t :=
  ⟨fun _ _ ok => .one ok step (Native.A.unchanged mem) out,mem,regs,vec⟩

private theorem scalar (s : ArmState) (d : ZellicX86.Reg) (i : Data) :
    ∀ j, read_sfp 64 j (exec_inst (i.inst d) s) = read_sfp 64 j s := by
  cases i
  case' imm sub a k => cases sub
  case' bin op a b => cases op
  all_goals
    simp [Data.inst,arith,logic,product,Cfg.A.shift,exec_inst,state_simp_rules,minimal_theory,
      bitvec_rules,name_ne]

private theorem set_pc (h : ReadyAt code s pc) {q : Address}
    (step : stepi s = write_pc (relocate q) s) :
    Segment s (stepi s) ∧ ReadyAt code (stepi s) q ∧ file (stepi s) = file s := by
  have ok := h.ok
  unfold read_err at ok
  rw [step]
  refine ⟨one step ?_ ?_ ?_ ?_,⟨?_,?_,?_,h.room⟩,?_⟩
  all_goals simp [read_err,G,state_simp_rules,minimal_theory,ok,h.prog]
  funext j
  simp [file,Cfg.A.get,state_simp_rules]

private theorem branch (s : ArmState) (a : ZellicX86.Reg) (nz taken : Bool) (off : BitVec 19)
    (cond : (file s a != 0) = if taken then nz else !nz) :
    exec_inst (cb a nz off) s = write_pc
      (if taken then read_pc s + (off ++ 0#2).signExtend 64 else read_pc s + 4) s := by
  have val : (!(get s a == 0)) = (if taken then nz else !nz) := cond
  cases nz <;> cases taken <;> simp [Cfg.A.get] at val <;>
    simp [cb,exec_inst,BR.exec_compare_branch,BR.Compare_branch_inst.condition_holds,
      BR.Compare_branch_inst.branch_taken_pc,read_gpr_zr,name_ne,read_gpr,BitVec.zero,val] <;>
    (split <;> first | rfl | contradiction)

private theorem checked {α : Type} {pred : Prop} [Decidable pred] {x y : α}
    (h : (if pred then some x else none) = some y) : pred ∧ x = y := by
  by_cases hp : pred <;> simp [hp] at h
  exact ⟨hp,h⟩

theorem step_sound {a b : Cursor} {c : Guard} {i : Ins} {ρ : Values}
    (h : ReadyAt code s a.addr) (hc : Enabled ρ c) (hg : Cfg.Holds ρ a.bank (file s))
    (ok : step code c a i = some b) :
    Segment s (stepi s) ∧ ReadyAt code (stepi s) b.addr ∧ Cfg.Holds ρ b.bank (file (stepi s)) := by
  cases i with
  | set d i =>
    obtain ⟨bs,rfl⟩ := checked ok
    have inst := h.exec bs
    rw [inst]
    obtain ⟨err,pos,prog,mem,regs⟩ := i.run s d
    have out := err.trans h.ok
    refine ⟨one inst out mem ?_ (scalar s d i),⟨out,?_,prog.trans h.prog,h.room⟩,hg.write ?_ ?_⟩
    · intro j hj
      have ne : j ≠ name d := by intro e; rw [e,index] at hj; omega
      rw [G,regs,ite_eq_right ne]
    · rw [pos,h.pos,relocate,BitVec.add_assoc]; rfl
    · intro e he
      simp only [file,Cfg.A.get,regs,↓reduceIte]
      exact Data.sound hg he
    · intro j ne
      simp only [file,Cfg.A.get,regs,same,ne,↓reduceIte]
  | go off =>
    obtain ⟨bs,rfl⟩ := checked ok
    have eq : stepi s = write_pc (relocate (a.addr + (off ++ 0#2).signExtend 64)) s := by
      rw [h.exec bs]
      change write_pc (read_pc s + (off ++ 0#2).signExtend 64) s = _
      rw [h.pos,relocate,BitVec.add_assoc]; rfl
    obtain ⟨path,next,eq⟩ := set_pc h eq
    exact ⟨path,next,eq.symm ▸ hg⟩
  | branchZero r nz taken off =>
    obtain ⟨bs,rfl⟩ := checked ok
    obtain ⟨ld,guard⟩ := Bool.and_eq_true_iff.mp bs
    have eq : stepi s = write_pc (relocate
        (if taken then a.addr + (off ++ 0#2).signExtend 64 else a.addr + 4)) s := by
      rw [h.exec ld,branch _ _ nz taken off (hg.test hc guard),h.pos]
      cases taken <;> simp [relocate,BitVec.add_assoc]
    obtain ⟨path,next,eq⟩ := set_pc h eq
    exact ⟨path,next,eq.symm ▸ hg⟩


private theorem finish_step (h : ReadyAt code s pc) (ok : loaded code pc ret = true) :
    Segment s (stepi s) ∧ read_pc (stepi s) = G (stepi s) 30 ∧
      G (stepi s) 0 = (file s 0).toBitVec := by
  have eq := h.exec ok
  have err := h.ok
  unfold read_err at err
  rw [eq]
  refine ⟨one eq ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals simp [ret,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,err,G,file,Cfg.A.get,name]

/-- Certificate PCs count bytes from the start of the *entire* code
image, so the selected entry need not be the first function. -/
def arch (entry : Nat) : ISA Ins :=
  { Cfg.A.isa with base := BitVec.ofNat 64 entry
                   args := inputs [(1,0),(2,1),(3,2),(4,3),(5,4),(6,5),(7,6)] }

private theorem start (L : Layout) (p : L.Placed) (args : List UInt64) :
    ReadyAt L.code {L with args}.state (arch L.entry).base ∧
    Cfg.Holds (fun r => args[r.toNat]?.getD 0) (arch L.entry).args (file {L with args}.state) := by
    refine ⟨⟨Layout.ok _,?_,rfl,p.2.2.code.1⟩,?_⟩
    · change read_pc _ = BitVec.ofNat 64 aBase + BitVec.ofNat 64 L.entry
      rw [← BitVec.ofNat_add]
      with_unfolding_all rfl
    intro r e he
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
    have mem := lookup_mem hx
    change (r,x) ∈ ([(1,0),(2,1),(3,2),(4,3),(5,4),(6,5),(7,6)] : List (ZellicX86.Reg × VReg)) at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      with_unfolding_all rfl

def machine (L : Layout) (p : L.Placed) :
    Semantics (arch L.entry) L.code ArmState where
  entry args := {L with args}.state
  reach := Segment
  refl := Segment.refl
  trans := Segment.trans
  ready := ReadyAt L.code
  file := file
  final t v := read_pc t = G t 30 ∧ G t 0 = v.toBitVec
  start := fun args _ => start L p args
  advance := fun h hc hg ok => ⟨_,step_sound h hc hg ok⟩
  finish := fun h ok => ⟨_,finish_step h ok⟩

def accepts (entry : Nat) (code : ByteArray) (graph : Graph Ins) (m : SinterModule) :=
  decide (entry < code.size) && supportedCfgFragmentWith 255 (arch entry) code graph m

theorem execution {L : Layout} {m : SinterModule} {graph : Graph Ins} {fuel out}
    (check : accepts L.entry L.code graph m = true) (p : L.Placed)
    (iso : LogicalRelation.Isolated L.vs) (ev : evalModule fuel m L.args L.vs = some out) :
    AExecutionFrom L.origin L.img L.code L.entry L.args L.vs out L.state := by
  obtain ⟨lt,ok⟩ := Bool.and_eq_true_iff.mp check
  have size : L.entry < L.code.size := of_decide_eq_true lt
  have room : aBase + L.code.size ≤ 2^64 := p.2.2.code.1
  have entry := (L.loaded p iso (by omega)).2
  obtain ⟨v,sn,t,rfl,path,pos,val⟩ := simulate_from_with (machine L p) (limit := 255)
    (fun args _ => start L p args) ok ev
  change Segment L.state t at path
  apply AExecutionFrom.of_path entry (path.path _ _ L.ok)
  have same (j : BitVec 5) (hj : 18 ≤ j.toNat) :
      read_gpr 64 j t = read_gpr 64 j L.state := by
    simp only [read_gpr,BitVec.setWidth_eq]
    exact path.gpr j hj
  refine ⟨?_,?_,same _ (by decide),?_,fun _ => path.vec _,?_⟩
  · simpa only [G,read_gpr,BitVec.setWidth_eq] using val
  · rw [pos,path.gpr _ (by decide)]
    simp only [G,read_gpr,BitVec.setWidth_eq]
  · intro i
    apply same
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · have eq : ARead t = ARead L.state := by
      funext a
      change t.mem.read_bytes 1 a = L.state.mem.read_bytes 1 a
      rw [path.mem]
    rw [eq]
    exact entry.2.2.2.2.1

/-- Besides the source and emitter premises, a finite, input-independent
graph check suffices. No machine path, caller register invariant, recursion
bound or stack budget is supplied by the user of the theorem. -/
theorem simulate {m : SinterModule} {code : ByteArray} {w : Arm64.Arm64ModWitness}
    {graph : Graph Ins} {origin img args vs reserve k o}
    (_emit : Arm64.emitModuleArm64 m = some (code,w))
    (check : accepts w.funcs[m.entryFunc.toNat]!.entryOff code graph m = true)
    (_map : AMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code args vs reserve table sp)
    (ev : evalModule k m args vs = some o) :
    ∃ s : ArmState,
      Placement.arm64 origin img code args vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o s := by
  obtain ⟨table,sp,p⟩ := place
  let L : Layout := ⟨origin,img,code,w.funcs[m.entryFunc.toNat]!.entryOff,args,vs,reserve,table,sp⟩
  refine ⟨L.state,?_,execution (L := L) check p iso ev⟩
  with_unfolding_all exact p

/-- The same caller construction also feeds the interprocedural proof.
The remaining local rule covers the individual slots and the chosen
saved-frame representation. -/
theorem from_slots {L : Layout} {m : SinterModule} {w : Arm64.Arm64ModWitness} {fuel out}
    (emit : Arm64.emitModuleArm64 m = some (L.code,w))
    (offset : w.funcs[m.entryFunc.toNat]!.entryOff = L.entry)
    (p : L.Placed) (iso : LogicalRelation.Isolated L.vs) (fit : aBase + L.entry < 2^64)
    (localProof : checkNativeModuleArm64 m L.code w = true →
      Entry arm m L.args L.vs L.state (AExit L.state))
    (ev : evalModule fuel m L.args L.vs = some out) :
    Placement.arm64 L.origin L.img L.code L.args L.vs L.reserve
      (read_gpr 64 0 L.state) (read_gpr 64 31 L.state) ∧
    AExecutionFrom L.origin L.img L.code w.funcs[m.entryFunc.toNat]!.entryOff
      L.args L.vs out L.state := by
  obtain ⟨placed,entry⟩ := L.loaded p iso fit
  obtain ⟨_,path,exit⟩ := (localProof (Arm64.emitModuleArm64_sound emit)).run ev
  rw [offset]
  exact ⟨placed,AExecutionFrom.of_path entry path exit⟩

/-- Arm.Exec stops at BRK. The trapping instruction is fetched, but does
not commit a failing step. This also covers all stack-passed arguments. -/
theorem entry_trap {origin img code entry args vs reserve n sn}
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code args vs reserve table sp)
    (inside : entry < code.size) (aligned : entry % 4 = 0)
    (word : Slab.baReadU32LE code entry = Arm64.encBrk) :
    ∃ s : ArmState,
      Placement.arm64 origin img code args vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code entry args vs (.trapped n vs sn) s := by
  obtain ⟨table,sp,p⟩ := place
  let L : Layout := ⟨origin,img,code,entry,args,vs,reserve,table,sp⟩
  have room : aBase + code.size ≤ 2^64 := p.2.2.code.1
  obtain ⟨placed,start⟩ := L.loaded p iso (by change aBase + entry < 2^64; omega)
  refine ⟨L.state,placed,AExecutionFrom.of_path start (.stop L.ok) ⟨?_,start.2.2.2.2.1⟩⟩
  have get := start.2.1 (entry/4) (by change 4*(entry/4) < code.size; omega)
  have pos : read_pc L.state = BitVec.ofNat 64 (aBase+entry) := by with_unfolding_all rfl
  rw [show 4*(entry/4) = entry by omega] at get
  rw [pos,← word]
  exact get

end Sinter.Assurance.Native.ArmLoader
