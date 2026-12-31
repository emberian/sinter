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

/-- Read one aligned word directly at its module offset. This keeps the
checker independent of the number of procedures preceding the entry. -/
def indexed (code : ByteArray) (off : Address) (i : ArmInst) : Bool :=
  off.toNat % 4 == 0 && off.toNat + 4 ≤ code.size &&
    decide (decode_raw_inst (Slab.baReadU32LE code off.toNat).toBitVec = some i)

structure ReadyAt (code : ByteArray) (s : ArmState) (pc : Address) : Prop where
  ok : read_err s = .None
  pos : read_pc s = relocate pc
  prog : s.program = program code
  room : aBase + code.size ≤ 2^64

theorem ReadyAt.exec (h : ReadyAt code s pc) {i : ArmInst} (ok : indexed code pc i = true) :
    stepi s = exec_inst i s := by
  simp only [indexed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨al,room⟩,dec⟩ := ok
  have word := fetch h.prog h.room (pc.toNat/4) (by omega)
  rw [show 4 * (pc.toNat/4) = pc.toNat by omega,BitVec.ofNat_add,BitVec.ofNat_toNat,
    BitVec.setWidth_eq] at word
  exact stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ h.ok h.pos word dec

/-- A path without stores preserves all the platform and callee saves,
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
    (ok : Cfg.A.stepWith indexed code c a i = some b) :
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
  | incoming => contradiction
  | movk d hw k =>
    obtain ⟨bs,rfl⟩ := checked ok
    have inst := h.exec bs
    rw [inst]
    obtain ⟨err,pos,prog,mem,vec,regs⟩ := patch_run s d hw k
    have out := err.trans h.ok
    refine ⟨one inst out mem ?_ vec,⟨out,?_,prog.trans h.prog,h.room⟩,patch_sound hg regs⟩
    · intro j hj
      have ne : j ≠ name d := by intro e; rw [e,index] at hj; omega
      rw [G,regs,ite_eq_right ne]
    · rw [pos,h.pos,relocate,BitVec.add_assoc]; rfl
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

private theorem finish_step (h : ReadyAt code s pc) (ok : indexed code pc ret = true) :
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
  { base := BitVec.ofNat 64 entry
    step := Cfg.A.stepWith indexed
    ret := fun code pc => indexed code pc Cfg.A.ret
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

private def loadInst (d : ZellicX86.Reg) (slot : BitVec 12) : ArmInst :=
  .LDST (.Reg_unsigned_imm {size := 3,V := 0,opc := 1,imm12 := slot,Rn := 31,Rt := name d})

structure Incoming (args : AbiWords) (s : ArmState) : Prop where
  align : (G s 31).toNat % 16 = 0
  word : ∀ j, 7+j < args.length →
    s.mem.read_bytes 8 (G s 31 + BitVec.ofNat 64 (8*j)) = (args[7+j]?.getD 0).toBitVec

private theorem Incoming.start {origin img code entry args vs}
    (h : AEntry origin img code entry args vs s) : Incoming args s := by
  obtain ⟨_,_,_,_,_,_,al,load⟩ := h
  simp only [read_gpr,BitVec.setWidth_eq] at al load
  refine ⟨al,fun j hj => ?_⟩
  have a := load _ _ (List.getElem?_eq_getElem hj)
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left] at a
  rw [List.getElem?_eq_getElem hj,Option.getD_some]
  exact a

private theorem Incoming.keep {args} (h : Incoming args s) (p : Segment s t) : Incoming args t := by
  constructor
  · rw [p.gpr _ (by decide)]; exact h.align
  · intro j hj
    rw [p.gpr _ (by decide),p.mem]; exact h.word j hj

private theorem load (h : ReadyAt code s pc) {args} (inc : Incoming args s)
    (d : ZellicX86.Reg) (slot : BitVec 12)
    (bs : indexed code pc (loadInst d slot) = true) (live : 7 + slot.toNat < args.length) :
    Segment s (stepi s) ∧ ReadyAt code (stepi s) (pc+4) ∧
    ∀ r, file (stepi s) r = if r = d then args[7+slot.toNat]?.getD 0 else file s r := by
  have inst := h.exec bs
  have al : CheckSPAlignment s := aligned (G s 31).isLt inc.align (by simp)
  have scale : slot.setWidth 64 <<< 3 = BitVec.ofNat 64 (8*slot.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := slot.isLt
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_setWidth,Nat.shiftLeft_eq]
    omega
  have err := h.ok
  have pos := h.pos
  unfold read_err at err
  unfold read_pc at pos
  rw [inst]
  have regs : ∀ j, G (exec_inst (loadInst d slot) s) j =
      if j = name d then (args[7+slot.toNat]?.getD 0).toBitVec else G s j := by
    intro j
    rw [← inc.word slot.toNat live]
    simp [G,loadInst,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,name_ne,al,
      Memory.State.read_mem_bytes_eq_mem_read_bytes,scale]
    split
    · subst j; exact r_of_w_same
    · exact r_of_w_different (by simp [*])
  have saved (j : BitVec 5) (hj : 18 ≤ j.toNat) :
      G (exec_inst (loadInst d slot) s) j = G s j := by
    have ne : j ≠ name d := by intro e; rw [e,index] at hj; omega
    rw [regs,ite_eq_right ne]
  refine ⟨one inst ?_ ?_ saved ?_,⟨?_,?_,?_,h.room⟩,?_⟩
  case refine_7 =>
    intro j
    change UInt64.ofBitVec (G _ (name j)) = _
    simp only [regs,same]
    split <;> rfl
  all_goals simp [loadInst,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,
    name_ne,al,err,pos,relocate,BitVec.add_assoc,h.prog]

private def input (args : AbiWords) : Values := fun r => args[r.toNat]?.getD 0

private def setupStep (code : ByteArray) (arity : Nat) (a : Cursor) : Ins → Option Cursor
  | .incoming d slot =>
    let k := 7 + slot.toNat
    if indexed code a.addr (loadInst d slot) && k < arity then
      some ⟨a.addr + 4, writes a.bank d (some (.var k.toUInt16))⟩
    else none
  | i => Cfg.A.stepWith indexed code none a i

private theorem setupStep_sound {args} {a b : Cursor} {i : Ins}
    (h : ReadyAt code s a.addr) (inc : Incoming args s) (hg : Cfg.Holds (input args) a.bank (file s))
    (ok : setupStep code args.length a i = some b) :
    Segment s (stepi s) ∧ ReadyAt code (stepi s) b.addr ∧ Cfg.Holds (input args) b.bank (file (stepi s)) := by
  cases i with
  | incoming d slot =>
    obtain ⟨guard,rfl⟩ := checked ok
    obtain ⟨idx,lt⟩ := Bool.and_eq_true_iff.mp guard
    obtain ⟨seg,next,regs⟩ := load h inc d slot idx (of_decide_eq_true lt)
    refine ⟨seg,next,hg.write ?_ ?_⟩
    · intro e he
      cases he
      have eq : (7+slot.toNat).toUInt16.toNat = 7+slot.toNat := by
        have := slot.isLt
        rw [Nat.toUInt16_eq,UInt16.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
      rw [regs,ite_eq_left rfl,Term.val,input,eq]
    · intro j ne
      rw [regs,ite_eq_right ne]
  | _ =>
    dsimp only [setupStep] at ok
    exact step_sound (c := none) h (by trivial) hg ok

private def setup (code : ByteArray) (arity : Nat) : Cursor → List Ins → Option Cursor
  | a, [] => some a
  | a, i::is => (setupStep code arity a i).bind fun b => setup code arity b is

private theorem setup_sound {args} {a b : Cursor} {is : List Ins}
    (h : ReadyAt code s a.addr) (inc : Incoming args s) (hg : Cfg.Holds (input args) a.bank (file s))
    (ok : setup code args.length a is = some b) :
    ∃ t, Segment s t ∧ ReadyAt code t b.addr ∧ Cfg.Holds (input args) b.bank (file t) := by
  induction is generalizing s a with
  | nil => cases ok; exact ⟨_,.refl _,h,hg⟩
  | cons i is ih =>
    rw [setup,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,head,tail⟩ := ok
    obtain ⟨seg,next,vals⟩ := setupStep_sound h inc hg head
    obtain ⟨t,post,last,bank⟩ := ih next (inc.keep seg) vals tail
    exact ⟨_,seg.trans post,last,bank⟩

/-- Stack arguments can enter the bank only while registers still
represent the call inputs. Later graph edges use the ordinary ISA. -/
def accepts (entry : Nat) (code : ByteArray) (graph : Graph Ins) (m : SinterModule) :=
  let a := arch entry
  decide (entry < code.size) && (setup code (Cfg.arity m) ⟨a.base,a.args⟩ graph.prologue).any
    (supportedCfgFragmentAt 255 a code { graph with prologue := [] } m)

/-- State of the original caller at a procedure boundary. A restored
relay frame can leave its saved bytes below SP. It cannot disturb live
stack words, registers, vector state or any byte of an arena. -/
structure Arrival (L : Layout) (off : Nat) (s : ArmState) : Prop where
  ready : ReadyAt L.code s (BitVec.ofNat 64 off)
  regs : G s = G L.state
  vec : ∀ j, read_sfp 64 j s = read_sfp 64 j L.state
  data : Contents (ARead s) L.vs
  stack : Incoming L.args s

theorem Arrival.initial {L : Layout} (p : L.Placed)
    (entry : AEntry L.origin L.img L.code L.entry L.args L.vs L.state) :
    Arrival L L.entry L.state :=
  ⟨(start L p L.args).1,rfl,fun _ => rfl,entry.2.2.2.2.1,.start entry⟩

/-- A call into a certified scalar leaf can have a nonempty observation
history and a materialized high-word bank. It returns to the original LR. -/
theorem invoke_leaf {L : Layout} {m : SinterModule} {graph : Graph Ins} {fuel out}
    {off : Nat} {hi : Array UInt64} {snaps : List ObserveSnap}
    (check : accepts off L.code graph m = true) (p : L.Placed)
    (atEntry : Arrival L off s)
    (ev : Cfg.invoke fuel m L.args L.vs hi snaps = some out) :
    ∃ t, Path arm L.vs (arm.sp L.state) s t ∧ AExit L.state t out := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true_iff.mp check
  rw [Cfg.invoke_arity ev] at ok
  obtain ⟨a,walk,body⟩ := (Option.any_eq_true _ _).mp ok
  have holds : Cfg.Holds (input L.args) (arch off).args (file s) := by
    have eq : file s = file L.state := by
      funext j
      exact congrArg UInt64.ofBitVec (congrFun atEntry.regs (name j))
    rw [eq]
    exact (start L p L.args).2
  obtain ⟨mid,pre,here,vals⟩ := setup_sound (s := s)
    (a := ⟨(arch off).base,(arch off).args⟩) atEntry.ready atEntry.stack holds walk
  obtain ⟨v,sn,t,rfl,post,pos,val⟩ := simulate_invoked (machine {L with entry := off} p)
    (limit := 255) (g := {graph with prologue := []}) (entry := a) (initial := mid)
    body (fun _ => ⟨here,vals⟩) ev
  have path : Segment s t := pre.trans post
  refine ⟨t,path.path _ _ atEntry.ready.ok,?_⟩
  have same (j : BitVec 5) (hj : 18 ≤ j.toNat) :
      read_gpr 64 j t = read_gpr 64 j L.state := by
    simp only [read_gpr,BitVec.setWidth_eq]
    exact (path.gpr j hj).trans (congrFun atEntry.regs j)
  refine ⟨?_,?_,same _ (by decide),?_,fun i => (path.vec _).trans (atEntry.vec _),?_⟩
  · simpa only [G,read_gpr,BitVec.setWidth_eq] using val
  · rw [pos,path.gpr _ (by decide),atEntry.regs]
    simp only [G,read_gpr,BitVec.setWidth_eq]
  · intro i
    apply same
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · have eq : ARead t = ARead s := by
      funext a
      change t.mem.read_bytes 1 a = s.mem.read_bytes 1 a
      rw [path.mem]
    rw [eq]
    exact atEntry.data

theorem execution {L : Layout} {m : SinterModule} {graph : Graph Ins} {fuel out}
    (check : accepts L.entry L.code graph m = true) (p : L.Placed)
    (iso : LogicalRelation.Isolated L.vs) (ev : evalModule fuel m L.args L.vs = some out) :
    AExecutionFrom L.origin L.img L.code L.entry L.args L.vs out L.state := by
  obtain ⟨lt,ok⟩ := Bool.and_eq_true_iff.mp check
  have size : L.entry < L.code.size := of_decide_eq_true lt
  have room : aBase + L.code.size ≤ 2^64 := p.2.2.code.1
  have entry := (L.loaded p iso (by omega)).2
  obtain ⟨_,path,exit⟩ := invoke_leaf check p (.initial p entry)
    (hi := #[]) (snaps := []) (by rw [Cfg.invoke_entry]; exact ev)
  exact AExecutionFrom.of_path entry path exit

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
