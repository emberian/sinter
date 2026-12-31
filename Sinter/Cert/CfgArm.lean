/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86

/-! # Validation against Arm's fetch, decode and instruction semantics -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Sinter.Cert.Cfg.A
open Sinter.Ir Sinter.Backend Compositional ZellicX86

/-- The prologue copies the adjusted SP to X29. This is precisely the
    address used by the backend for a scalar spill, also during calls. -/
def spillAddress (fp : Addr) (slot : UInt16) :=
  fp + BitVec.ofNat 64 (Arm64.spillByteOff slot)

theorem spill_arena_isolation {fp : Addr} {slot : UInt16} {v : ArenaView}
    (h : Isolated (spillAddress fp slot) v) (mem : _root_.Memory)
    (x : UInt64) (disp : UInt32) (val : BitVec 64) :
    let a := maskedAddress v x disp
    let b := spillAddress fp slot
    (mem.write_bytes 8 b val).read_bytes 8 a = mem.read_bytes 8 a ∧
      (mem.write_bytes 8 a val).read_bytes 8 b = mem.read_bytes 8 b := by
  obtain ⟨bound,sep⟩ := h.masked x disp .w64
  exact ⟨mem_read_write_disjoint mem 8 8 _ _ _ (by decide) (by decide) h.stack bound sep,
    mem_read_write_disjoint mem 8 8 _ _ _ (by decide) (by decide) bound h.stack sep.symm⟩

def name (i : Reg) := BitVec.ofNat 5 i.val

theorem index (i : Reg) : (name i).toNat = i.val :=
  Nat.mod_eq_of_lt (by change i.val < 32; omega)

theorem name_ne (i : Reg) : name i ≠ 31#5 := by
  intro h
  have e := index i
  rw [h] at e
  change 31 = i.val at e
  omega

theorem same {i j : Reg} : name i = name j ↔ i = j :=
  ⟨fun h => Fin.ext (by rw [← index, ← index j,h]), congrArg name⟩

def loaded (code : ByteArray) (addr : Addr) (i : ArmInst) : Bool :=
  decide (((Scalar.armImage code).find? addr).bind decode_raw_inst = some i)

structure Ready (code : ByteArray) (s : ArmState) (pc : Addr) : Prop where
  err : read_err s = .None
  pos : read_pc s = pc
  program : s.program = Scalar.armImage code
  sp : r (.GPR 31#5) s = armStackTop
  fp : r (.GPR 29#5) s = r (.GPR 29#5) ArmState.default
  lr : r (.GPR 30#5) s = 0x100

variable {s : ArmState} {code : ByteArray} {pc : Addr}

theorem Ready.exec (h : Ready code s pc) {i : ArmInst} (ok : loaded code pc i = true) :
    stepi s = exec_inst i s := by
  obtain ⟨raw,fetch,dec⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true ok)
  exact stepi_eq_of_fetch_inst_of_decode_raw_inst s pc raw i h.err h.pos
    (by unfold fetch_inst; rw [h.program]; exact fetch) dec

def get (s : ArmState) (j : Reg) := r (.GPR (name j)) s
def file (s : ArmState) : File := fun j => UInt64.ofBitVec (get s j)

inductive Bin where
  | add | sub | and | or | xor | mul | shl | lshr | ashr
  | add32 | sub32 | and32 | or32 | xor32 | mul32 | shl32 | lshr32 | ashr32

def Bin.op : Bin → AluOp
  | .add => .add64
  | .sub => .sub64
  | .and => .and64
  | .or => .or64
  | .xor => .xor64
  | .mul => .mul64
  | .shl => .shl64
  | .lshr => .lshr64
  | .ashr => .ashr64
  | .add32 => .add32
  | .sub32 => .sub32
  | .and32 => .and32
  | .or32 => .or32
  | .xor32 => .xor32
  | .mul32 => .mul32
  | .shl32 => .shl32
  | .lshr32 => .lshr32
  | .ashr32 => .ashr32

inductive Data where
  | mov (a : Reg)
  | li (x : BitVec 16)
  | imm (sub : Bool) (a : Reg) (k : BitVec 12)
  | bin (op : Bin) (a b : Reg)

def logic (k : BitVec 2) (d : Reg) (a : BitVec 5) (b : Reg) (sf : BitVec 1 := 1) : ArmInst :=
  .DPR (.Logical_shifted_reg {
    sf, opc := k, shift := 0, N := 0,
    Rm := name b, imm6 := 0, Rn := a, Rd := name d})

def arith (sub : Bool) (d a b : Reg) (sf : BitVec 1 := 1) : ArmInst :=
  .DPR (.Add_sub_shifted_reg {
    sf, op := if sub then 1 else 0, S := 0,
    shift := 0, Rm := name b, imm6 := 0, Rn := name a, Rd := name d})

def product (sf : BitVec 1) (d a b : Reg) : ArmInst :=
  .DPR (.Data_processing_three_source {sf, op54 := 0, op31 := 0, Rm := name b, o0 := 0, Ra := 31, Rn := name a, Rd := name d})

def shift (sf : BitVec 1) (opcode : BitVec 6) (d a b : Reg) : ArmInst :=
  .DPR (.Data_processing_two_source {sf, S := 0, Rm := name b, opcode, Rn := name a, Rd := name d})

def Data.inst (d : Reg) : Data → ArmInst
  | .mov a => logic 1 d 31 a
  | .li x => .DPI (.Move_wide_imm {sf := 1, opc := 2, hw := 0, imm16 := x, Rd := name d})
  | .imm sub a k => .DPI (.Add_sub_imm {
      sf := 1, op := if sub then 1 else 0, S := 0, sh := 0, imm12 := k, Rn := name a, Rd := name d})
  | .bin op a b =>
    match op with
    | .add => arith false d a b
    | .sub => arith true d a b
    | .and => logic 0 d (name a) b
    | .or => logic 1 d (name a) b
    | .xor => logic 2 d (name a) b
    | .mul => product 1 d a b
    | .shl => shift 1 8 d a b
    | .lshr => shift 1 9 d a b
    | .ashr => shift 1 10 d a b
    | .add32 => arith false d a b 0
    | .sub32 => arith true d a b 0
    | .and32 => logic 0 d (name a) b 0
    | .or32 => logic 1 d (name a) b 0
    | .xor32 => logic 2 d (name a) b 0
    | .mul32 => product 0 d a b
    | .shl32 => shift 0 8 d a b
    | .lshr32 => shift 0 9 d a b
    | .ashr32 => shift 0 10 d a b

def lit16 (x : BitVec 16) : UInt64 := UInt64.ofBitVec (BitVec.partInstall 0 16 x (BitVec.zero 64))
def lit12 (x : BitVec 12) : UInt64 := UInt64.ofBitVec (0#52 ++ x)

def Data.term (x : Bank) : Data → Option Term
  | .mov a => x a
  | .li k => some (.lit (lit16 k))
  | .imm sub a k => (x a).map fun e => .bin (if sub then .sub64 else .add64) e (.lit (lit12 k))
  | .bin op a b => do return .bin op.op (← x a) (← x b)

def Data.value (s : ArmState) : Data → BitVec 64
  | .mov a => get s a
  | .li k => (lit16 k).toBitVec
  | .imm sub a k => if sub then get s a - (lit12 k).toBitVec else get s a + (lit12 k).toBitVec
  | .bin op a b =>
    match op with
    | .add => get s a + get s b
    | .sub => get s a - get s b
    | .and => get s a &&& get s b
    | .or => get s a ||| get s b
    | .xor => get s a ^^^ get s b
    | .mul => get s a * get s b
    | .shl => get s a <<< ((get s b).toNat % 64)
    | .lshr => get s a >>> ((get s b).toNat % 64)
    | .ashr => (get s a).sshiftRight ((get s b).toNat % 64)
    | .add32 => (((get s a).setWidth 32 + (get s b).setWidth 32).setWidth 64)
    | .sub32 => (((get s a).setWidth 32 - (get s b).setWidth 32).setWidth 64)
    | .and32 => (((get s a).setWidth 32 &&& (get s b).setWidth 32).setWidth 64)
    | .or32 => (((get s a).setWidth 32 ||| (get s b).setWidth 32).setWidth 64)
    | .xor32 => (((get s a).setWidth 32 ^^^ (get s b).setWidth 32).setWidth 64)
    | .mul32 => (((get s a).setWidth 32 * (get s b).setWidth 32).setWidth 64)
    | .shl32 => (((get s a).setWidth 32 <<< ((get s b).toNat % 32)).setWidth 64)
    | .lshr32 => (((get s a).setWidth 32 >>> ((get s b).toNat % 32)).setWidth 64)
    | .ashr32 => (((get s a).setWidth 32).sshiftRight ((get s b).toNat % 32)).setWidth 64

theorem Data.sound {ρ : Values} {x : Bank} {e : Term} {i : Data}
    (h : Holds ρ x (file s)) (eq : i.term x = some e) :
    UInt64.ofBitVec (i.value s) = e.val ρ := by
  cases i with
  | mov => exact h _ _ eq
  | li => cases eq; rfl
  | imm sub a k =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [Term.val,← h _ _ hz]
    cases sub <;> rfl
  | bin op a b =>
    simp only [Data.term,bind,Option.bind_eq_some_iff,pure] at eq
    obtain ⟨z,hz,y,hy,he⟩ := eq
    cases he
    rw [Term.val,← h _ _ hz,← h _ _ hy]
    cases op <;> first
      | rfl
      | exact X.shift_sound true (file s a) (file s b)
      | exact X.shift_sound false (file s a) (file s b)
      | exact X.sar_sound (file s a) (file s b)
      | exact X.shift32_sound .shl (file s a) (file s b)
      | exact X.shift32_sound .shr (file s a) (file s b)
      | exact X.shift32_sound .sar (file s a) (file s b)

private theorem gpr_write (s : ArmState) (i j : BitVec 5) (v : BitVec 64) :
    r (.GPR i) (w (.GPR j) v s) = if i = j then v else r (.GPR i) s := by
  split
  · subst i; exact r_of_w_same
  · exact r_of_w_different (by simp [*])

private theorem count64 (b : BitVec 64) : (b.toInt % 64).toNat = b.toNat % 64 := by
  rw [BitVec.toInt]
  split <;> omega

private theorem count32 (n : Nat) :
    (((n : Int).bmod 4294967296 % 32) % 64).toNat = n % 32 := by
  simp only [Int.bmod]
  split <;> omega

theorem Data.run (s : ArmState) (d : Reg) (i : Data) :
    let t := exec_inst (i.inst d) s
    read_err t = read_err s ∧ read_pc t = read_pc s + 4 ∧ t.program = s.program ∧
      t.mem = s.mem ∧ ∀ j, r (.GPR j) t = if j = name d then i.value s else r (.GPR j) s := by
  cases i
  case' imm sub a k => cases sub
  case' bin op a b => cases op
  all_goals
    simp [Data.inst, Data.value, get, arith, logic, product, shift, count64, count32, lit16, lit12, exec_inst, state_simp_rules,
      minimal_theory, bitvec_rules, gpr_write, name_ne]
  case li =>
    intro j
    split <;> simp [BitVec.partInstall,BitVec.zero] <;> try rfl

inductive Ins where
  | set (d : Reg) (i : Data)
  /-- Incoming argument loads are valid during ABI setup only. -/
  | incoming (d : Reg) (slot : BitVec 12)
  | movk (d : Reg) (hw : BitVec 2) (k : BitVec 16)
  | go (off : BitVec 26)
  | branchZero (a : Reg) (nz taken : Bool) (off : BitVec 19)

def jumpInst (off : BitVec 26) : ArmInst :=
  .BR (.Uncond_branch_imm {op := 0, imm26 := off})

def cb (a : Reg) (nz : Bool) (off : BitVec 19) : ArmInst :=
  .BR (.Compare_branch {sf := 1, op := if nz then 1 else 0, Rt := name a, imm19 := off})

def ret : ArmInst :=
  .BR (.Uncond_branch_reg {opc := 2, op2 := 31, op3 := 0, Rn := 30, op4 := 0})

def patchInst (d : Reg) (hw : BitVec 2) (k : BitVec 16) : ArmInst :=
  .DPI (.Move_wide_imm {sf := 1, opc := 3, hw, imm16 := k, Rd := name d})

def patch (hw : BitVec 2) (k : BitVec 16) (old : UInt64) : UInt64 :=
  UInt64.ofBitVec (BitVec.partInstall (hw ++ 0#4).toNat 16 k old.toBitVec)

/-- A MOVK reads its own destination. Fold it only after a known literal. -/
def patched (hw : BitVec 2) (k : BitVec 16) : Option Term → Option Term
  | some (.lit x) => some (.lit (patch hw k x))
  | _ => none

theorem patch_run (s : ArmState) (d : Reg) (hw : BitVec 2) (k : BitVec 16) :
    let t := exec_inst (patchInst d hw k) s
    read_err t = read_err s ∧ read_pc t = read_pc s + 4 ∧ t.program = s.program ∧
    t.mem = s.mem ∧ (∀ j, read_sfp 64 j t = read_sfp 64 j s) ∧
    ∀ j, r (.GPR j) t = if j = name d then (patch hw k (file s d)).toBitVec else r (.GPR j) s := by
  simp [patchInst,patch,file,get,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,
    gpr_write,name_ne,BitVec.partInstall]

theorem patch_sound {ρ : Values} {x : Bank} {t : ArmState} {d : Reg} {hw : BitVec 2} {k : BitVec 16}
    (h : Holds ρ x (file s))
    (g : ∀ j, r (.GPR j) t = if j = name d then (patch hw k (file s d)).toBitVec else r (.GPR j) s) :
    Holds ρ (writes x d (patched hw k (x d))) (file t) := by
  apply h.write
  · intro e he
    unfold patched at he
    split at he <;> try contradiction
    rename_i v found
    cases he
    have old := h d _ found
    unfold file get
    rw [g,ite_eq_left rfl,old]
    rfl
  · intro j ne
    simp only [file,get,g,same,ne,↓reduceIte]

def stepWith (accept : ByteArray → Addr → ArmInst → Bool) (code : ByteArray) (c : Guard) (u : Cursor) : Ins → Option Cursor
  | .set d i =>
    if accept code u.addr (i.inst d) then some ⟨u.addr + 4, writes u.bank d (i.term u.bank)⟩
    else none
  | .incoming .. => none
  | .movk d hw k =>
    if accept code u.addr (patchInst d hw k) then
      some ⟨u.addr + 4, writes u.bank d (patched hw k (u.bank d))⟩
    else none
  | .go off =>
    if accept code u.addr (jumpInst off) then some ⟨u.addr + (off ++ 0#2).signExtend 64,u.bank⟩
    else none
  | .branchZero a nz taken off =>
    if accept code u.addr (cb a nz off) && checksGuard u.bank a (if taken then nz else !nz) c then
      some ⟨if taken then u.addr + (off ++ 0#2).signExtend 64 else u.addr + 4,u.bank⟩
    else none

def step := stepWith loaded

def isa : ISA Ins where
  base := 0
  args := inputs [(1,0),(2,1),(3,2),(4,3),(5,4)]
  step := step
  ret := fun code pc => loaded code pc ret

theorem Ready.setPC (h : Ready code s pc) (q : Addr) : Ready code (write_pc q s) q ∧
    file (write_pc q s) = file s := by
  obtain ⟨he,_,hp,hs,hf,hl⟩ := h
  unfold read_err at he
  constructor
  · constructor <;> simp [state_simp_rules,he,hp,hs,hf,hl]
  · funext j; simp [file,get,state_simp_rules]

private theorem notSaved (d : Reg) :
    31#5 ≠ name d ∧ 29#5 ≠ name d ∧ 30#5 ≠ name d := by
  have t := index d
  constructor
  · exact (name_ne d).symm
  constructor <;> intro e <;> rw [← e] at t
  · change 29 = d.val at t; omega
  · change 30 = d.val at t; omega

theorem Ready.data (h : Ready code s pc) (d : Reg) (i : Data)
    (ok : loaded code pc (i.inst d) = true) :
    Ready code (stepi s) (pc+4) ∧
    ∀ j, file (stepi s) j = if j = d then UInt64.ofBitVec (i.value s) else file s j := by
  rw [h.exec ok]
  obtain ⟨he,hp,prog,_,g⟩ := i.run s d
  obtain ⟨n1,n2,n3⟩ := notSaved d
  refine ⟨⟨he.trans h.err,by rw [hp,h.pos],prog.trans h.program,
    by rw [g,ite_eq_right n1,h.sp],by rw [g,ite_eq_right n2,h.fp],by rw [g,ite_eq_right n3,h.lr]⟩,?_⟩
  intro j
  unfold file get
  simp only [g,same]
  split <;> rfl

private theorem cb_eq (s : ArmState) (a : Reg) (nz taken : Bool) (off : BitVec 19)
    (cond : (file s a != 0) = if taken then nz else !nz) :
    exec_inst (cb a nz off) s = write_pc
      (if taken then read_pc s + (off ++ 0#2).signExtend 64 else read_pc s + 4) s := by
  have val : (!(get s a == 0)) = (if taken then nz else !nz) := cond
  cases nz <;> cases taken <;> simp [get] at val <;>
    simp [cb,exec_inst,BR.exec_compare_branch,BR.Compare_branch_inst.condition_holds,
      BR.Compare_branch_inst.branch_taken_pc,read_gpr_zr,name_ne,read_gpr,BitVec.zero,val] <;> (split <;> first | rfl | contradiction)

private theorem checked {α : Type} {pred : Prop} [Decidable pred] {x y : α}
    (h : (if pred then some x else none) = some y) : pred ∧ x = y := by
  by_cases hp : pred <;> simp [hp] at h
  exact ⟨hp,h⟩

theorem advance {u v : Cursor} {c : Guard} {i : Ins} {ρ : Values}
    (h : Ready code s u.addr) (hc : Enabled ρ c) (hg : Holds ρ u.bank (file s))
    (ok : step code c u i = some v) :
    Ready code (stepi s) v.addr ∧ Holds ρ v.bank (file (stepi s)) := by
  cases i with
  | set d i =>
    obtain ⟨bs,rfl⟩ := checked ok
    obtain ⟨rd,fg⟩ := h.data d i bs
    refine ⟨rd,hg.write ?_ ?_⟩
    · intro e he
      rw [fg,ite_eq_left rfl]
      exact Data.sound hg he
    · intro j ne
      rw [fg,ite_eq_right ne]
  | incoming => contradiction
  | movk d hw k =>
    obtain ⟨bs,rfl⟩ := checked ok
    rw [h.exec bs]
    obtain ⟨he,hp,prog,_,_,g⟩ := patch_run s d hw k
    obtain ⟨n1,n2,n3⟩ := notSaved d
    exact ⟨⟨he.trans h.err,by rw [hp,h.pos],prog.trans h.program,
      by rw [g,ite_eq_right n1,h.sp],by rw [g,ite_eq_right n2,h.fp],
      by rw [g,ite_eq_right n3,h.lr]⟩,patch_sound hg g⟩
  | go off =>
    obtain ⟨bs,rfl⟩ := checked ok
    rw [h.exec bs]
    change Ready _ (write_pc (read_pc s + (off ++ 0#2).signExtend 64) s) _ ∧ _
    refine ⟨by rw [h.pos]; exact (h.setPC _).1,?_⟩
    change Holds ρ u.bank (file (write_pc (read_pc s + (off ++ 0#2).signExtend 64) s))
    rw [(h.setPC _).2]
    exact hg
  | branchZero a nz taken off =>
    obtain ⟨bs,rfl⟩ := checked ok
    obtain ⟨ld,guard⟩ := Bool.and_eq_true_iff.mp bs
    rw [h.exec ld,cb_eq _ _ nz taken off (hg.test hc guard),h.pos]
    refine ⟨(h.setPC _).1,?_⟩
    rw [(h.setPC _).2]
    exact hg

def End (s : ArmState) (v : UInt64) :=
  read_err s = .None ∧ read_pc s = 0x100 ∧ read_gpr 64 31 s = armStackTop ∧
    read_gpr 64 0 s = v.toBitVec

theorem finish (h : Ready code s pc) (ok : loaded code pc ret = true) :
    End (stepi s) (file s 0) := by
  rw [h.exec ok]
  have he := h.err
  unfold read_err at he
  simp [End,ret,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,he,h.sp,h.lr,
    file,get,name]

def Reach (s t : ArmState) : Prop := ∃ n, runArm64Steps n s = t

def machine (code : ByteArray) : Semantics isa code ArmState where
  entry := armCallEntry code 0
  reach := Reach
  refl := fun _ => ⟨0,rfl⟩
  trans := by
    rintro s t u ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m,by rw [runArm64Steps_add,hn,hm]⟩
  ready := Ready code
  file := file
  final := End
  start := by
    intro args h
    have args5 : ∀ i v, (i,v) ∈ ([(1,0),(2,1),(3,2),(4,3),(5,4)] : List (Reg × VReg)) →
        file (armCallEntry code 0 args) i = args[v.toNat]?.getD 0 := by
      intro i v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hv
      match args with
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
        rcases hv with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> with_unfolding_all rfl
      | _::_::_::_::_::_::_ => simp at h
    constructor
    · match args with
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
        constructor <;> with_unfolding_all rfl
      | _::_::_::_::_::_::_ => simp at h
    · intro i e he
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
      exact args5 _ _ (lookup_mem hx)
  advance := fun {_ _ _ _ _ _} h hc hg ok => ⟨_,⟨1,rfl⟩,advance h hc hg ok⟩
  finish := fun {_ _} h ok => ⟨_,⟨1,rfl⟩,finish h ok⟩

/-- CCMP with NZCV=0 forces LO on the odd path. On the even path
    unsigned LO is equivalent to the borrow tested by the x86 template. -/
theorem conditional_compare (x limit : UInt64) :
    ((x &&& 1 ||| evalCmp .ult false x limit) != 0) =
      !(if (x &&& 1) == 0 then decide (limit ≤ x) else false) := by
  rw [X.guard_carry]
  by_cases h : x &&& 1 = 0
  · by_cases lt : x < limit
    · simp [h, lt, UInt64.not_le.mpr lt]
    · simp [h, lt, UInt64.not_lt.mp lt]
  · simp [h]

theorem paired_call_alignment (gpr simd : Nat) :
    (16 * ((gpr + 1) / 2) + 16 * simd) % 16 = 0 ∧
    2 * ((gpr + 1) / 2) = gpr + gpr % 2 := by omega

theorem fcsel_words :
    Arm64.encFcsel true 28 29 28 1 = 0x1e7c1fbc ∧
    Arm64.encFcsel false 28 29 28 1 = 0x1e3c1fbc := by decide +kernel

end Sinter.Cert.Cfg.A
