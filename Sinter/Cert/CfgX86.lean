/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86Steps

/-! # Checking scalar paths against executable x86 memory -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Sinter.Cert.Cfg.X
open Sinter.Ir Sinter.Backend Compositional ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

/-- Every byte must be executable and mapped at its actual address. -/
def loaded (code : ByteArray) (pc : Addr) (bs : List Byte) : Bool :=
  let s := x64CallEntry code []
  (List.range bs.length).all fun i =>
    (pc.add i).canonical prof.feat.la57 &&
    (s.proc.mm.mem.check prof.feat s.cpu.pkru .fetch (pc.add i)).isNone &&
    decide (bs[i]? = some (s.proc.mm.mem.readByte (pc.add i)))

structure Ready (code : ByteArray) (s : State) (pc : Addr) : Prop where
  rip : s.cpu.rip = pc
  mem : s.proc.mm.mem = (x64CallEntry code []).proc.mm.mem
  pk : s.cpu.pkru = 0
  tf : s.cpu.rflags.tf = false
  ac : s.cpu.rflags.ac = false
  sh : s.thread.shstk = none
  sp : s.cpu.gpr.rsp = 0x11ff8
  bp : s.cpu.gpr.rbp = (x64CallEntry code []).cpu.gpr.rbp

variable {code : ByteArray} {pc : Addr} {s t : State}

theorem Ready.bytes (h : Ready code s pc) {bs : List Byte} (ok : loaded code pc bs = true) :
    BytesAt prof.feat s s.cpu.rip bs := by
  intro i hi
  have a := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.getElem?_eq_getElem hi,
    Option.some.injEq] at a
  rw [h.rip,h.mem,h.pk]
  exact ⟨a.1.1,a.1.2,a.2.symm⟩

theorem Ready.next (h : Ready code s pc) {p : Addr} {g : Gprs}
    (q : StateAt s t p g) (hs : g.get rsp = s.cpu.gpr.get rsp)
    (hb : g.get rbp = s.cpu.gpr.get rbp) : Ready code t p :=
  ⟨q.rip_eq,by rw [q.proc_eq,h.mem],q.pkru_eq.trans h.pk,q.tf_false,q.ac_eq.trans h.ac,
    by rw [q.thread_eq,h.sh], by rw [q.gprs_eq]; exact hs.trans h.sp,
    by rw [q.gprs_eq]; exact hb.trans h.bp⟩

def file (s : State) : File := fun r => UInt64.ofBitVec (s.cpu.gpr.get r)

def shiftOp (left : Bool) : X64ShiftOp := if left then .shl else .shr
def shiftIR (left : Bool) : AluOp := if left then .shl64 else .lshr64

theorem shift_sound (left : Bool) (x y : UInt64) :
    UInt64.ofBitVec (evalX64Shift (shiftOp left) x.toBitVec (y.toNat % 64)) =
      (evalAlu (shiftIR left) x y).getD 0 := by
  have mask : ((y &&& 63).toBitVec % 64#64).toNat = y.toNat % 64 := by
    rw [BitVec.toNat_umod]
    change (y &&& 63).toNat % 64 = _
    rw [UInt64.toNat_and,show (63:UInt64).toNat = 2^6-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod ..
  apply UInt64.eq_of_toBitVec_eq
  cases left
  · change x.toBitVec >>> (y.toNat % 64) = (x >>> (y &&& 63)).toBitVec
    rw [UInt64.toBitVec_shiftRight,← mask]
    rfl
  · change x.toBitVec <<< (y.toNat % 64) = (x <<< (y &&& 63)).toBitVec
    rw [UInt64.toBitVec_shiftLeft,← mask]
    rfl

def shift32IR : X64ShiftOp → AluOp
  | .shl => .shl32
  | .shr => .lshr32
  | .sar => .ashr32

theorem shift32_sound (op : X64ShiftOp) (x y : UInt64) :
    UInt64.ofBitVec ((evalX64Shift op x.toUInt32.toBitVec (y.toNat % 32)).setWidth 64) =
      (evalAlu (shift32IR op) x y).getD 0 := by
  have mask : (y.toUInt32 &&& 31).toNat = y.toNat % 32 := by
    rw [UInt32.toNat_and,show (31:UInt32).toNat = 2^5-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
      UInt64.toNat_toUInt32]
    omega
  have mod : ((y.toUInt32 &&& 31).toBitVec % 32#32).toNat = y.toNat % 32 := by
    rw [BitVec.toNat_umod]
    change (y.toUInt32 &&& 31).toNat % 32 = _
    rw [mask,Nat.mod_mod]
  cases op
  · change _ = (x.toUInt32 <<< (y.toUInt32 &&& 31)).toUInt64
    rw [← mod]
    rfl
  · change _ = (x.toUInt32 >>> (y.toUInt32 &&& 31)).toUInt64
    rw [← mod]
    rfl
  · change _ = (UInt32.ofBitVec (x.toUInt32.toBitVec.sshiftRight (y.toUInt32 &&& 31).toNat)).toUInt64
    rw [mask]
    rfl

theorem sar_sound (x y : UInt64) :
    UInt64.ofBitVec (evalX64Shift .sar x.toBitVec (y.toNat % 64)) =
      (evalAlu .ashr64 x y).getD 0 := by
  have mask : (y &&& 63).toNat = y.toNat % 64 := by
    rw [UInt64.toNat_and,show (63:UInt64).toNat = 2^6-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  rw [← mask]
  rfl

inductive Data where
  | mul (narrow : Bool) (r : Reg)
  | rr32 (op : X64AluOp) (r : Reg)
  | ri32 (op : X64AluOp) (k : Int32)
  | sar
  | sari (n : UInt64) (byte : UInt8)
  | cl32 (op : X64ShiftOp)
  | si32 (op : X64ShiftOp) (n : UInt64) (byte : UInt8)
  | cl (left : Bool)
  | si (left : Bool) (n : UInt64) (byte : UInt8)
  | mov (r : Reg)
  | li (x : UInt64)
  | li32 (x : UInt32)
  | zero
  | dec (r : Reg)
  | addOffset (r : Reg) (k : Int32)
  | rr (op : X64AluOp) (r : Reg)
  | ri (op : X64AluOp) (k : Int32)

def Data.bytes (d : Reg) : Data → List Byte
  | .mul w r => if w then imul32rr d r else imul64rr d r
  | .rr32 op r => alu32rr op d r
  | .ri32 op k => alu32ri32 op d k
  | .sar => shift64cl .sar d
  | .sari _ b => shift64imm .sar d b
  | .cl32 op => shift32cl op d
  | .si32 op _ b => shift32imm op d b
  | .cl l => shift64cl (shiftOp l) d
  | .si l _ b => shift64imm (shiftOp l) d b
  | .mov r => mov64rr d r
  | .li x => mov64ri d x
  | .li32 x => mov32ri d x
  | .zero => alu32rr .xor d d
  | .dec r => lea64Disp d r (-1)
  | .addOffset r k => lea64Disp d r k
  | .rr op r => alu64rr op d r
  | .ri op k => alu64ri32 op d k

def Data.valid : Data → Bool
  | .si32 _ n b => decide (b.toNat % 32 = n.toNat % 32)
  | .sari n b | .si _ n b => decide (b.toNat % 64 = n.toNat % 64)
  | .rr32 op _ | .ri32 op _ | .rr op _ | .ri op _ => decide (op ≠ .cmp)
  | _ => true

def bin : X64AluOp → AluOp
  | .add => .add64
  | .sub => .sub64
  | .and => .and64
  | .or => .or64
  | .xor => .xor64
  | .cmp => .sub64

def bin32 : X64AluOp → AluOp
  | .add => .add32
  | .sub | .cmp => .sub32
  | .and => .and32
  | .or => .or32
  | .xor => .xor32

def ext (k : Int32) := UInt64.ofBitVec (k.toBitVec.signExtend 64)

def Data.term (x : Bank) (d : Reg) : Data → Option Term
  | .mul w r => do return .bin (if w then .mul32 else .mul64) (← x d) (← x r)
  | .rr32 op r => do return .bin (bin32 op) (← x d) (← x r)
  | .ri32 op k => (x d).map fun e => .bin (bin32 op) e (.lit (ext k))
  | .sar => do return .bin .ashr64 (← x d) (← x rcx)
  | .sari n _ => (x d).map fun e => .bin .ashr64 e (.lit n)
  | .cl32 op => do return .bin (shift32IR op) (← x d) (← x rcx)
  | .si32 op n _ => (x d).map fun e => .bin (shift32IR op) e (.lit n)
  | .cl l => do return .bin (shiftIR l) (← x d) (← x rcx)
  | .si l n _ => (x d).map fun e => .bin (shiftIR l) e (.lit n)
  | .mov r => x r
  | .li n => some (.lit n)
  | .li32 n => some (.lit n.toUInt64)
  | .zero => some (.lit 0)
  | .dec r => (x r).map fun e => .bin .sub64 e (.lit 1)
  | .addOffset r k => (x r).map fun e => .bin .add64 e (.lit (ext k))
  | .rr op r => do return .bin (bin op) (← x d) (← x r)
  | .ri op k => (x d).map fun e => .bin (bin op) e (.lit (ext k))

def Data.value (g : Gprs) (d : Reg) : Data → BitVec 64
  | .mul w r => if w then (((g.get d).setWidth 32 * (g.get r).setWidth 32).setWidth 64)
                  else g.get d * g.get r
  | .rr32 op r => (evalX64Alu op ((g.get d).setWidth 32) ((g.get r).setWidth 32)).setWidth 64
  | .ri32 op k => (evalX64Alu op ((g.get d).setWidth 32) k.toBitVec).setWidth 64
  | .sar => evalX64Shift .sar (g.get d) ((g.get rcx).toNat % 64)
  | .sari n _ => evalX64Shift .sar (g.get d) (n.toNat % 64)
  | .cl32 op => (evalX64Shift op ((g.get d).setWidth 32) ((g.get rcx).toNat % 32)).setWidth 64
  | .si32 op n _ => (evalX64Shift op ((g.get d).setWidth 32) (n.toNat % 32)).setWidth 64
  | .cl l => evalX64Shift (shiftOp l) (g.get d) ((g.get rcx).toNat % 64)
  | .si l n _ => evalX64Shift (shiftOp l) (g.get d) (n.toNat % 64)
  | .mov r => g.get r
  | .li n => n.toBitVec
  | .li32 n => n.toUInt64.toBitVec
  | .zero => 0
  | .dec r => g.get r + (-1 : Int32).toBitVec.signExtend 64
  | .addOffset r k => g.get r + (ext k).toBitVec
  | .rr op r => evalX64Alu op (g.get d) (g.get r)
  | .ri op k => evalX64Alu op (g.get d) (ext k).toBitVec

theorem Data.sound {ρ : Values} {x : Bank} {e : Term} {d : Reg} {i : Data}
    (h : Holds ρ x (file s)) (ok : i.valid = true) (eq : i.term x d = some e) :
    UInt64.ofBitVec (i.value s.cpu.gpr d) = e.val ρ := by
  cases i with
  | mul w r =>
    simp only [Data.term,bind,Option.bind_eq_some_iff,pure] at eq
    obtain ⟨z,hz,y,hy,he⟩ := eq
    cases he
    rw [Term.val,← h _ _ hz,← h _ _ hy]
    cases w <;> rfl
  | sar =>
    simp only [Data.term,bind,Option.bind_eq_some_iff,pure] at eq
    obtain ⟨z,hz,y,hy,he⟩ := eq
    cases he
    rw [Term.val,← h _ _ hz,← h _ _ hy]
    exact sar_sound (file s d) (file s rcx)
  | sari n b =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [Term.val,← h _ _ hz]
    exact sar_sound (file s d) n
  | cl32 op =>
    simp only [Data.term,bind,Option.bind_eq_some_iff,pure] at eq
    obtain ⟨z,hz,y,hy,he⟩ := eq
    cases he
    rw [Term.val,← h _ _ hz,← h _ _ hy]
    exact shift32_sound op (file s d) (file s rcx)
  | si32 op n b =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [Term.val,← h _ _ hz]
    exact shift32_sound op (file s d) n
  | cl l =>
    simp only [Data.term,bind,Option.bind_eq_some_iff,pure] at eq
    obtain ⟨z,hz,y,hy,he⟩ := eq
    cases he
    rw [Term.val,← h _ _ hz,← h _ _ hy]
    exact shift_sound l (file s d) (file s rcx)
  | si l n b =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [Term.val,← h _ _ hz]
    exact shift_sound l (file s d) n
  | mov => exact h _ _ eq
  | li | li32 | zero => cases eq; rfl
  | dec r =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    change UInt64.ofBitVec _ = z.val ρ - 1
    rw [← h _ _ hz]
    apply UInt64.eq_of_toBitVec_eq
    change s.cpu.gpr.get r + (-1 : Int32).toBitVec.signExtend 64 = s.cpu.gpr.get r - 1
    rw [BitVec.sub_eq_add_neg]
    rfl
  | addOffset r k =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    change UInt64.ofBitVec _ = z.val ρ + ext k
    rw [← h _ _ hz]
    rfl
  | rr op r | rr32 op r =>
    simp only [Data.term,bind,Option.bind_eq_some_iff,pure] at eq
    obtain ⟨z,hz,y,hy,he⟩ := eq
    cases he
    rw [Term.val,← h _ _ hz,← h _ _ hy]
    cases op <;> first | rfl | contradiction
  | ri32 op k =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [Term.val,← h _ _ hz]
    have low : (ext k).toUInt32 = UInt32.ofBitVec k.toBitVec := by
      apply UInt32.eq_of_toBitVec_eq
      change (k.toBitVec.signExtend 64).setWidth 32 = k.toBitVec
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend,hi,show i < 64 by omega]
    cases op <;> first | contradiction | (simp only [bin32,evalAlu,Term.val,low]; rfl)
  | ri op k =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [Term.val,← h _ _ hz]
    cases op <;> first | rfl | contradiction

theorem Data.run {p : Profile} (d : Reg) (i : Data) (tf : s.cpu.rflags.tf = false) (ok : i.valid = true)
    (bs : BytesAt p.feat s s.cpu.rip (i.bytes d)) :
    UpdateAt p s (i.bytes d) d (i.value s.cpu.gpr d) := by
  cases i with
  | mul w r =>
    cases w
    · exact multiply tf d r bs
    · exact multiply32 tf d r bs
  | rr32 op r => exact binary32 tf op (of_decide_eq_true ok) d r bs
  | ri32 op k => exact immediate32 tf op (of_decide_eq_true ok) d k bs
  | cl32 op =>
    have eq : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 32 = (s.cpu.gpr.get rcx).toNat % 32 := by
      rw [BitVec.toNat_setWidth]; omega
    dsimp only [Data.value]
    rw [← eq]
    exact byCL32 tf op d bs
  | si32 op n b =>
    dsimp only [Data.value]
    rw [← (of_decide_eq_true ok : b.toNat % 32 = n.toNat % 32)]
    exact byImm32 tf op d b bs
  | sar =>
    have eq : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 = (s.cpu.gpr.get rcx).toNat % 64 := by
      rw [BitVec.toNat_setWidth]; omega
    dsimp only [Data.value]
    rw [← eq]
    exact byCL tf .sar d bs
  | sari n b =>
    dsimp only [Data.value]
    rw [← (of_decide_eq_true ok : b.toNat % 64 = n.toNat % 64)]
    exact byImm tf .sar d b bs
  | cl l =>
    have eq : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 = (s.cpu.gpr.get rcx).toNat % 64 := by
      rw [BitVec.toNat_setWidth]
      omega
    dsimp only [Data.value]
    rw [← eq]
    exact byCL tf (shiftOp l) d bs
  | si l n b =>
    dsimp only [Data.value]
    rw [← (of_decide_eq_true ok : b.toNat % 64 = n.toNat % 64)]
    exact byImm tf (shiftOp l) d b bs
  | mov r => exact move tf d r bs
  | li x => exact literal tf d x bs
  | li32 x => exact small tf d x bs
  | zero => exact clear tf d bs
  | dec r => exact lea tf d r (-1) bs
  | addOffset r k => exact lea tf d r k bs
  | rr op r => exact binary tf op (of_decide_eq_true ok) d r bs
  | ri op k => exact immediate tf op (of_decide_eq_true ok) d k bs

inductive Ins where
  | set (d : Reg) (i : Data)
  | go (off : Rel)
  | branchZero (r : Reg) (nz taken : Bool) (off : Rel)

def ccOf (nz : Bool) : X64Cond := if nz then .ne else .e

theorem checked {α : Type} {pred : Prop} [Decidable pred] {x y : α}
    (h : (if pred then some x else none) = some y) : pred ∧ x = y := by
  by_cases hp : pred <;> simp [hp] at h
  exact ⟨hp,h⟩

def stepAt (loaded : ByteArray → Addr → List Byte → Bool)
    (code : ByteArray) (c : Guard) (u : Cursor) : Ins → Option Cursor
  | .set d i =>
    if d ≠ rsp ∧ d ≠ rbp ∧ i.valid = true ∧ loaded code u.addr (i.bytes d) = true then
      some ⟨u.addr.add (i.bytes d).length,writes u.bank d (i.term u.bank d)⟩
    else none
  | .go off =>
    let dst := u.addr.add (jmp off).length + delta off
    if loaded code u.addr (jmp off) && dst.canonical prof.feat.la57 then some ⟨dst,u.bank⟩
    else none
  | .branchZero r nz taken off =>
    let b := jcc (ccOf nz) off
    let next := (u.addr.add 3).add b.length
    let dst := next + delta off
    if checksGuard u.bank r (if taken then nz else !nz) c &&
        loaded code u.addr (test64rr r r) && loaded code (u.addr.add 3) b &&
        dst.canonical prof.feat.la57 then
      some ⟨if taken then dst else next,u.bank⟩
    else none

abbrev step := stepAt loaded

def isa : ISA Ins where
  base := 0x20000
  args := inputs [(6,0),(2,1),(1,2),(8,3),(9,4)]
  step := step
  ret := fun code pc => loaded code pc ret

abbrev Stream := State × Nat

def Reach (o : Oracle) (s t : Stream) : Prop :=
  ∃ n, runX64Steps prof o n s.1 s.2 = some t

theorem trans {o : Oracle} {a b c : Stream} (h : Reach o a b) (j : Reach o b c) : Reach o a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := j
  refine ⟨n+m,?_⟩
  rw [runX64Steps_add,hn]
  exact hm

theorem one {P : State → Prop} (h : One s P) (o : Oracle) (k : Nat) :
    ∃ t, Reach o (s,k) t ∧ P t.1 := by
  obtain ⟨t,i,hr,hp⟩ := h o k
  exact ⟨(t,i),⟨1,hr⟩,hp⟩

private theorem cond_eq {r : Reg} {nz taken : Bool}
    (flag : t.cpu.rflags.zf = (s.cpu.gpr.get r == 0))
    (value : (file s r != 0) = if taken then nz else !nz) :
    { t.cpu.rflags with rf := false }.cond (ccOf nz).code = taken := by
  have v : (!(s.cpu.gpr.get r == 0)) = (if taken then nz else !nz) := value
  cases nz <;> cases taken <;>
    simp [ccOf,X64Cond.code,Rflags.cond,flag] at v ⊢ <;> simp_all

theorem advance (o : Oracle) {p : Stream} {u v : Cursor} {c : Guard} {i : Ins} {ρ : Values}
    (h : Ready code p.1 u.addr) (hc : Enabled ρ c) (hg : Holds ρ u.bank (file p.1))
    (ok : step code c u i = some v) :
    ∃ q, Reach o p q ∧ Ready code q.1 v.addr ∧ Holds ρ v.bank (file q.1) := by
  cases i with
  | set d i =>
    dsimp only [step,stepAt] at ok
    obtain ⟨⟨hs,hb,valid,bs⟩,rfl⟩ := checked ok
    obtain ⟨q,rq,g⟩ := one (i.run d h.tf valid (h.bytes bs)) o p.2
    rw [h.rip] at g
    refine ⟨q,rq,h.next g (gprs_get_set_ne _ hs _)
      (gprs_get_set_ne _ hb _),hg.write ?_ ?_⟩
    · intro e he
      unfold file
      rw [g.gprs_eq,gprs_get_set_self]
      exact Data.sound hg valid he
    · intro r ne
      unfold file
      rw [g.gprs_eq,gprs_get_set_ne _ ne.symm]
  | go off =>
    dsimp only [step,stepAt] at ok
    obtain ⟨cond,rfl⟩ := checked ok
    obtain ⟨bs,can⟩ := Bool.and_eq_true_iff.mp cond
    rw [← h.rip] at can
    obtain ⟨q,rq,g⟩ := one (branch h.tf off (h.bytes bs) can) o p.2
    rw [h.rip] at g
    refine ⟨q,rq,h.next g rfl rfl,?_⟩
    unfold file
    rw [g.gprs_eq]
    exact hg
  | branchZero r nz taken off =>
    dsimp only [step,stepAt] at ok
    obtain ⟨cond,rfl⟩ := checked ok
    simp only [Bool.and_eq_true] at cond
    obtain ⟨⟨⟨test,bs⟩,jb⟩,can⟩ := cond
    obtain ⟨w,rw',gw,flag⟩ := one (testReg h.tf r (h.bytes bs)) o p.2
    rw [h.rip] at gw
    have hw := h.next gw rfl rfl
    rw [← hw.rip] at can
    obtain ⟨q,rq,g⟩ := one (conditional hw.tf (ccOf nz) off (hw.bytes jb) can) o w.2
    rw [cond_eq (nz := nz) (taken := taken) flag (hg.test hc test),hw.rip] at g
    refine ⟨q,trans rw' rq,hw.next g rfl rfl,?_⟩
    unfold file
    rw [g.gprs_eq,gw.gprs_eq]
    exact hg

def End (s : State) (v : UInt64) := s.cpu.rip = 0x100 ∧
  s.cpu.gpr.rsp = 0x12000 ∧ s.cpu.gpr.rax = v.toBitVec

def machine (code : ByteArray) (o : Oracle) : Semantics isa code Stream where
  entry := fun args => (x64CallEntry code args,0)
  reach := Reach o
  refl := fun _ => ⟨0,rfl⟩
  trans := trans
  ready := fun s => Ready code s.1
  file := fun s => file s.1
  final := fun s => End s.1
  start := by
    intro args _
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
    intro r e he
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
    have mem := lookup_mem hx
    change (r,x) ∈ ([(6,0),(2,1),(1,2),(8,3),(9,4)] : List (Reg × VReg)) at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
  advance := advance o
  finish := by
    intro p pc h ok
    exact one (returnToCaller h.tf code (h.bytes ok) h.mem h.sp h.pk h.ac h.sh) o p.2

/-- LEA [x+x+1] has the same wraparound as shift followed by tag insertion. -/
theorem lea_tag (x : UInt64) : x + x + (1 : UInt64) = ((x <<< (1 : UInt64)) ||| (1 : UInt64)) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, UInt64.toNat_add,
    UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
  have eq : x.toNat * 2 ^ (1 % 64) % 2^64 = 2^1 * (x.toNat % 2^63) := by
    change x.toNat * 2 % 2^64 = 2 * (x.toNat % 2^63)
    omega
  rw [eq, ← Nat.two_pow_add_eq_or_of_lt (by decide : 1 < 2^1)]
  omega

theorem comparison_untag (cc : CmpCond) (w : Bool) (x y : UInt64) :
    let b := evalCmp cc w x y
    (((b <<< 1) ||| 1) >>> 1) = b := by
  have bit (s : Bool) :
      let b : UInt64 := if s then 1 else 0
      (((b <<< 1) ||| 1) >>> 1) = b := by cases s <;> rfl
  exact bit _

/-- BT leaves the low bit in CF. The even path replaces it by unsigned
    borrow. This is precisely the IR test for an immediate or small word. -/
theorem guard_carry (x limit : UInt64) :
    ((x &&& 1 ||| evalCmp .ult false x limit) != 0) =
      (if (x &&& 1) != 0 then true else decide (x < limit)) := by
  by_cases h : x < limit
  · have ne : ((x &&& 1) ||| 1) ≠ 0 := by
      intro e
      have b := congrArg (fun z : UInt64 => z.toBitVec.getLsbD 0) e
      simp at b
    simp [evalCmp,h,ne]
  · by_cases z : x &&& 1 = 0 <;> simp [evalCmp,h,z]

theorem call_alignment (gpr simd : Nat) :
    (8 * (gpr + (if gpr % 2 = 0 then 0 else 1)) + 16 * simd) % 16 = 0 := by
  split <;> omega

theorem scalar_bytes :
    (X64.heapFloatLoad 9 X64.r12 24).view = [0xf3,0x47,0x0f,0x7e,0x4c,0x23,0x18] ∧
    (X64.encMov64ri X64.rax 0).view = [0x31,0xc0] ∧
    (X64.encMov64ri X64.rax 0xffffffff).view = [0xb8,0xff,0xff,0xff,0xff] := by decide +kernel

end Sinter.Cert.Cfg.X
