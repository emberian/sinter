/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.NativeIsaSim

/-!
# Translation validation for scalar control flow

A certificate is a finite graph. A vertex names an SSA instruction, a native
address and the values available there. Arcs describe *instruction encodings*.
The validator checks both arms, including the destination of every jump.
It forgets intermediate expressions at the next vertex. Consequently a cycle
needs one finite check, independent of the input and the number of iterations.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Sinter.Cert.Cfg
open Sinter.Ir Sinter.Backend Compositional ZellicX86

/-- Nonwrapping interval for an eight-byte machine stack slot. The arena
    interval includes the guard tail used by unaligned masked operations. -/
structure Isolated (slot : Addr) (v : ArenaView) : Prop where
  wf : v.wf = true
  stack : slot.toNat + 8 ≤ 2^64
  arena : v.basePtr.toNat + v.bytes.size ≤ 2^64
  apart : slot.toNat + 8 ≤ v.basePtr.toNat ∨ v.basePtr.toNat + v.bytes.size ≤ slot.toNat

def maskedAddress (v : ArenaView) (x : UInt64) (disp : UInt32) : Addr :=
  Addr.add v.basePtr.toBitVec (v.maskedOff x disp)

theorem Isolated.masked {slot : Addr} {v : ArenaView} (h : Isolated slot v)
    (x : UInt64) (disp : UInt32) (w : MemWidth) :
    let a := maskedAddress v x disp
    a.toNat + w.bytes ≤ 2^64 ∧
      (slot.toNat + 8 ≤ a.toNat ∨ a.toNat + w.bytes ≤ slot.toNat) := by
  have hv := v.maskedOff_in_bounds h.wf x disp w
  have pos : 0 < w.bytes := by cases w <;> decide
  have bound := h.arena
  have sep := h.apart
  have addr : (maskedAddress v x disp).toNat = v.basePtr.toNat + v.maskedOff x disp := by
    simp only [maskedAddress,Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat,UInt64.toNat_toBitVec]
    omega
  dsimp only
  rw [addr]
  omega

inductive Term where
  | var (r : VReg)
  | lit (v : UInt64)
  | bin (op : AluOp) (x y : Term)
  | select (c t f : Term)
  | load (mask : UInt64) (bytes : Array UInt8) (w : MemWidth) (z : Bool) (idx : Term) (disp : UInt32)
  | cmp (cc : CmpCond) (w : Bool) (x y : Term)
  deriving DecidableEq

abbrev Values := VReg → UInt64

def Term.val (ρ : Values) : Term → UInt64
  | .var r => ρ r
  | .lit x => x
  | .bin op x y => (evalAlu op (x.val ρ) (y.val ρ)).getD 0
  | .load mask data w z i disp =>
    ArenaView.readMasked ⟨0,mask,0,⟨data⟩⟩ w z (i.val ρ) disp
  | .select c t f => if c.val ρ != 0 then t.val ρ else f.val ρ
  | .cmp cc w x y => evalCmp cc w (x.val ρ) (y.val ρ)

/-- Parallel substitution. All right hand sides read the old register file. -/
abbrev Subst := VReg → Term

def put (σ : Subst) (d : VReg) (e : Term) : Subst := fun r => if d = r then e else σ r

def rename (σ : Subst) (formals : List VReg) (es : List Term) : Subst :=
  (formals.zip es).foldl (fun t p => put t p.1 p.2) σ

def Models (ρ : Values) (σ : Subst) (regs : Array UInt64) :=
  ∀ r, rdReg regs r = (σ r).val ρ

theorem Models.write {ρ : Values} {σ : Subst} {regs : Array UInt64}
    (h : Models ρ σ regs) (d : VReg) (e : Term) (hd : d.toNat < regs.size) :
    Models ρ (put σ d e) (wrReg regs d (e.val ρ)) := by
  intro r
  unfold put
  split
  · subst r
    exact rdRegAt_wrRegAt_self _ _ _ hd
  · rename_i hn
    exact (rdRegAt_wrRegAt_ne regs hn _).trans (h r)

/-- A load freezes the bytes in the term. A subsequent store to the same
    view therefore cannot change the meaning of a register already loaded. -/
theorem Models.load {ρ : Values} {σ : Subst} {regs : Array UInt64}
    (h : Models ρ σ regs) (v : ArenaView) (w : MemWidth) (z : Bool)
    (d i : VReg) (off : UInt32) (hd : d.toNat < regs.size) :
    Models ρ (put σ d (.load v.maskPow2Minus1 v.bytes.data w z (σ i) off))
      (wrReg regs d (v.readMasked w z (rdReg regs i) off)) := by
  rw [h i]
  exact h.write d (.load v.maskPow2Minus1 v.bytes.data w z (σ i) off) hd

theorem Models.store {ρ : Values} {σ : Subst} {regs : Array UInt64}
    (h : Models ρ σ regs) (v : ArenaView) (w : MemWidth) (i r : VReg) (off : UInt32) :
    v.writeMasked w (rdReg regs i) off (rdReg regs r) =
      v.writeMasked w ((σ i).val ρ) off ((σ r).val ρ) := by rw [h i,h r]

theorem Models.bind {ρ : Values} {σ : Subst} {regs : Array UInt64}
    (h : Models ρ σ regs) (fs : List VReg) (es : List Term)
    (hd : ∀ r ∈ fs, r.toNat < regs.size) :
    let rs := bindParams regs fs (es.map (Term.val ρ))
    rs.size = regs.size ∧ Models ρ (rename σ fs es) rs := by
  induction fs generalizing σ regs es with
  | nil => exact ⟨rfl,h⟩
  | cons f fs ih =>
    cases es with
    | nil => exact ⟨rfl,h⟩
    | cons e es =>
      have sz : (wrReg regs f (e.val ρ)).size = regs.size := wrRegAt_size ..
      have a := ih (h.write f e (hd _ (by simp))) es (by
        intro r hr
        rw [sz]
        exact hd r (by simp [hr]))
      exact ⟨a.1.trans sz, a.2⟩

structure Point where
  block : UInt16
  pc : UInt32
  deriving DecidableEq

inductive Dest where
  | toPoint (p : Point) (σ : Subst)
  | out (r : VReg)

def jump (fn : SinterFunc) (t o : UInt16) (n : UInt8) : Option Dest :=
  if h : t.toNat < fn.blocks.size then
    let b := fn.blocks[t.toNat]
    match fn.getArgs o n, fn.getArgs b.paramsOff b.paramsCnt with
    | some xs, some fs =>
      if fs.all (fun r => r.toNat < fn.numRegs.toNat) then
        some (.toPoint ⟨t,b.startOp⟩ (rename .var fs (xs.map Term.var)))
      else none
    | _, _ => none
  else none

def assign (fn : SinterFunc) (p : Point) (d : VReg) (e : Term) : Option Dest :=
  if d.toNat < fn.numRegs.toNat then
    some (.toPoint ⟨p.block, p.pc+1⟩ (put .var d e))
  else none

def sext (v : UInt32) := UInt64.ofBitVec (v.toBitVec.signExtend 64)

def allowed : AluOp → Bool
  | .add64 | .sub64 | .and64 | .or64 | .xor64 | .shl64 | .lshr64 | .ashr64 | .mul64
  | .add32 | .sub32 | .and32 | .or32 | .xor32 | .shl32 | .lshr32 | .ashr32 | .mul32 => true
  | _ => false

def target (fn : SinterFunc) (p : Point) (taken : Bool) : SinterSlot → Option Dest
  | .const64 _ d v => assign fn p d (.lit v)
  | .mov _ d a => assign fn p d (.var a)
  | .alu op d a b =>
    if allowed op then assign fn p d (.bin op (.var a) (.var b)) else none
  | .aluImm op d a v =>
    if allowed op then assign fn p d (.bin op (.var a) (.lit (sext v))) else none
  | .select _ d c t f => assign fn p d (.select (.var c) (.var t) (.var f))
  | .cmp cc w d a b => assign fn p d (.cmp cc w (.var a) (.var b))
  | .observePt .. => some (.toPoint ⟨p.block,p.pc+1⟩ .var)
  | .br t o n _ => jump fn t o n
  | .brCond _ t o n f q k _ => if taken then jump fn t o n else jump fn f q k
  | .ret _ r _ => some (.out r)
  | _ => none

def test : SinterSlot → Option VReg
  | .brCond c .. => some c
  | _ => none

def choose (ρ : Values) (sl : SinterSlot) : Bool := (test sl).any fun c => ρ c != 0

structure Here (fn : SinterFunc) (p : Point) (st : ExecState) (idx : UInt16 := 0) : Prop where
  func : st.funcId = idx
  block : st.blkId = p.block
  pc : st.pc = p.pc
  frames : st.frames = []
  size : st.regs.size = fn.numRegs.toNat

def Corresponds (fn : SinterFunc) (idx : UInt16) (ar : Array ArenaView) (ρ : Values) (d : Dest) (z : Option StepOutcome) : Prop :=
  match d, z with
  | .out r, some (.returned v mem _) => mem = ar ∧ v = ρ r
  | .toPoint p σ, some (.next st) => (Here fn p st idx ∧ st.arenas = ar) ∧ Models ρ σ st.regs
  | _, _ => False

private def doJump (fn : SinterFunc) (st : ExecState) (t o : UInt16) (n : UInt8) :=
  if h : t.toNat < fn.blocks.size then
    let b := fn.blocks[t.toNat]
    match fn.getArgs o n, fn.getArgs b.paramsOff b.paramsCnt with
    | some xs, some fs =>
      some (StepOutcome.next { st with
        blkId := t, pc := b.startOp, regs := bindParams st.regs fs (xs.map (rdReg st.regs)),
        regsHi := bindParamsHi st.regs.size st.regsHi fs (xs.map (rdReg st.regsHi)) })
    | _, _ => none
  else none

section
variable {idx : UInt16}

private theorem jump_sound {fn : SinterFunc} {st : ExecState} {p : Point} {d : Dest}
    (hs : Here fn p st idx) (t o : UInt16) (n : UInt8) (h : jump fn t o n = some d) :
    Corresponds fn idx st.arenas (rdReg st.regs) d (doJump fn st t o n) := by
  unfold jump at h
  unfold doJump
  split at h <;> try contradiction
  rename_i ht
  rw [dite_eq_left ht]
  dsimp only at h ⊢
  split at h <;> try contradiction
  rename_i xs fs hx hf
  split at h <;> try contradiction
  rename_i hb
  cases h
  have i : Models (rdReg st.regs) .var st.regs := fun _ => rfl
  have a := i.bind fs (xs.map Term.var) (by simpa [hs.size] using hb)
  simp only [List.map_map, show Term.val (rdReg st.regs) ∘ Term.var = rdReg st.regs from rfl] at a
  exact ⟨⟨⟨hs.func,rfl,rfl,hs.frames,a.1.trans hs.size⟩,rfl⟩, a.2⟩

private theorem assign_sound {fn : SinterFunc} {st : ExecState} {p : Point} {d : Dest}
    (hs : Here fn p st idx) (dst : VReg) (e : Term) (hi : Array UInt64)
    (h : assign fn p dst e = some d) :
    Corresponds fn idx st.arenas (rdReg st.regs) d (some (.next { st with
      pc := st.pc + 1, regs := wrReg st.regs dst (e.val (rdReg st.regs)), regsHi := hi })) := by
  unfold assign at h
  split at h <;> try contradiction
  rename_i hd
  cases h
  have i : Models (rdReg st.regs) .var st.regs := fun _ => rfl
  exact ⟨⟨⟨hs.func,hs.block,congrArg (· + 1) hs.pc,hs.frames,
    (wrRegAt_size ..).trans hs.size⟩,rfl⟩, i.write dst e (hs.size.symm ▸ hd)⟩

theorem target_sound {m : SinterModule} {fn : SinterFunc} {p : Point} {sl : SinterSlot}
    {st : ExecState} {d : Dest} (hm : m.funcs[idx.toNat]? = some fn)
    (hs : Here fn p st idx) (hb : p.block.toNat < fn.blocks.size)
    (hi : fn.getSlot? p.pc.toNat = some sl)
    (ht : target fn p (choose (rdReg st.regs) sl) sl = some d) :
    Corresponds fn idx st.arenas (rdReg st.regs) d (stepState m st) := by
  have hf : st.funcId.toNat < m.funcs.size := by
    rw [hs.func]
    exact (Array.getElem?_eq_some_iff.mp hm).choose
  have he : m.funcs[st.funcId.toNat] = fn := by
    have he : m.funcs[st.funcId.toNat]? = some fn := by rw [hs.func]; exact hm
    exact (Array.getElem?_eq_some_iff.mp he).choose_spec
  have hh : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by
    rw [he,hs.block]; exact hb
  have slot : fn.getSlot? st.pc.toNat = some sl := hs.pc.symm ▸ hi
  unfold stepState stepWith
  rw [dite_eq_left hf, dite_eq_left hh, he, slot]
  cases sl with
  | const64 _ dst v =>
    exact assign_sound hs dst (.lit v) (wrRegHi st.regs.size st.regsHi dst 0) ht
  | mov _ dst a =>
    exact assign_sound hs dst (.var a) (wrRegHi st.regs.size st.regsHi dst (rdReg st.regsHi a)) ht
  | alu op dst a b =>
    cases op <;> simp only [target, allowed, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq] at ht <;> first | contradiction | exact assign_sound hs _ _ st.regsHi ht
  | aluImm op dst a v =>
    cases op <;> simp only [target, allowed, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq] at ht <;> first | contradiction | exact assign_sound hs _ _ st.regsHi ht
  | select _ dst c t f =>
    exact assign_sound hs dst (.select (.var c) (.var t) (.var f))
      (wrRegHi st.regs.size st.regsHi dst
        (if rdReg st.regs c != 0 then rdReg st.regsHi t else rdReg st.regsHi f)) ht
  | cmp cc w dst a b => exact assign_sound hs dst (.cmp cc w (.var a) (.var b)) st.regsHi ht
  | observePt =>
    simp only [target, Option.some.injEq] at ht
    subst d
    exact ⟨⟨⟨hs.func,hs.block,congrArg (· + 1) hs.pc,hs.frames,hs.size⟩,rfl⟩, fun _ => rfl⟩
  | br t o n _ => exact jump_sound hs t o n ht
  | brCond c t o n f q k _ =>
    dsimp only [target,choose,test,Option.any] at ht ⊢
    cases hc : (rdReg st.regs c != 0) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    · exact jump_sound hs f q k ht
    · exact jump_sound hs t o n ht
  | ret =>
    simp only [target, Option.some.injEq] at ht
    subst d
    dsimp only
    rw [hs.frames]
    exact ⟨rfl,rfl⟩
  | _ => simp [target] at ht

end

/-! ## A finite check on instruction paths -/

abbrev Bank := Reg → Option Term
abbrev File := Reg → UInt64
abbrev Guard := Option (VReg × Bool)

def Holds (ρ : Values) (x : Bank) (g : File) :=
  ∀ r e, x r = some e → g r = e.val ρ

def Enabled (ρ : Values) : Guard → Prop
  | none => True
  | some (r,b) => (ρ r != 0) = b

def writes (x : Bank) (d : Reg) (v : Option Term) : Bank :=
  fun r => if r = d then v else x r

theorem Holds.write {ρ : Values} {x : Bank} {g g' : File} {d : Reg} {v : Option Term}
    (h : Holds ρ x g) (self : ∀ e, v = some e → g' d = e.val ρ)
    (other : ∀ r, r ≠ d → g' r = g r) : Holds ρ (writes x d v) g' := by
  intro r e eq
  unfold writes at eq
  split at eq
  · subst r; exact self _ eq
  · rename_i ne; exact (other r ne).trans (h r e eq)

def checksGuard (x : Bank) (r : Reg) (nonzero : Bool) : Guard → Bool
  | some (v,b) => decide (x r = some (.var v)) && b == nonzero
  | none => false

theorem Holds.test {ρ : Values} {x : Bank} {g : File} {r : Reg} {b : Bool} {c : Guard}
    (h : Holds ρ x g) (hc : Enabled ρ c) (ok : checksGuard x r b c = true) :
    (g r != 0) = b := by
  cases c with
  | none => contradiction
  | some p =>
    rcases p with ⟨v,i⟩
    simp only [checksGuard,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    rw [h _ _ ok.1, ← ok.2]
    exact hc

structure Cursor where
  addr : Addr
  bank : Bank

/-- The address, bytes, and symbolic input bank determine whether an instruction
    can occur on the path. No runtime arguments enter this check. -/
structure ISA (I : Type) where
  base : Addr
  args : Bank
  step : ByteArray → Guard → Cursor → I → Option Cursor
  ret : ByteArray → Addr → Bool

structure Semantics {I : Type} (a : ISA I) (code : ByteArray) (S : Type) where
  entry : List UInt64 → S
  reach : S → S → Prop
  refl : ∀ s, reach s s
  trans : ∀ {s t u}, reach s t → reach t u → reach s u
  ready : S → Addr → Prop
  file : S → File
  final : S → UInt64 → Prop
  start : ∀ args, args.length ≤ 5 → ready (entry args) a.base ∧
    Holds (fun r => args[r.toNat]?.getD 0) a.args (file (entry args))
  advance : ∀ {s c u i v ρ}, ready s u.addr → Enabled ρ c → Holds ρ u.bank (file s) →
    a.step code c u i = some v → ∃ t, reach s t ∧ ready t v.addr ∧ Holds ρ v.bank (file t)
  finish : ∀ {s pc}, ready s pc → a.ret code pc = true → ∃ t, reach s t ∧ final t (file s 0)

variable {I S : Type} {a : ISA I} {code : ByteArray}

def walk (a : ISA I) (code : ByteArray) (c : Guard) : Cursor → List I → Option Cursor
  | u, [] => some u
  | u, i :: is => (a.step code c u i).bind fun v => walk a code c v is

theorem walk_sound (M : Semantics a code S) {c : Guard} {s : S} {u v : Cursor}
    {is : List I} {ρ : Values} (ok : walk a code c u is = some v)
    (h : M.ready s u.addr) (hc : Enabled ρ c) (hg : Holds ρ u.bank (M.file s)) :
    ∃ t, M.reach s t ∧ M.ready t v.addr ∧ Holds ρ v.bank (M.file t) := by
  induction is generalizing u s with
  | nil =>
    cases ok
    exact ⟨_,M.refl _,h,hg⟩
  | cons i is ih =>
    rw [walk,Option.bind_eq_some_iff] at ok
    obtain ⟨w,one,tail⟩ := ok
    obtain ⟨t,rt,ht,gt⟩ := M.advance h hc hg one
    obtain ⟨z,rz,hz,gz⟩ := ih tail ht gt
    exact ⟨_,M.trans rt rz,hz,gz⟩

structure Node (I : Type) where
  pos : Point
  addr : Addr
  live : List (Reg × VReg)
  no : List I
  yes : List I := no

/-- A native instruction boundary with its actual allocation. The function
    index disambiguates a PC in a callee from a PC in its caller. -/
structure Site where
  func : Nat
  block : Nat
  pc : Nat
  addr : Addr
  plan : AllocPlan
  live : List VReg

structure Graph (I : Type) where
  prologue : List I
  nodes : List (Node I)
  sites : List Site := []

def inputs (live : List (Reg × VReg)) : Bank :=
  fun r => (live.lookup r).map Term.var

namespace X
/-- Two-address x86 instructions may reuse the right operand of a
    commutative SSA operation. Keep subtraction and shifts ordered. -/
def swapped : Term → Option Term
  | .bin op a b =>
    match op with
    | .add64 | .and64 | .or64 | .xor64 | .mul64
    | .add32 | .and32 | .or32 | .xor32 | .mul32 => some (.bin op b a)
    | _ => none
  | _ => none

def denotes (o : Option Term) (e : Term) : Bool :=
  decide (o = some e) || (swapped e).any (fun e' => decide (o = some e'))

theorem denotes_sound {o : Option Term} {e : Term} (ρ : Values) (h : denotes o e = true) :
    ∃ e', o = some e' ∧ e'.val ρ = e.val ρ := by
  simp only [denotes,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact ⟨_,rfl,rfl⟩
  cases he : swapped e <;> rw [he] at h <;> try contradiction
  rename_i u
  refine ⟨u,of_decide_eq_true h,?_⟩
  cases e <;> try contradiction
  rename_i op a b
  cases op <;> try contradiction
  all_goals
    cases he
    simp only [Term.val,evalAlu,Option.getD_some]
    first | exact UInt64.add_comm .. | exact UInt64.and_comm .. | exact UInt64.or_comm .. |
      exact UInt64.xor_comm .. | exact UInt64.mul_comm .. |
      (apply congrArg UInt32.toUInt64
       first
       | exact UInt32.add_comm ..
       | exact UInt32.and_comm ..
       | exact UInt32.or_comm ..
       | exact UInt32.xor_comm ..
       | exact UInt32.mul_comm ..)

end X

def matchesNode (p : Point) (σ : Subst) (v : Cursor) (n : Node I) : Bool :=
  decide (p = n.pos) && v.addr == n.addr &&
    n.live.all fun (r,x) => X.denotes (v.bank r) (σ x)

def passes (a : ISA I) (code : ByteArray) (g : Graph I) (v : Cursor) : Dest → Bool
  | .toPoint p σ => g.nodes.any (matchesNode p σ v)
  | .out r => decide (v.bank 0 = some (.var r)) && a.ret code v.addr

def checkArc (a : ISA I) (code : ByteArray) (g : Graph I) (fn : SinterFunc) (n : Node I)
    (sl : SinterSlot) (b : Bool) : Bool :=
  let c := (test sl).map (·,b)
  match target fn n.pos b sl, walk a code c ⟨n.addr,inputs n.live⟩ (if b then n.yes else n.no) with
  | some d, some v => passes a code g v d
  | _, _ => false

def checkNode (a : ISA I) (code : ByteArray) (g : Graph I) (fn : SinterFunc) (n : Node I) :=
  n.pos.block.toNat < fn.blocks.size &&
    match fn.getSlot? n.pos.pc.toNat with
    | some sl => checkArc a code g fn n sl false && checkArc a code g fn n sl true
    | none => false

def arity (m : SinterModule) := (entryFormals m.funcs[m.entryFunc.toNat]!).length

/-- The same entry as evalModule with the high words supplied by a
preceding tail transfer. The caller may have materialized the zeroes. -/
def invoke (fuel : Nat) (m : SinterModule) (args : List UInt64) (vs : Array ArenaView)
    (hi : Array UInt64) (snaps : List ObserveSnap := []) : Option StepOutcome :=
  if hf : m.entryFunc.toNat < m.funcs.size then
    let fn := m.funcs[m.entryFunc.toNat]
    if hb : 0 < fn.blocks.size then
      let b := fn.blocks[0]
      match fn.getArgs b.paramsOff b.paramsCnt with
      | some fs =>
        if fs.length == args.length then
          runSteps fuel m {
            funcId := m.entryFunc,blkId := 0,pc := b.startOp,frames := [],
            snaps,arenas := vs,regsHi := hi,
            regs := bindParams (Array.replicate fn.numRegs.toNat 0) fs args}
        else none
      | none => none
    else none
  else none

theorem invoke_entry {fuel m args vs} : invoke fuel m args vs #[] = evalModule fuel m args vs := rfl

theorem invoke_zero {m args vs hi snaps} : invoke 0 m args vs hi snaps = none := by
  unfold invoke
  repeat' first | rfl | split | dsimp only

/-- A unary relay neither changes nor captures the argument. -/
def forward (fn : SinterFunc) : Option UInt16 := do
  guard (fn.numRegs == 2 && decide (fn.blocks[0]? = some ⟨0,1,0,1,1⟩) &&
    fn.getArgs 0 1 == some [0])
  let .tailCall target 0 1 1 ← fn.getSlot? 0 | none
  return target

theorem reroot (m : SinterModule) (target : UInt16) (k : Nat) (st : ExecState) :
    runSteps k m st = runSteps k {m with entryFunc := target} st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    have eq : stepState m st = stepState {m with entryFunc := target} st := rfl
    rw [runSteps,runSteps,eq]
    split <;> first | rfl | exact ih _

theorem invoke_tail {m : SinterModule} {x vs hi fuel fn target out snaps pc off tok}
    (row : m.funcs[m.entryFunc.toNat]? = some fn) (hb : 0 < fn.blocks.size)
    (slot : fn.getSlot? (UInt32.toNat pc) = some (.tailCall target off 1 tok))
    (formals : fn.getArgs off 1 = some [0]) (arityTarget : arity {m with entryFunc := target} = 1)
    (ev : runSteps (fuel+1) m ⟨m.entryFunc,0,pc,#[x,0],hi,[],vs,snaps⟩ = some out) :
    ∃ hi', invoke fuel {m with entryFunc := target} [x] vs hi' snaps = some out := by
  obtain ⟨hf,atFn⟩ := Array.getElem?_eq_some_iff.mp row
  let st : ExecState := ⟨m.entryFunc,0,pc,#[x,0],hi,[],vs,snaps⟩
  change runSteps (fuel+1) m st = _ at ev
  rw [runSteps] at ev
  unfold stepState stepWith at ev
  simp only [st,dite_eq_left hf,atFn,show (0 : UInt16).toNat = 0 from rfl,dite_eq_left hb,
    slot,formals] at ev
  have hc : target.toNat < m.funcs.size := by
    apply Classical.byContradiction; intro hn
    rw [dite_eq_right hn] at ev; contradiction
  rw [dite_eq_left hc] at ev
  have hcb : 0 < m.funcs[target.toNat].blocks.size := by
    apply Classical.byContradiction; intro hn
    rw [dite_eq_right hn] at ev; contradiction
  rw [dite_eq_left hcb] at ev
  cases formal : m.funcs[target.toNat].getArgs m.funcs[target.toNat].blocks[0].paramsOff
      m.funcs[target.toNat].blocks[0].paramsCnt with
  | none => rw [formal] at ev; contradiction
  | some ys =>
    rw [formal] at ev
    change (entryFormals m.funcs[target.toNat]!).length = 1 at arityTarget
    rw [getElem!_pos m.funcs _ hc,entryFormals,ite_eq_left hcb,
      getElem!_pos m.funcs[target.toNat].blocks 0 hcb,formal] at arityTarget
    change ys.length = 1 at arityTarget
    refine ⟨bindParamsHi m.funcs[target.toNat].numRegs.toNat
      (Array.replicate m.funcs[target.toNat].numRegs.toNat 0) ys ([0].map (rdReg hi)),?_⟩
    simp only [invoke,dite_eq_left hc,dite_eq_left hcb,formal,arityTarget,List.length_singleton,
      beq_self_eq_true,↓reduceIte]
    rw [← reroot]
    exact ev

theorem invoke_forward {m : SinterModule} {args vs hi fuel fn target out snaps}
    (row : m.funcs[m.entryFunc.toNat]? = some fn) (check : forward fn = some target)
    (arityTarget : arity {m with entryFunc := target} = 1)
    (ev : invoke (fuel+1) m args vs hi snaps = some out) :
    args.length = 1 ∧ ∃ hi', invoke fuel {m with entryFunc := target} args vs hi' snaps = some out := by
  unfold forward at check
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at check
  obtain ⟨_,g,sl,slot,h⟩ := check
  split at h <;> try contradiction
  cases h
  simp only [guard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  split at g <;> try contradiction
  rename_i ok
  obtain ⟨⟨regs,b⟩,formals⟩ := ok
  obtain ⟨hf,atFn⟩ := Array.getElem?_eq_some_iff.mp row
  obtain ⟨hb,atB⟩ := Array.getElem?_eq_some_iff.mp b
  unfold invoke at ev
  simp only [dite_eq_left hf,atFn,dite_eq_left hb,atB,formals,regs] at ev
  split at ev <;> try contradiction
  rename_i len
  have one : args.length = 1 := (beq_iff_eq.mp len).symm
  refine ⟨one,?_⟩
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
  exact invoke_tail (pc := 0) row hb slot formals arityTarget ev

theorem invoke_arity {m : SinterModule} {args vs k out hi snaps}
    (ev : invoke k m args vs hi snaps = some out) : arity m = args.length := by
  unfold invoke at ev
  split at ev <;> try contradiction
  rename_i hf
  dsimp only at ev
  split at ev <;> try contradiction
  rename_i hb
  split at ev <;> try contradiction
  rename_i fs eq
  split at ev <;> try contradiction
  rename_i len
  rw [arity,getElem!_pos m.funcs _ hf,entryFormals,ite_eq_left hb,getElem!_pos m.funcs[m.entryFunc.toNat].blocks 0 hb,eq]
  exact beq_iff_eq.mp len

theorem arity_eq {m : SinterModule} {args vs k out}
    (ev : evalModule k m args vs = some out) : arity m = args.length :=
  invoke_arity (hi := #[]) (snaps := []) (by rw [invoke_entry]; exact ev)

/-- Live inputs of each slot, in execution order, for graph inference. -/
def liveSets (fn : SinterFunc) (b : Liveness.Flow) (ins : List RegSet) :=
  (b.slots.foldr (init := (Liveness.liveOut ins b,[])) fun sl (after,sets) =>
    let before := joinRegs (after.filter fun v => !(slotDefs sl).contains v) (slotUses fn sl)
    (before,before :: sets)).2

def entryTerms (n : Nat) := (List.range n).map fun i => Term.var i.toUInt16

/-- The certificate uses the argument bank exposed by the selected
machine. The source arity can exceed the size of this bank when only
the available arguments are live. -/
def supportedCfgFragmentAt (limit : Nat) (a : ISA I) (code : ByteArray) (g : Graph I)
    (m : SinterModule) (entry : Cursor) : Bool :=
  match m.funcs[m.entryFunc.toNat]? with
  | none => false
  | some fn =>
    g.nodes.all (checkNode a code g fn) &&
    match fn.blocks[0]?, walk a code none entry g.prologue with
    | some b, some v =>
      match fn.getArgs b.paramsOff b.paramsCnt with
      | some fs =>
        fs.length ≤ limit && fs.length == fn.arity.toNat &&
        fs.all (fun f => f.toNat < fn.numRegs.toNat) &&
        g.nodes.any (matchesNode ⟨0,b.startOp⟩ (rename (fun _ => .lit 0) fs (entryTerms fs.length)) v)
      | none => false
    | _, _ => false

def supportedCfgFragmentWith (limit : Nat) (a : ISA I) (code : ByteArray) (g : Graph I) (m : SinterModule) : Bool :=
  supportedCfgFragmentAt limit a code g m ⟨a.base,a.args⟩

def supportedCfgFragment (a : ISA I) (code : ByteArray) (g : Graph I) (m : SinterModule) : Bool :=
  supportedCfgFragmentWith 5 a code g m

theorem lookup_mem {r : Reg} {x : VReg} {rs : List (Reg × VReg)}
    (h : rs.lookup r = some x) : (r,x) ∈ rs := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rcases a with ⟨k,v⟩
    by_cases e : r = k
    · subst k
      simp [List.lookup] at h
      simp [h]
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr e] using h))

theorem match_sound {p : Point} {σ : Subst} {v : Cursor} {n : Node I}
    {ρ : Values} {regs : Array UInt64} {f : File}
    (h : matchesNode p σ v n = true) (hρ : Models ρ σ regs) (hg : Holds ρ v.bank f) :
    p = n.pos ∧ v.addr = n.addr ∧ Holds (rdReg regs) (inputs n.live) f := by
  simp only [matchesNode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro r e he
  unfold inputs at he
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
  have hm := h.2 (r,x) (lookup_mem hx)
  obtain ⟨_,heq,hval⟩ := X.denotes_sound ρ hm
  exact (hg _ _ heq).trans (hval.trans (hρ x).symm)

private theorem checkArc_sound (M : Semantics a code S) {g : Graph I} {fn : SinterFunc}
    {n : Node I} {s : S} {sl : SinterSlot} {ρ : Values}
    (arc : checkArc a code g fn n sl (choose ρ sl) = true)
    (ready : M.ready s n.addr) (values : Holds ρ (inputs n.live) (M.file s)) :
    ∃ d v t, target fn n.pos (choose ρ sl) sl = some d ∧ passes a code g v d = true ∧
      M.reach s t ∧ M.ready t v.addr ∧ Holds ρ v.bank (M.file t) := by
  have hc : Enabled ρ ((test sl).map (·, choose ρ sl)) := by
    unfold choose
    cases test sl <;> first | trivial | rfl
  unfold checkArc at arc
  dsimp only at arc
  split at arc <;> try contradiction
  rename_i d v hd hv
  obtain ⟨t,ht⟩ := walk_sound M hv ready hc values
  exact ⟨d,v,t,hd,arc,ht⟩

theorem simulate_steps (M : Semantics a code S) {g : Graph I} {m : SinterModule}
    {fn : SinterFunc} (hm : m.funcs[m.entryFunc.toNat]? = some fn)
    (hall : ∀ n ∈ g.nodes, checkNode a code g fn n = true)
    {fuel : Nat} {st : ExecState} {s : S} {n : Node I} {out : StepOutcome}
    (hn : n ∈ g.nodes) (hs : Here fn n.pos st m.entryFunc)
    (h : M.ready s n.addr) (hg : Holds (rdReg st.regs) (inputs n.live) (M.file s))
    (ev : runSteps fuel m st = some out) :
    ∃ v sn t, out = .returned v st.arenas sn ∧ M.reach s t ∧ M.final t v := by
  induction fuel generalizing n st s with
  | zero => contradiction
  | succ k ih =>
    have ck := hall n hn
    simp only [checkNode, Bool.and_eq_true,decide_eq_true_eq] at ck
    obtain ⟨hb,ck⟩ := ck
    split at ck <;> try contradiction
    rename_i sl hi
    have arc : checkArc a code g fn n sl (choose (rdReg st.regs) sl) = true := by
      cases choose (rdReg st.regs) sl
      · exact (Bool.and_eq_true_iff.mp ck).1
      · exact (Bool.and_eq_true_iff.mp ck).2
    obtain ⟨d,w,t,hd,hp,rt,ht,gt⟩ := checkArc_sound M arc h hg
    have cor := target_sound hm hs hb hi hd
    rw [runSteps] at ev
    cases hstep : stepState m st with
    | none => rw [hstep] at ev; contradiction
    | some z =>
      rw [hstep] at ev cor
      cases z with
      | trapped => cases d <;> contradiction
      | returned rv ar' sn' =>
        cases ev
        cases d with
        | toPoint => contradiction
        | out x =>
          simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hp
          obtain ⟨u,ru,ret⟩ := M.finish ht hp.2
          rw [gt _ _ hp.1] at ret
          change ar' = st.arenas ∧ rv = rdReg st.regs x at cor
          exact ⟨rv,sn',_,by rw [cor.1],M.trans rt ru,cor.2.symm ▸ ret⟩
      | next st' =>
        cases d with
        | out => contradiction
        | toPoint p σ =>
          obtain ⟨n',hn',hm'⟩ := List.any_eq_true.mp hp
          change (Here fn p st' m.entryFunc ∧ st'.arenas = st.arenas) ∧ Models (rdReg st.regs) σ st'.regs at cor
          obtain ⟨eq,ea,ga⟩ := match_sound hm' cor.2 gt
          obtain ⟨v,sn,u,done,ru,hu⟩ := ih hn' (eq ▸ cor.1.1) (ea ▸ ht) ga ev
          exact ⟨v,sn,_,by rw [done,cor.1.2],M.trans rt ru,hu⟩

private theorem entryTerms_val (args : List UInt64) (h : args.length < 256) :
    (entryTerms args.length).map (Term.val (fun r => args[r.toNat]?.getD 0)) = args := by
  apply List.ext_getElem
  · simp [entryTerms]
  intro i _ hi
  simp only [entryTerms,List.getElem_map,List.getElem_range,Term.val]
  have eq : i.toUInt16.toNat = i := by
    rw [Nat.toUInt16_eq,UInt16.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  rw [eq,List.getElem?_eq_getElem hi,Option.getD_some]

private theorem emptyModels (ρ : Values) (n : Nat) :
    Models ρ (fun _ => .lit 0) (Array.replicate n 0) := by
  intro r
  simp [rdReg,Term.val]

/-- Start at a checked intermediate register bank, e.g. after a
machine-specific prologue whose steps have already been proved. -/
theorem simulate_invoked (M : Semantics a code S) {limit : Nat}
    {g : Graph I} {m : SinterModule} {entry : Cursor} {initial : S}
    (ok : supportedCfgFragmentAt limit a code g m entry = true)
    {args : List UInt64} {fuel : Nat} {ar : Array ArenaView} {out : StepOutcome}
    (start : args.length ≤ limit → M.ready initial entry.addr ∧
      Holds (fun r => args[r.toNat]?.getD 0) entry.bank (M.file initial))
    {hi : Array UInt64} {snaps : List ObserveSnap} (ev : invoke fuel m args ar hi snaps = some out) :
    ∃ v sn t, out = .returned v ar sn ∧ M.reach initial t ∧ M.final t v := by
  unfold supportedCfgFragmentAt at ok
  split at ok <;> try contradiction
  rename_i fn hm
  simp only [Bool.and_eq_true] at ok
  obtain ⟨hall,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i b w hb hw
  split at ok <;> try contradiction
  rename_i fs hf
  simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨small,arity⟩,bounds⟩,n,hn,hmatch⟩ := ok
  obtain ⟨h0,hfn⟩ := Array.getElem?_eq_some_iff.mp hm
  obtain ⟨h1,heq⟩ := Array.getElem?_eq_some_iff.mp hb
  unfold invoke at ev
  simp only [dite_eq_left h0,hfn,dite_eq_left h1,
    heq,hf] at ev
  split at ev <;> try contradiction
  rename_i hlen
  have len := beq_iff_eq.mp hlen
  let ρ : Values := fun r => args[r.toNat]?.getD 0
  have bd : args.length ≤ limit := len ▸ small
  obtain ⟨hr,hg⟩ := start bd
  obtain ⟨s,rs,hs,gs⟩ := walk_sound M hw hr (by trivial) hg
  have hbind := (emptyModels ρ fn.numRegs.toNat).bind fs (entryTerms fs.length) (by simpa using bounds)
  have init : (entryTerms fs.length).map (Term.val ρ) = args := by
    rw [len]
    apply entryTerms_val
    rw [← len,beq_iff_eq.mp arity]
    exact fn.arity.toNat_lt
  rw [init] at hbind
  obtain ⟨ep,ea,ga⟩ := match_sound hmatch hbind.2 gs
  have epos := congrArg Point.block ep
  have epc := congrArg Point.pc ep
  obtain ⟨v,sn,t,done,rt,ht⟩ := simulate_steps M hm (List.all_eq_true.mp hall) hn
    (st := { funcId := m.entryFunc, blkId := 0, pc := b.startOp, frames := [], snaps, arenas := ar,
             regsHi := hi, regs := bindParams (Array.replicate fn.numRegs.toNat 0) fs args })
    ⟨rfl,epos,epc,rfl,hbind.1.trans (by simp)⟩ (ea ▸ hs) ga ev
  exact ⟨v,sn,_,done,M.trans rs rt,ht⟩

theorem simulate_at (M : Semantics a code S) {limit : Nat}
    {g : Graph I} {m : SinterModule} {entry : Cursor} {initial : S}
    (ok : supportedCfgFragmentAt limit a code g m entry = true)
    {args : List UInt64} {fuel : Nat} {ar : Array ArenaView} {out : StepOutcome}
    (start : args.length ≤ limit → M.ready initial entry.addr ∧
      Holds (fun r => args[r.toNat]?.getD 0) entry.bank (M.file initial))
    (ev : evalModule fuel m args ar = some out) :
    ∃ v sn t, out = .returned v ar sn ∧ M.reach initial t ∧ M.final t v :=
  simulate_invoked M ok start (hi := #[]) (snaps := []) (by rw [invoke_entry]; exact ev)

theorem simulate_from_with (M : Semantics a code S) {limit : Nat}
    (start : ∀ args : List UInt64, args.length ≤ limit → M.ready (M.entry args) a.base ∧
      Holds (fun r => args[r.toNat]?.getD 0) a.args (M.file (M.entry args)))
    {g : Graph I} {m : SinterModule}
    (ok : supportedCfgFragmentWith limit a code g m = true)
    {args : List UInt64} {fuel : Nat} {ar : Array ArenaView} {out : StepOutcome}
    (ev : evalModule fuel m args ar = some out) :
    ∃ v sn t, out = .returned v ar sn ∧ M.reach (M.entry args) t ∧ M.final t v := by
  exact simulate_at M (entry := ⟨a.base,a.args⟩) ok (start args) ev

theorem simulate_from (M : Semantics a code S) {g : Graph I} {m : SinterModule}
    (ok : supportedCfgFragment a code g m = true)
    {args : List UInt64} {fuel : Nat} {ar : Array ArenaView} {out : StepOutcome}
    (ev : evalModule fuel m args ar = some out) :
    ∃ v sn t, out = .returned v ar sn ∧ M.reach (M.entry args) t ∧ M.final t v :=
  simulate_from_with M M.start ok ev

theorem simulate (M : Semantics a code S) {g : Graph I} {m : SinterModule}
    (ok : supportedCfgFragment a code g m = true)
    {args : List UInt64} {fuel : Nat} {v : UInt64} {ar : Array ArenaView} {sn : List ObserveSnap}
    (ev : evalModule fuel m args #[] = some (.returned v ar sn)) :
    ∃ t, M.reach (M.entry args) t ∧ M.final t v := by
  obtain ⟨_,_,t,eq,rt,ht⟩ := simulate_from M ok ev
  cases eq
  exact ⟨t,rt,ht⟩

/-! ## Execution certificates for graphs with stack and arena effects

A site describes a boundary before an SSA operation. At each visited site,
check all live registers (including spill words) and every byte of each
arena including guard tails. The SSA interpreter supplies the next site,
including calls, returns, tail transfers and backedges. Machine steps are
obtained exclusively by execution of the image. The path check is indexed
by the initial state, unlike the symbolic graph check above. -/
namespace Path

structure Machine (S : Type) where
  step : S → Option S
  pc : S → Addr
  read : S → AllocPlan → VReg → Option UInt64
  slot : S → UInt16 → Addr
  byte : S → Addr → UInt8
  endOK : S → UInt64 → Bool

def memoryOK (M : Machine S) (s : S) (ar : Array ArenaView) :=
  ar.toList.all fun v => v.wf && v.basePtr.toNat + v.bytes.size ≤ 2^64 &&
    (List.range v.bytes.size).all fun i =>
      v.bytes.data[i]? == some (M.byte s (Addr.add v.basePtr.toBitVec i))

theorem memoryOK_read {M : Machine S} {s : S} {ar : Array ArenaView}
    (ok : memoryOK M s ar = true) {v : ArenaView} (hv : v ∈ ar.toList)
    (x : UInt64) (disp : UInt32) (w : MemWidth) (i : Nat) (hi : i < w.bytes) :
    let j := v.maskedOff x disp + i
    v.bytes.data[j]? = some (M.byte s (Addr.add v.basePtr.toBitVec j)) := by
  simp only [memoryOK,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  have bound := v.maskedOff_in_bounds (ok v hv).1.1 x disp w
  exact (ok v hv).2 _ (List.mem_range.mpr (by omega))

def frameOK (M : Machine S) (s : S) (p : AllocPlan) (ar : Array ArenaView) :=
  (List.range p.numSpills.toNat).all fun n =>
    let a := M.slot s n.toUInt16
    decide (a.toNat + 8 ≤ 2^64) && ar.toList.all fun v =>
      decide (a.toNat + 8 ≤ v.basePtr.toNat ∨ v.basePtr.toNat + v.bytes.size ≤ a.toNat)

theorem frameOK_isolated {M : Machine S} {s : S} {ar : Array ArenaView} {p : AllocPlan}
    (bytes : memoryOK M s ar = true) (stack : frameOK M s p ar = true)
    {v : ArenaView} (hv : v ∈ ar.toList) {n : Nat} (hn : n < p.numSpills.toNat) :
    Isolated (M.slot s n.toUInt16) v := by
  simp only [memoryOK,frameOK,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bytes stack
  have h := stack n (List.mem_range.mpr hn)
  exact ⟨(bytes v hv).1.1,h.1,(bytes v hv).1.2,h.2 v hv⟩

def seek (M : Machine S) (addr : Addr) : Nat → S → Option S
  | 0, s => if M.pc s == addr then some s else none
  | k+1, s => if M.pc s == addr then some s else
      (M.step s).bind (seek M addr k)

def check (M : Machine S) (g : Graph I) (m : SinterModule) (limit : Nat) :
    Nat → ExecState → S → Bool
  | 0, _, _ => false
  | k+1, st, s =>
    match g.sites.find? (fun p => p.func == st.funcId.toNat && p.block == st.blkId.toNat &&
        p.pc == st.pc.toNat) with
    | none => false
    | some site =>
      match seek M site.addr limit s with
      | none => false
      | some t =>
        (site.live.all fun r => M.read t site.plan r == some (rdReg st.regs r)) &&
        memoryOK M t st.arenas && frameOK M t site.plan st.arenas &&
        match stepState m st with
        | some (.next st') => check M g m limit k st' t
        | some (.returned v ar _) =>
          (seek M 0x100 limit t).any fun u => M.endOK u v && memoryOK M u ar
        | _ => false

def checkEntry (M : Machine S) (g : Graph I) (m : SinterModule) (limit fuel : Nat)
    (args : List UInt64) (ar : Array ArenaView) (s : S) : Bool :=
  if hf : m.entryFunc.toNat < m.funcs.size then
    let fn := m.funcs[m.entryFunc.toNat]
    if hb : 0 < fn.blocks.size then
      let b := fn.blocks[0]
      match fn.getArgs b.paramsOff b.paramsCnt with
      | some fs =>
        if fs.length == args.length then
          memoryOK M s ar && check M g m limit fuel
            {funcId := m.entryFunc, blkId := 0, pc := b.startOp, frames := [], snaps := [],
             arenas := ar, regs := bindParams (Array.replicate fn.numRegs.toNat 0) fs args} s
        else false
      | none => false
    else false
  else false

variable {M : Machine S} {R : S → S → Prop}

/-- The same path proof works for deterministic ARM execution and for an
    x86 state paired with its stream index. -/
structure Steps (M : Machine S) (R : S → S → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {s t u}, R s t → R t u → R s u
  step : ∀ {s t}, M.step s = some t → R s t

theorem Steps.seek_sound (h : Steps M R) {s t : S} {pc : Addr} {n : Nat}
    (ok : seek M pc n s = some t) : R s t ∧ M.pc t = pc := by
  induction n generalizing s with
  | zero =>
    rw [seek] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨h.refl _,beq_iff_eq.mp (by assumption)⟩
  | succ n ih =>
    rw [seek] at ok
    split at ok
    · cases ok
      exact ⟨h.refl _,beq_iff_eq.mp (by assumption)⟩
    obtain ⟨u,hu,hop⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rt,eq⟩ := ih hop
    exact ⟨h.trans (h.step hu) rt,eq⟩

/-- One checked transfer exposes the live register relation and an isolation
    proof for every scalar spill, even for slots currently holding dead values.
    The remaining certificate starts at the callee or successor selected by SSA. -/
theorem Steps.next_site (h : Steps M R) {g : Graph I} {m : SinterModule}
    {limit k : Nat} {s : S} {st next : ExecState}
    (ok : check M g m limit (k+1) st s = true)
    (ev : stepState m st = some (.next next)) :
    ∃ site ∈ g.sites, site.func = st.funcId.toNat ∧ site.block = st.blkId.toNat ∧
      site.pc = st.pc.toNat ∧ ∃ t, R s t ∧ M.pc t = site.addr ∧
      (∀ r ∈ site.live, M.read t site.plan r = some (rdReg st.regs r)) ∧
      memoryOK M t st.arenas = true ∧
      (∀ v ∈ st.arenas.toList, ∀ n < site.plan.numSpills.toNat,
        Isolated (M.slot t n.toUInt16) v) ∧ check M g m limit k next t = true := by
  rw [check] at ok
  split at ok <;> try contradiction
  rename_i site locate
  split at ok <;> try contradiction
  rename_i t found
  have pos := List.find?_some locate
  simp only [Bool.and_eq_true,beq_iff_eq] at pos
  rw [ev] at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨live,mem⟩,frame⟩,tail⟩ := ok
  obtain ⟨reach,pc⟩ := h.seek_sound found
  refine ⟨site,List.mem_of_find?_eq_some locate,pos.1.1,pos.1.2,pos.2,t,reach,pc,?_,mem,?_,tail⟩
  · simpa only [List.all_eq_true,beq_iff_eq] using live
  · exact fun _ hv _ hn => frameOK_isolated mem frame hv hn

theorem Steps.check_sound (h : Steps M R) {g : Graph I} {m : SinterModule}
    {limit fuel : Nat} {s : S} {st : ExecState} {v : UInt64}
    {ar : Array ArenaView} {sn : List ObserveSnap}
    (ok : check M g m limit fuel st s = true)
    (ev : runSteps fuel m st = some (.returned v ar sn)) :
    ∃ u, R s u ∧ M.pc u = 0x100 ∧ M.endOK u v = true ∧ memoryOK M u ar = true := by
  induction fuel generalizing s st with
  | zero => contradiction
  | succ k ih =>
    rw [check] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i t found
    have path := (h.seek_sound found).1
    have tail := (Bool.and_eq_true_iff.mp ok).2
    rw [runSteps] at ev
    cases e : stepState m st with
    | none => rw [e] at ev; contradiction
    | some res =>
      rw [e] at tail ev
      cases res with
      | trapped => contradiction
      | next st' =>
        obtain ⟨u,ru,hu⟩ := ih tail ev
        exact ⟨u,h.trans path ru,hu⟩
      | returned =>
        cases ev
        simp only [Option.any_eq_true,Bool.and_eq_true] at tail
        obtain ⟨u,hu,done⟩ := tail
        obtain ⟨ru,pc⟩ := h.seek_sound hu
        exact ⟨u,h.trans path ru,pc,done⟩

theorem Steps.entry_sound (h : Steps M R) {g : Graph I} {m : SinterModule}
    {limit fuel : Nat} {s : S} {args : List UInt64} {v : UInt64}
    {initial ar : Array ArenaView} {sn : List ObserveSnap}
    (ok : checkEntry M g m limit fuel args initial s = true)
    (ev : evalModule fuel m args initial = some (.returned v ar sn)) :
    ∃ u, R s u ∧ M.pc u = 0x100 ∧ M.endOK u v = true ∧ memoryOK M u ar = true := by
  unfold checkEntry at ok
  unfold evalModule at ev
  split at ok <;> try contradiction
  rename_i hf
  rw [dite_eq_left hf] at ev
  dsimp only at ok ev
  split at ok <;> try contradiction
  rename_i hb
  rw [dite_eq_left hb] at ev
  split at ok <;> try contradiction
  rename_i fs argsEq
  rw [argsEq] at ev
  split at ok <;> try contradiction
  rename_i len
  simp only [len,↓reduceIte] at ev
  exact h.check_sound (Bool.and_eq_true_iff.mp ok).2 ev

end Path
end Sinter.Cert.Cfg
