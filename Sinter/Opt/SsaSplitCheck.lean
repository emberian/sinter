/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.SsaDce
import Sinter.Backend.SsaFlow

/-! Translation validation for SSA splits. Replay the expanded stream on
the left. Both PCs and both halves of every live value are tracked.
A suspended frame retains its own copy facts. A jump discards local facts.
The source register file includes unused names available for splitting.
At interior observations we pin every register. A literal may still be
rematerialized in the instruction itself, without changing a PC or a word
of any snapshot. -/

set_option autoImplicit false
namespace Sinter.Opt
namespace Split
open Sinter.Ir AeGraph AeGraph.Strict Backend
open Dce (Live Same Upper inputs special size_wr size_bind size_bindHi atPC)

structure Facts where
  copies : List (VReg × VReg) := []
  lits : List (UInt64 × VReg) := []

def Facts.reg (t : Facts) (x : VReg) := (t.copies.lookup x).getD x

def extend (k : UInt32) := UInt64.ofBitVec ((Int32.ofBitVec k.toBitVec).toBitVec.signExtend 64)

/-- A proposed immediate is accepted only with an exact signed-width
    literal fact established by the preceding instructions or incoming edges. -/
def remat (t : Facts) (candidate : SinterSlot) (y : VReg) : Option UInt32 :=
  match candidate with
  | .aluImm _ _ _ k => if (extend k,y) ∈ t.lits then some k else none
  | _ => none

def rename (a : VReg → VReg) (imm : VReg → Option UInt32) : SinterSlot → SinterSlot
  | .mov ty d x => .mov ty d (a x)
  | .alu op d x y =>
    match imm y with
    | some k => .aluImm op d (a x) k
    | none => .alu op d (a x) (a y)
  | .aluImm op d x i => .aluImm op d (a x) i
  | .cmp op w d x y => .cmp op w d (a x) (a y)
  | .select ty d x y z => .select ty d (a x) (a y) (a z)
  | .sliceLoad w z d vid x tok off => .sliceLoad w z d vid (a x) tok off
  | .sliceStore w t vid x y tok off => .sliceStore w t vid (a x) (a y) tok off
  | .atomicLoad64 d t o v i k b => .atomicLoad64 d t o v (a i) k b
  | .atomicStore64 t o v i x k b => .atomicStore64 t o v (a i) (a x) k b
  | .atomicCas64 d t o v i x y k b => .atomicCas64 d t o v (a i) (a x) (a y) k b
  | .atomicRmw64 op d t o v i x k b => .atomicRmw64 op d t o v (a i) (a x) k b
  | .atomicOr64 t vid x tok => .atomicOr64 t vid (a x) tok
  | .brTable r o n d tok => .brTable (a r) o n d tok
  | .brCond x b o c f p k tok => .brCond (a x) b o c f p k tok
  | .ret ty x t => .ret ty (a x) t
  | s => s

def Facts.safe (t : Facts) (d : VReg) : Bool :=
  t.copies.all (fun (x,y) => d != x && d != y) && t.lits.all (fun (_,x) => d != x)

def Facts.record (t : Facts) : SinterSlot → Facts
  | .const64 _ d w => { t with lits := (w,d) :: t.lits }
  | _ => t

def Facts.add (t : Facts) (x d : VReg) : Facts := { t with copies := (x,d) :: t.copies }

def Facts.origin (t : Facts) (x : VReg) :=
  ((t.copies.find? (fun p => p.2 == x)).map Prod.fst).getD x

def observed (fn : SinterFunc) (ss : List SinterSlot) : Bool :=
  ss.tail.any (fun s => match s with | .observePt .. => true | _ => false) ||
  ss.any (fun s => match s with
    | .brTable _ o n d _ => (fn.tableEdges o n d).contains 0
    | .br b .. => b == 0
    | .brCond _ t _ _ f .. => t == 0 || f == 0
    | _ => false)

/-- Compute once for a whole procedure. Decoding the complete slab on
    every block and every outgoing edge made replay quadratic.
    Non-entry blocks may assume entry literals only when all incoming
    edges prove the same values, including the backedges. Entry itself
    always starts with no assumptions. -/
private def entryFacts (f g : SinterFunc) : Facts :=
  if Dce.exactFuncEq f g || !observed g (g.decodeAllSlots.getD []) then {}
  else
    let body := ((g.blockSlices.getD #[])[0]?).getD []
    { lits := body.filterMap fun
        | .const64 .i64 x w => some (w,x)
        | _ => none }

private def atBlock (common : Facts) (j : Nat) : Facts :=
  if j == 0 then {} else common

def incoming (f g : SinterFunc) := atBlock (entryFacts f g)

private def edgeWith (f : SinterFunc) (common t : Facts) (b : UInt16) : Bool :=
  (atBlock common b.toNat).lits.all fun (w,x) =>
    decide ((w,x) ∈ t.lits) &&
      ((f.blocks[b.toNat]?.bind fun z => f.getArgs z.paramsOff z.paramsCnt).getD []).all
        fun d => d != x && d.toNat < f.numRegs.toNat

def edgeOK (f g : SinterFunc) := edgeWith f (entryFacts f g)

private def transfersWith (f : SinterFunc) (common t : Facts) : SinterSlot → Bool
  | .brTable _ o n d _ => (d :: (f.getTable o n).getD []).all (edgeWith f common t)
  | .br b .. => edgeWith f common t b
  | .brCond _ a _ _ b .. => edgeWith f common t a && edgeWith f common t b
  | _ => true

def transfers (f g : SinterFunc) := transfersWith f (entryFacts f g)

def base (f g : SinterFunc) : Live :=
  if Dce.exactFuncEq f g || Dce.identityCode f g then ⟨true,#[]⟩ else
  let slots := g.decodeAllSlots.getD []
  if observed g slots then ⟨true,#[]⟩ else
  let initial := Dce.emptyBits g.numRegs.toNat
  let bits := slots.foldl (init := initial) fun a s =>
    (inputs g s ++ slotDefs s).foldl Dce.mark a
  ⟨false,bits⟩

def permitted (n : Nat) (t : Facts) (s : SinterSlot) :=
  (slotDefs s).all fun d => d.toNat < n && t.safe d

private def checkWith (f g : SinterFunc) (l : Live) (common : Facts) : Nat → Bool → UInt32 → UInt32 → Facts → Bool
  | 0, _, _, _, _ => false
  | k+1, fresh, p,q,t =>
    match f.slotReader p.toNat with
    | none => false
    | some sl =>
      permitted f.numRegs.toNat t sl &&
      if Dce.dropSlot l sl then
        match sl with
        | .mov _ d y =>
          let x := t.origin y
          l.has x && t.reg x == y && checkWith f g l common k false (p+1) q (t.add x d)
        | .const64 _ d w =>
          match t.lits.lookup w with
          | none => false
          | some x => checkWith f g l common k false (p+1) q (t.add x d)
        | _ => false
      else
        match g.slotReader q.toNat with
        | none => false
        | some s =>
          slotEq sl (rename t.reg (remat t sl) s) && (inputs f s).all l.has && special f l fresh p q s && transfersWith f common t s &&
          (s.isTerminator || checkWith f g l common k false (p+1) (q+1) (t.record s))

def check (f g : SinterFunc) (l : Live) := checkWith f g l (entryFacts f g)

def cursor (f g : SinterFunc) (l : Live) (k : Nat) (fresh : Bool) (p q : UInt32) (t : Facts) : Bool :=
  (Dce.exactFuncEq f g && l.pin && t.copies.isEmpty && t.lits.isEmpty && k != 0 && p == q) ||
  check f g l k fresh p q t

@[simp] private theorem cursor_zero (f g : SinterFunc) (l : Live) (fresh : Bool) (p q : UInt32) (t : Facts) :
    cursor f g l 0 fresh p q t = false := by simp [cursor, check, checkWith]

private theorem fromCheck {f g : SinterFunc} {l : Live} {k : Nat} {fresh : Bool} {p q : UInt32} {t : Facts}
    (h : check f g l k fresh p q t = true) : cursor f g l k fresh p q t = true :=
  Bool.or_eq_true_iff.mpr (.inr h)

def checkFnSlow (f g : SinterFunc) : Bool :=
  (Dce.layoutOk f g && f.numRegs == g.numRegs) && Dce.byteArrayEq f.argsSlab g.argsSlab &&
  f.blocks.size == g.blocks.size &&
  let l := base f g
  let common := entryFacts f g
  (List.range f.blocks.size).all fun b =>
    if hf : b < f.blocks.size then
      if hg : b < g.blocks.size then
        let x := f.blocks[b]
        let y := g.blocks[b]
        x.paramsOff == y.paramsOff && x.paramsCnt == y.paramsCnt &&
          checkWith f g l common (x.endOp.toNat - x.startOp.toNat) (b == 0) x.startOp y.startOp (atBlock common b)
      else false
    else false

/-- O(1) unchanged-function fast skip via `exactFuncEq`; full slot replay only when modified. -/
def checkFn (f g : SinterFunc) : Bool :=
  Dce.exactFuncEq f g || checkFnSlow f g

def valid (m n : SinterModule) : Bool :=
  Dce.byteArrayEq m.rodata n.rodata && m.entryFunc == n.entryFunc &&
  m.funcs.size == n.funcs.size &&
  (List.range m.funcs.size).all fun i =>
    if hm : i < m.funcs.size then
      if hn : i < n.funcs.size then
        let f := m.funcs[i]
        let g := n.funcs[i]
        Dce.exactFuncEq f g ||
          (checkFuncWf m.funcs f && checkFuncWf n.funcs g && checkFnSlow f g)
      else false
    else false

structure Holds (t : Facts) (r u s v : Words) : Prop where
  copies : ∀ x y, (x,y) ∈ t.copies → rdReg r y = rdReg s x ∧ rdReg u y = rdReg v x
  lits : ∀ w x, (w,x) ∈ t.lits → rdReg s x = w ∧ rdReg v x = 0

variable {r u s v : Words} {t : Facts} {l : Live} {d : VReg}

theorem empty : Holds {} r u s v := ⟨by simp,by simp⟩

private theorem lookup_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List (α × VReg)}
    {a : α} {x : VReg} (h : xs.lookup a = some x) : (a,x) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    rcases p with ⟨b,y⟩
    simp only [List.lookup] at h
    split at h
    · simp_all
    · exact .tail _ (ih h)

theorem Holds.remat_eq (h : Holds t r u s v) {sl : SinterSlot} {y : VReg} {k : UInt32}
    (ok : remat t sl y = some k) : rdReg s y = extend k := by
  unfold remat at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact (h.lits _ _ (by assumption)).1

theorem Holds.read (h : Holds t r u s v) (lo : Same l r s) (hi : Upper l r.size u v)
    (x : VReg) (hx : l.has x = true) :
    rdReg r (t.reg x) = rdReg s x ∧ rdReg u (t.reg x) = rdReg v x := by
  unfold Facts.reg
  cases e : t.copies.lookup x with
  | none => exact ⟨lo.read x hx,hi.read x hx⟩
  | some y => exact h.copies x y (lookup_mem e)

private theorem low (a : Words) (d i : VReg) (x : UInt64) (hd : d.toNat < a.size) :
    rdReg (wrReg a d x) i = if d = i then x else rdReg a i := rd_wr a d i x hd

private theorem high (n : Nat) (a : Words) (d i : VReg) (x : UInt64) (hd : d.toNat < n) :
    rdReg (wrRegHi n a d x) i = if d = i then x else rdReg a i := rd_high n a d i x hd

theorem Holds.write (h : Holds t r u s v) (eq : r.size = s.size)
    (ok : d.toNat < r.size ∧ t.safe d = true) (x : UInt64) :
    Holds t (wrReg r d x) u (wrReg s d x) v := by
  simp only [Facts.safe,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at ok
  constructor
  · intro a b ab
    obtain ⟨ha,hb⟩ := ok.2.1 _ ab
    rw [low _ _ _ _ ok.1,low _ _ _ _ (eq ▸ ok.1),ite_eq_right ha,ite_eq_right hb]
    exact h.copies a b ab
  · intro w a wa
    rw [low _ _ _ _ (eq ▸ ok.1),ite_eq_right (ok.2.2 _ wa)]
    exact h.lits w a wa

theorem Holds.both (h : Holds t r u s v) (eq : r.size = s.size)
    (ok : d.toNat < r.size ∧ t.safe d = true) (x y : UInt64) :
    Holds t (wrReg r d x) (wrRegHi r.size u d y) (wrReg s d x) (wrRegHi r.size v d y) := by
  have hl := h.write eq ok x
  simp only [Facts.safe,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at ok
  constructor
  · intro a b ab
    obtain ⟨ha,hb⟩ := ok.2.1 _ ab
    rw [high _ _ _ _ _ ok.1,high _ _ _ _ _ ok.1,ite_eq_right ha,ite_eq_right hb]
    exact hl.copies a b ab
  · intro w a wa
    rw [high _ _ _ _ _ ok.1,ite_eq_right (ok.2.2 _ wa)]
    exact hl.lits w a wa

theorem Holds.literal (h : Holds t r u s v) (eq : r.size = s.size)
    (ok : d.toNat < r.size ∧ t.safe d = true) (ty : ValTy) (w : UInt64) :
    Holds (t.record (.const64 ty d w)) (wrReg r d w) (wrRegHi r.size u d 0)
      (wrReg s d w) (wrRegHi r.size v d 0) := by
  have hb := h.both eq ok w 0
  refine ⟨hb.copies,?_⟩
  intro y a ha
  rcases List.mem_cons.mp ha with e|tail
  · cases e
    simp [low _ _ _ _ (show d.toNat < s.size from eq ▸ ok.1), high _ _ _ _ _ ok.1]
  · exact hb.lits y a tail

theorem Holds.add (h : Holds t r u s v) (ok : d.toNat < r.size ∧ t.safe d = true)
    {x : VReg} {a b : UInt64} (same : a = rdReg s x ∧ b = rdReg v x) :
    Holds (t.add x d) (wrReg r d a) (wrRegHi r.size u d b) s v := by
  refine ⟨?_,h.lits⟩
  intro y z hz
  simp only [Facts.safe,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at ok
  rw [low _ _ _ _ ok.1,high _ _ _ _ _ ok.1]
  rcases List.mem_cons.mp hz with e|tail
  · cases e
    simpa using same
  · have ne := (ok.2.1 _ tail).2
    simpa [ne] using h.copies y z tail

def SafeRet (t : Facts) (n : Nat) (d : VReg) : Prop :=
  (t.copies = [] ∧ t.lits = []) ∨ (d.toNat < n ∧ t.safe d = true)

theorem Holds.both_ret (h : Holds t r u s v) (eq : r.size = s.size)
    (ok : SafeRet t r.size d) (x y : UInt64) :
    Holds t (wrReg r d x) (wrRegHi r.size u d y) (wrReg s d x) (wrRegHi r.size v d y) := by
  rcases ok with ⟨hc, hl⟩ | hs
  · exact ⟨by simp [hc], by simp [hl]⟩
  · exact h.both eq hs x y

structure Pair (m n : SinterModule) (i : UInt16) (f g : SinterFunc) : Prop where
  hm : i.toNat < m.funcs.size
  hn : i.toNat < n.funcs.size
  src : m.funcs[i.toNat] = f
  dst : n.funcs[i.toNat] = g
  ok : checkFn f g = true

theorem lookup {m n : SinterModule} (h : ModulePairs checkFn m n) (i : UInt16) :
    (i.toNat ≥ m.funcs.size ∧ i.toNat ≥ n.funcs.size) ∨ ∃ f g, Pair m n i f g := by
  by_cases hm : i.toNat < m.funcs.size
  · have hn := h.size ▸ hm
    exact .inr ⟨_,_,hm,hn,rfl,rfl,h.atIdx _ hm hn⟩
  · exact .inl ⟨by omega, by rw [← h.size]; omega⟩

variable {m n : SinterModule} {i b : UInt16} {f g : SinterFunc}

theorem Pair.info (h : Pair m n i f g) :
    f.numRegs = g.numRegs ∧ f.blocks.size = g.blocks.size ∧ f.getArgs = g.getArgs := by
  have a := h.ok
  unfold checkFn at a
  rcases Bool.or_eq_true_iff.mp a with heq | a
  · cases Dce.exactFuncEq_eq heq
    exact ⟨rfl,rfl,rfl⟩
  · simp only [checkFnSlow,Bool.and_eq_true,beq_iff_eq] at a
    refine ⟨a.1.1.1.2,a.1.2,?_⟩
    have e : f.argsSlab = g.argsSlab := Dce.byteArrayEq_eq a.1.1.2
    funext x y
    simp only [SinterFunc.getArgs, SinterFunc.getArgs_eq_window,SinterFunc.getArgsWindow,e]

theorem Pair.table (h : Pair m n i f g) : f.getTable = g.getTable := by
  have a := h.ok
  unfold checkFn at a
  rcases Bool.or_eq_true_iff.mp a with heq | a
  · cases Dce.exactFuncEq_eq heq
    rfl
  · simp only [checkFnSlow,Bool.and_eq_true, beq_iff_eq] at a
    have e : f.argsSlab = g.argsSlab := Dce.byteArrayEq_eq a.1.1.2
    funext x y
    simp only [SinterFunc.getTable, e]

theorem Pair.block (h : Pair m n i f g) {j : Nat}
    (hf : j < f.blocks.size) (hg : j < g.blocks.size) :
    f.blocks[j].paramsOff = g.blocks[j].paramsOff ∧
    f.blocks[j].paramsCnt = g.blocks[j].paramsCnt ∧
    ∃ k, cursor f g (base f g) k (j == 0) f.blocks[j].startOp g.blocks[j].startOp (incoming f g j) = true := by
  have a := h.ok
  unfold checkFn at a
  rcases Bool.or_eq_true_iff.mp a with heq | a
  · have hfg := Dce.exactFuncEq_eq heq
    subst hfg
    refine ⟨rfl,rfl,1,?_⟩
    simp [cursor,base,heq,incoming,atBlock,entryFacts]
  · simp only [checkFnSlow,Bool.and_eq_true,List.all_eq_true] at a
    have hb := a.2 j (List.mem_range.mpr hf)
    simp only [hf,hg,↓reduceDIte,Bool.and_eq_true,beq_iff_eq] at hb
    exact ⟨hb.1.1,hb.1.2,_,fromCheck hb.2⟩

inductive Stack (m n : SinterModule) : List CallFrame → List CallFrame → Prop
  | nil : Stack m n [] []
  | push {i b : UInt16} {f g : SinterFunc} {k : Nat} {p q : UInt32} {r s u v : Words}
      {d : VReg} {xs ys : List CallFrame}
      (pair : Pair m n i f g) (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      {t : Facts} (valid : cursor f g (base f g) k false p q t = true)
      (sz : r.size = f.numRegs.toNat) (facts : Holds t r u s v)
      (safe : SafeRet t r.size d)
      (lo : Same (base f g) r s) (hi : Upper (base f g) r.size u v)
      (tail : Stack m n xs ys) :
      Stack m n (⟨i,b,p,d,r,u⟩ :: xs) (⟨i,b,q,d,s,v⟩ :: ys)

inductive Related (m n : SinterModule) : Nat → ExecState → ExecState → Prop
  | mk {i b : UInt16} {f g : SinterFunc} {k : Nat} {fresh : Bool}
      {p q : UInt32} {r s u v : Words} {xs ys : List CallFrame}
      {a : Strict.Memory} {sn : List ObserveSnap}
      (pair : Pair m n i f g) (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      {t : Facts} (valid : cursor f g (base f g) k fresh p q t = true)
      (sz : r.size = f.numRegs.toNat) (facts : Holds t r u s v)
      (lo : Same (base f g) r s) (hi : Upper (base f g) r.size u v)
      (eq : fresh = true → r = s) (stk : Stack m n xs ys) :
      Related m n k (atPC i b p r u xs a sn) (atPC i b q s v ys a sn)

inductive Move (m n : SinterModule) (k : Nat) (t : ExecState) :
    Option StepOutcome → Option StepOutcome → Prop
  | stuck : Move m n k t none none
  | ret (z a sn) : Move m n k t (some (.returned z a sn)) (some (.returned z a sn))
  | trap (z a sn) : Move m n k t (some (.trapped z a sn)) (some (.trapped z a sn))
  | next {j x y} : Related m n j x y → Move m n k t (some (.next x)) (some (.next y))
  | skip {x y} : Related m n k x t → Move m n k t (some (.next x)) y

theorem start (pair : Pair m n i f g)
    (hf : 0 < f.blocks.size) (hg : 0 < g.blocks.size)
    (r u : Words) (sz : r.size = f.numRegs.toNat) (hu : u.size ≤ r.size) {xs ys : List CallFrame} (stk : Stack m n xs ys)
    (a : Strict.Memory) (sn : List ObserveSnap) :
    ∃ j, Related m n j (atPC i 0 f.blocks[0].startOp r u xs a sn)
      (atPC i 0 g.blocks[0].startOp r u ys a sn) := by
  obtain ⟨k,hk⟩ := (pair.block hf hg).2.2
  simp only [show incoming f g 0 = {} by simp [incoming,atBlock]] at hk
  exact ⟨k,.mk pair hf hg hk sz empty ⟨rfl,fun _ _ => rfl,fun _ => rfl⟩
    ⟨hu,hu,fun _ _ => rfl⟩ (fun _ => rfl) stk⟩

variable {xs ys : List CallFrame}

private theorem bind_other (x : VReg) (ds : List VReg) (vs : List UInt64)
    (ok : ∀ d ∈ ds, d ≠ x ∧ d.toNat < s.size) :
    rdReg (bindParams s ds vs) x = rdReg s x := by
  induction ds generalizing s vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons a vs =>
      have hd := ok d (by simp)
      exact (ih (s := wrReg s d a) vs (by
        rw [size_wr]; exact fun e he => ok e (.tail _ he))).trans
          ((low s d x a hd.2).trans (ite_eq_right hd.1))

private theorem bindHi_other (x : VReg) (n : Nat) (ds : List VReg) (ws : List UInt64)
    (ok : ∀ d ∈ ds, d ≠ x ∧ d.toNat < n) :
    rdReg (bindParamsHi n v ds ws) x = rdReg v x := by
  induction ds generalizing v ws with
  | nil => rfl
  | cons d ds ih =>
    cases ws with
    | nil => rfl
    | cons a ws =>
      have hd := ok d (by simp)
      exact (ih (v := wrRegHi n v d a) ws (fun e he => ok e (.tail _ he))).trans
        ((high n v d x a hd.2).trans (ite_eq_right hd.1))

theorem branch (pair : Pair m n i f g) (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
    (sz : r.size = f.numRegs.toNat) (lo : Same (base f g) r s) (hi : Upper (base f g) r.size u v)
    (stk : Stack m n xs ys) (ok : ((base f g).pin || b.toNat != 0) = true)
    (facts : Holds t r u s v) (edge : edgeOK f g t b = true)
    (ds : List VReg) (hd : ds = [] ∨ f.getArgs f.blocks[b.toNat].paramsOff f.blocks[b.toNat].paramsCnt = some ds)
    (vs ws : List UInt64) (a : Strict.Memory) (sn : List ObserveSnap) :
    ∃ j, Related m n j
      (atPC i b f.blocks[b.toNat].startOp (bindParams r ds vs) (bindParamsHi r.size u ds ws) xs a sn)
      (atPC i b g.blocks[b.toNat].startOp (bindParams s ds vs) (bindParamsHi r.size v ds ws) ys a sn) := by
  obtain ⟨k,hk⟩ := (pair.block hf hg).2.2
  refine ⟨k,.mk pair hf hg hk (by rw [size_bind,sz]) ?_ (lo.bind ..) ?_ ?_ stk⟩
  · constructor
    · unfold incoming atBlock
      split
      · simp
      · unfold entryFacts
        split <;> simp
    · intro w x mem
      simp only [edgeOK,edgeWith,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Array.getElem?_eq_getElem hf,Option.bind_some,bne_iff_ne] at edge
      obtain ⟨hx,params⟩ := edge (w,x) mem
      have dis : ∀ d ∈ ds, d ≠ x ∧ d.toNat < f.numRegs.toNat := by
        rcases hd with rfl | hd
        · simp
        · simpa only [hd,Option.getD_some] using params
      rw [bind_other x ds vs (by rw [← lo.size,sz]; exact dis),
        bindHi_other x r.size ds ws (by rw [sz]; exact dis)]
      exact facts.lits w x hx
  · rw [size_bind]; exact hi.bind ds ws
  · intro hz
    rw [lo.pin (by simpa [beq_iff_eq.mp hz] using ok)]

theorem jumpMove {facts : Facts} (pair : Pair m n i f g)
    (sz : r.size = f.numRegs.toNat) (lo : Same (base f g) r s) (hi : Upper (base f g) r.size u v) (stk : Stack m n xs ys)
    (k : Nat) (t : ExecState) (a : Strict.Memory) (sn : List ObserveSnap)
    (b o : UInt16) (c : UInt8) (ok : ((base f g).pin || b.toNat != 0) = true)
    (known : Holds facts r u s v) (edge : edgeOK f g facts b = true)
    (reads : ∀ x ∈ (f.getArgs o c).getD [], (base f g).has x = true) :
    Move m n k t
      (if h : b.toNat < f.blocks.size then
        let z := f.blocks[b.toNat]
        match f.getArgs o c, f.getArgs z.paramsOff z.paramsCnt with
        | some as, some ds => some (.next (atPC i b z.startOp
            (bindParams r ds (as.map (rdReg r))) (bindParamsHi r.size u ds (as.map (rdReg u))) xs a sn))
        | _, _ => none
       else none)
      (if h : b.toNat < g.blocks.size then
        let z := g.blocks[b.toNat]
        match g.getArgs o c, g.getArgs z.paramsOff z.paramsCnt with
        | some as, some ds => some (.next (atPC i b z.startOp
            (bindParams s ds (as.map (rdReg s))) (bindParamsHi s.size v ds (as.map (rdReg v))) ys a sn))
        | _, _ => none
       else none) := by
  by_cases hf : b.toNat < f.blocks.size
  · have hg := pair.info.2.1 ▸ hf
    obtain ⟨off,cnt,_⟩ := pair.block hf hg
    simp only [hf,hg,↓reduceDIte,← pair.info.2.2,← off,← cnt,← lo.size]
    cases he : f.getArgs o c with
    | none => exact .stuck
    | some as =>
      rw [he] at reads
      obtain ⟨e,e'⟩ := Dce.map_eq lo hi (ds := as) reads
      cases hd : f.getArgs f.blocks[b.toNat].paramsOff f.blocks[b.toNat].paramsCnt with
      | none => exact .stuck
      | some ds =>
        simp only [e,e']
        obtain ⟨_,h⟩ := branch pair hf hg sz lo hi stk ok known edge ds (.inr hd) (as.map (rdReg s)) (as.map (rdReg v)) a sn
        exact .next h
  · have hg := pair.info.2.1 ▸ hf
    simp only [hf,hg,↓reduceDIte]
    exact .stuck

set_option maxHeartbeats 8000000 in
theorem step (h : ModulePairs checkFn m n) {k : Nat} {x y : ExecState}
    (rel : Related m n (k+1) x y) :
    Move m n k y (stepState m x) (stepState n y) := by
  cases rel with
  | @mk i b f g _ fresh p q r s u v xs ys a sn pair hf hg t replay sz facts lo hi eq stk =>
    rcases Bool.or_eq_true_iff.mp replay with fast | replay
    · simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at fast
      obtain ⟨⟨⟨⟨⟨heq, hpin⟩, hcopy⟩, hlit⟩, _⟩, rfl⟩ := fast
      have hfg := Dce.exactFuncEq_eq heq
      have hrs : r = s := lo.pin hpin
      subst hfg hrs
      have hhi : ∀ z, rdReg u z = rdReg v z := fun z => hi.read z (by simp [Live.has, hpin])
      have hnext : cursor f f (base f f) 1 false (p+1) (p+1) t = true := by
        simp [cursor, heq, hpin, hcopy, hlit]
      have hfacts : ∀ {r' u' s' v'}, Holds t r' u' s' v' :=
        fun {_ _ _ _} => ⟨by simp [hcopy], by simp [hlit]⟩
      unfold atPC
      simp only [stepState, stepWith, pair.hm, pair.hn, ↓reduceDIte, pair.src, pair.dst, hf, hg]
      cases hs : f.getSlot? p.toNat with
      | none => exact .stuck
      | some op =>
        have advance {r' s' u' v' : Words} {a' : Strict.Memory} {sn' : List ObserveSnap}
            (size : r'.size = r.size) (hl : Same (base f f) r' s') (hh : Upper (base f f) r'.size u' v') :
            Move m n k (atPC i b p r v ys a sn)
              (some (.next (atPC i b (p+1) r' u' xs a' sn')))
              (some (.next (atPC i b (p+1) s' v' ys a' sn'))) :=
          .next (.mk pair hf hg hnext (size.trans sz) hfacts hl hh (by simp) stk)
        have write {a' : Strict.Memory} (d : VReg) (z : UInt64) {u' v' : Words} (hh : Upper (base f f) r.size u' v') :
            Move m n k (atPC i b p r v ys a sn)
              (some (.next (atPC i b (p+1) (wrReg r d z) u' xs a' sn)))
              (some (.next (atPC i b (p+1) (wrReg r d z) v' ys a' sn))) :=
          advance (size_wr ..) (lo.write d z) (by rw [size_wr]; exact hh)
        cases op <;> dsimp only
        case const64 => exact write _ _ (hi.update ..)
        case mov => rw [hhi _]; exact write _ _ (hi.update ..)
        case cmp => exact write _ _ hi
        case alu | aluImm =>
          split
          · exact write _ _ hi
          · exact .trap ..
        case select =>
          simp only [hhi _]
          exact write _ _ (hi.update ..)
        case wide =>
          exact advance (by simp) ((lo.write ..).write ..) (by simp only [size_wr]; exact hi)
        case fpSimd =>
          simp only [hhi _]
          split
          · exact write _ _ (hi.update ..)
          · exact .trap ..
        case viewLen _ id _ =>
          by_cases hv : id.toNat < a.size <;> simp only [hv, ↓reduceDIte]
          · exact write _ _ hi
          · exact .trap ..
        case sliceLoad _ _ _ id _ _ _ =>
          by_cases hv : id.toNat < a.size <;> simp only [hv, ↓reduceDIte]
          · split <;> exact write _ _ (hi.update ..)
          · exact .trap ..
        case sliceStore _ _ id _ _ _ _ =>
          rw [hhi _]
          by_cases hv : id.toNat < a.size <;> simp only [hv, ↓reduceDIte]
          · exact advance rfl lo hi
          · exact .trap ..
        case atomicLoad64 _ _ _ id _ _ _ =>
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact write _ _ hi
          · exact .trap ..
        case atomicStore64 _ _ id _ _ _ _ =>
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact advance rfl lo hi
          · exact .trap ..
        case atomicCas64 _ _ _ id _ _ _ _ _ =>
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact write _ _ hi
          · exact .trap ..
        case atomicRmw64 _ _ _ _ id _ _ _ _ =>
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact write _ _ hi
          · exact .trap ..
        case atomicFence =>
          exact advance rfl lo hi
        case atomicOr64 _ id _ _ =>
          by_cases hv : id.toNat < a.size <;> simp only [hv, ↓reduceDIte]
          · exact advance rfl lo hi
          · exact .trap ..
        case observePt =>
          exact advance rfl lo hi
        case br =>
          exact jumpMove pair sz lo hi stk _ _ _ _ _ _ _
            (by simp [hpin]) facts (by simp [edgeOK,edgeWith,atBlock,entryFacts,heq]) (fun _ _ => by simp [Live.has, hpin])
        case brTable idx off count d _ =>
          cases ht : f.getTable off count with
          | none => exact .stuck
          | some ts =>
            let tgt := tableTarget ts d (rdReg r idx)
            have ok : ((base f f).pin || tgt.toNat != 0) = true := by simp [hpin]
            dsimp only
            by_cases ht : tgt.toNat < f.blocks.size
            · have hu := ht
              simp only [show tableTarget ts d (rdReg r idx) = tgt from rfl, ht, ↓reduceDIte]
              split
              · obtain ⟨_,rel⟩ := branch pair ht hu sz lo hi stk ok facts (by simp [edgeOK,edgeWith,atBlock,entryFacts,heq]) [] (.inl rfl) [] [] a sn
                exact .next rel
              · exact .stuck
            · simp only [show tableTarget ts d (rdReg r idx) = tgt from rfl, ht, ↓reduceDIte]
              exact .stuck
        case brCond =>
          split
          · exact jumpMove pair sz lo hi stk _ _ _ _ _ _ _
              (by simp [hpin]) facts (by simp [edgeOK,edgeWith,atBlock,entryFacts,heq]) (fun _ _ => by simp [Live.has, hpin])
          · exact jumpMove pair sz lo hi stk _ _ _ _ _ _ _
              (by simp [hpin]) facts (by simp [edgeOK,edgeWith,atBlock,entryFacts,heq]) (fun _ _ => by simp [Live.has, hpin])
        case trap => exact .trap ..
        case shapeGuard | shapeLoad | shapeStore => exact .stuck
        case ret =>
          rw [hhi _]
          cases stk with
          | nil => exact .ret ..
          | push pp h1 h2 ok size prev okd low high tail =>
            dsimp only
            simp only [wrReg_size, ← low.size]
            exact .next (.mk pp h1 h2 ok (by rw [size_wr, size]) (prev.both_ret low.size okd ..)
              (low.write ..) (by rw [size_wr]; exact high.update ..) (by simp) tail)
        case call ty d tok c o cnt tin | tailCall c o cnt tin =>
          rcases lookup h c with ⟨bad, bad'⟩ | ⟨f', g', callee⟩
          · simp only [Nat.not_lt.mpr bad, Nat.not_lt.mpr bad', ↓reduceDIte]
            exact .stuck
          simp only [callee.hm, callee.hn, ↓reduceDIte, callee.src, callee.dst, gt_iff_lt]
          by_cases h1 : 0 < f'.blocks.size
          · have h2 := callee.info.2.1 ▸ h1
            obtain ⟨off, len, _⟩ := callee.block h1 h2
            simp only [h1, h2, ↓reduceDIte, ↓reduceIte, getElem!_pos f'.blocks 0 h1, getElem!_pos g'.blocks 0 h2,
              ← callee.info.2.2, ← off, ← len, ← callee.info.1]
            cases he : f.getArgs o cnt with
            | none => exact .stuck
            | some as =>
              have e' : as.map (rdReg u) = as.map (rdReg v) := List.map_congr_left fun z _ => hhi z
              cases f'.getArgs f'.blocks[0].paramsOff f'.blocks[0].paramsCnt with
              | none => exact .stuck
              | some ds =>
                simp only [e']
                let z := Array.replicate f'.numRegs.toNat (0 : UInt64)
                have st {x y} (hs : Stack m n x y) := start callee h1 h2 (bindParams z ds (as.map (rdReg r)))
                  (bindParamsHi f'.numRegs.toNat z ds (as.map (rdReg v)))
                  (by simp [size_bind, z])
                  (by rw [size_bind]; simp only [z, Array.size_replicate]; apply size_bindHi; simp)
                  hs a sn
                first
                | obtain ⟨_, hh⟩ := st stk; exact Move.next hh
                | obtain ⟨_, hh⟩ := st (.push (d := d) pair hf hg hnext sz hfacts (.inl ⟨hcopy, hlit⟩) lo hi stk)
                  exact Move.next hh
          · have h2 := callee.info.2.1 ▸ h1
            simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            exact .stuck
    · rw [check, checkWith, SinterFunc.slotReader_eq] at replay
      cases hs : f.getSlot? p.toNat with
      | none => simp [hs] at replay
      | some sl =>
      simp only [hs] at replay
      obtain ⟨safe,replay⟩ := Bool.and_eq_true_iff.mp replay
      rw [← sz] at safe
      unfold atPC
      simp only [stepState, stepWith,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,hs]
      split at replay
      · rename_i dead
        cases sl <;> simp only at replay <;> try contradiction
        case mov ty d y =>
          simp only [Dce.dropSlot,Dce.removable,Option.any,Bool.not_eq_true'] at dead
          simp only [permitted,slotDefs,List.all_cons,List.all_nil,Bool.and_true,
            Bool.and_eq_true,decide_eq_true_eq] at safe
          simp only [Bool.and_eq_true,beq_iff_eq] at replay
          obtain ⟨⟨read,reg⟩,more⟩ := replay
          have e := facts.read lo hi _ read
          rw [reg] at e
          exact .skip (.mk pair hf hg (fromCheck more) (by rw [size_wr,sz]) (facts.add safe e)
            (lo.skip dead _) (by rw [size_wr]; exact hi.skip dead _) (by simp) stk)
        case const64 ty d w =>
          simp only [Dce.dropSlot,Dce.removable,Option.any,Bool.not_eq_true'] at dead
          simp only [permitted,slotDefs,List.all_cons,List.all_nil,Bool.and_true,
            Bool.and_eq_true,decide_eq_true_eq] at safe
          split at replay <;> try contradiction
          rename_i z hz
          have e := facts.lits _ _ (lookup_mem hz)
          exact .skip (.mk pair hf hg (fromCheck replay) (by rw [size_wr,sz])
            (facts.add safe ⟨e.1.symm,e.2.symm⟩)
            (lo.skip dead _) (by rw [size_wr]; exact hi.skip dead _) (by simp) stk)
      · rename_i noDrop
        clear noDrop
        cases ho : g.getSlot? q.toNat with
        | none => simp [ho] at replay
        | some op =>
        simp only [ho,Bool.and_eq_true,slotEq_iff,List.all_eq_true] at replay
        obtain ⟨⟨⟨⟨rfl',reads⟩,spec⟩,edges⟩,more⟩ := replay
        obtain ⟨candidate,e⟩ : ∃ candidate, sl = rename t.reg (remat t candidate) op :=
          ⟨sl,rfl'⟩
        clear rfl'
        subst sl
        have advance {t' : Facts} (cont : check f g (base f g) k false (p+1) (q+1) t' = true)
            {r' s' u' v' : Words} {a' : Strict.Memory} {sn' : List ObserveSnap}
            (size : r'.size = r.size) (ht : Holds t' r' u' s' v')
            (hl : Same (base f g) r' s') (hh : Upper (base f g) r'.size u' v') :
            Move m n k (atPC i b q s v ys a sn)
              (some (.next (atPC i b (p+1) r' u' xs a' sn')))
              (some (.next (atPC i b (q+1) s' v' ys a' sn'))) :=
          .next (.mk pair hf hg (fromCheck cont) (size.trans sz) ht hl hh (by simp) stk)
        have write {a' : Strict.Memory} {t' : Facts} (cont : check f g (base f g) k false (p+1) (q+1) t' = true)
            (d : VReg) (z : UInt64) {u' v' : Words}
            (ht : Holds t' (wrReg r d z) u' (wrReg s d z) v') (hh : Upper (base f g) r.size u' v') :
            Move m n k (atPC i b q s v ys a sn)
              (some (.next (atPC i b (p+1) (wrReg r d z) u' xs a' sn)))
              (some (.next (atPC i b (q+1) (wrReg s d z) v' ys a' sn))) :=
          advance cont (size_wr ..) ht (lo.write d z) (by rw [size_wr]; exact hh)
        have rdL (x : VReg) (hx : (base f g).has x = true) := (facts.read lo hi _ hx).1
        have rdH (x : VReg) (hx : (base f g).has x = true) := (facts.read lo hi _ hx).2
        cases op <;>
          simp only [rename,permitted,slotDefs,List.all_cons,List.all_nil,Bool.and_true,
            Bool.and_eq_true,decide_eq_true_eq,SinterSlot.isTerminator,Bool.false_or,inputs,special,List.mem_cons,
            List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,List.mem_append] at more reads spec safe ⊢
        case const64 =>
          rw [← lo.size]; exact write more _ _ (facts.literal lo.size safe _ _) (hi.update ..)
        case mov =>
          rw [rdL _ reads,rdH _ reads,← lo.size]; exact write more _ _ (facts.both lo.size safe ..) (hi.update ..)
        case cmp =>
          rw [rdL _ reads.1,rdL _ reads.2]; exact write more _ _ (facts.write lo.size safe _) hi
        case alu op d x y =>
          cases hm : remat t candidate y with
          | none =>
            simp only [hm,slotDefs,List.all_cons,List.all_nil,Bool.and_true,
              Bool.and_eq_true,decide_eq_true_eq] at safe ⊢
            rw [rdL _ reads.1,rdL _ reads.2]
            split
            · exact write more _ _ (facts.write lo.size safe _) hi
            · exact .trap ..
          | some imm =>
            simp only [hm,slotDefs,List.all_cons,List.all_nil,Bool.and_true,
              Bool.and_eq_true,decide_eq_true_eq] at safe ⊢
            rw [rdL _ reads.1,facts.remat_eq hm]
            unfold extend
            split
            · exact write more _ _ (facts.write lo.size safe _) hi
            · exact .trap ..
        case aluImm =>
          rw [rdL _ reads]
          split
          · exact write more _ _ (facts.write lo.size safe _) hi
          · exact .trap ..
        case select =>
          simp only [rdL _ reads.1,rdL _ reads.2.1,rdL _ reads.2.2,
              rdH _ reads.2.1,rdH _ reads.2.2,← lo.size]
          exact write more _ _ (facts.both lo.size safe ..) (hi.update ..)
        case wide =>
          rw [← lo.read _ reads.1,← lo.read _ reads.2.1,← lo.read _ reads.2.2]
          exact advance more (by simp)
            ((facts.write lo.size safe.1 _).write (lo.write ..).size (by rw [size_wr]; exact safe.2) _)
            ((lo.write ..).write ..) (by simp only [size_wr]; exact hi)
        case fpSimd =>
          rw [← lo.read _ reads.1,← lo.read _ reads.2.1,← lo.read _ reads.2.2,
              ← hi.read _ reads.1,← hi.read _ reads.2.1,← hi.read _ reads.2.2,← lo.size]
          split
          · exact write more _ _ (facts.both lo.size safe ..) (hi.update ..)
          · exact .trap ..
        case viewLen _ id _ =>
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact write more _ _ (facts.write lo.size safe _) hi
          · exact .trap ..
        case sliceLoad _ _ _ id _ _ _ =>
          rw [rdL _ reads,← lo.size]
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · split <;> exact write more _ _ (facts.both lo.size safe ..) (hi.update ..)
          · exact .trap ..
        case sliceStore _ _ id _ _ _ _ =>
          rw [rdL _ reads.1,rdL _ reads.2,rdH _ reads.2]
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact advance more rfl facts lo hi
          · exact .trap ..
        case atomicLoad64 _ _ _ id _ _ _ =>
          rw [rdL _ reads]
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact write more _ _ (facts.write lo.size safe _) hi
          · exact .trap ..
        case atomicStore64 _ _ id _ _ _ _ =>
          rw [rdL _ reads.1, rdL _ reads.2]
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact advance more rfl facts lo hi
          · exact .trap ..
        case atomicCas64 _ _ _ id _ _ _ _ _ =>
          rw [rdL _ reads.1, rdL _ reads.2.1, rdL _ reads.2.2]
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact write more _ _ (facts.write lo.size safe _) hi
          · exact .trap ..
        case atomicRmw64 _ _ _ _ id _ _ _ _ =>
          rw [rdL _ reads.1, rdL _ reads.2]
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact write more _ _ (facts.write lo.size safe _) hi
          · exact .trap ..
        case atomicFence =>
          exact advance more rfl facts lo hi
        case atomicOr64 _ id _ _ =>
          rw [rdL _ reads]
          by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
          · exact advance more rfl facts lo hi
          · exact .trap ..
        case observePt =>
          obtain ⟨he,hp⟩ := spec
          have er := (Bool.or_eq_true_iff.mp he).elim eq lo.pin
          have ep := beq_iff_eq.mp hp
          subst s q
          exact advance more rfl facts lo hi
        case br => exact jumpMove pair sz lo hi stk _ _ _ _ _ _ _ spec facts edges reads
        case brTable idx off count d _ =>
          rw [rdL _ reads, ← pair.table]
          cases ht : f.getTable off count with
          | none => exact .stuck
          | some ts =>
            let tgt := tableTarget ts d (rdReg s idx)
            have member : tgt ∈ d :: ts := by
              simp only [tgt, tableTarget]
              cases he : ts[(rdReg s idx).toNat]? with
              | none => exact List.mem_cons_self
              | some x => exact List.mem_cons_of_mem _ (List.mem_of_getElem? he)
            have mem : tgt.toNat ∈ f.tableEdges off count d := by
              unfold SinterFunc.tableEdges
              rw [ht]
              exact List.mem_map.mpr ⟨tgt, member, rfl⟩
            have ok := List.all_eq_true.mp spec _ mem
            simp only [transfersWith,ht,Option.getD_some] at edges
            have edge := List.all_eq_true.mp edges tgt member
            dsimp only
            by_cases ht : tgt.toNat < f.blocks.size
            · have hu := pair.info.2.1 ▸ ht
              have hc := (pair.block ht hu).2.1
              simp only [show tableTarget ts d (rdReg s idx) = tgt from rfl, ht, hu, ↓reduceDIte, hc]
              split
              · obtain ⟨_,rel⟩ := branch pair ht hu sz lo hi stk ok facts edge [] (.inl rfl) [] [] a sn
                exact .next rel
              · exact .stuck
            · have hu := pair.info.2.1 ▸ ht
              simp only [show tableTarget ts d (rdReg s idx) = tgt from rfl, ht, hu, ↓reduceDIte]
              exact .stuck
        case brCond =>
          simp only [rdL _ reads.1]
          obtain ⟨yes,no⟩ := spec
          split
          · exact jumpMove pair sz lo hi stk _ _ _ _ _ _ _ yes facts (Bool.and_eq_true_iff.mp edges).1 (fun x hx => reads.2 x (.inl hx))
          · exact jumpMove pair sz lo hi stk _ _ _ _ _ _ _ no facts (Bool.and_eq_true_iff.mp edges).2 (fun x hx => reads.2 x (.inr hx))
        case trap => exact .trap ..
        case shapeGuard | shapeLoad | shapeStore => exact .stuck
        case ret =>
          rw [rdL _ reads,rdH _ reads]
          cases stk with
          | nil => exact .ret ..
          | push pp h1 h2 ok size prev okd low high tail =>
            dsimp only
            simp only [wrReg_size, ← low.size]
            exact .next (.mk pp h1 h2 ok (by rw [size_wr,size]) (prev.both_ret low.size okd ..)
              (low.write ..) (by rw [size_wr]; exact high.update ..) (by simp) tail)

        case call ty d tok c o cnt tin | tailCall c o cnt tin =>
          rcases lookup h c with ⟨bad,bad'⟩ | ⟨f',g',callee⟩
          · simp only [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad',↓reduceDIte]
            exact .stuck
          simp only [callee.hm,callee.hn,↓reduceDIte,callee.src,callee.dst,gt_iff_lt]
          by_cases h1 : 0 < f'.blocks.size
          · have h2 := callee.info.2.1 ▸ h1
            obtain ⟨off,len,_⟩ := callee.block h1 h2
            simp only [h1,h2,↓reduceDIte,↓reduceIte,getElem!_pos f'.blocks 0 h1,getElem!_pos g'.blocks 0 h2,
              ← pair.info.2.2,← callee.info.2.2,← off,← len,← callee.info.1]
            cases he : f.getArgs o cnt with
            | none => exact .stuck
            | some as =>
              rw [he] at reads
              obtain ⟨e,e'⟩ := Dce.map_eq lo hi (ds := as) reads
              cases f'.getArgs f'.blocks[0].paramsOff f'.blocks[0].paramsCnt with
              | none => exact .stuck
              | some ds =>
                simp only [e,e']
                let z := Array.replicate f'.numRegs.toNat (0 : UInt64)
                have st {x y} (hs : Stack m n x y) := start callee h1 h2 (bindParams z ds (as.map (rdReg s)))
                  (bindParamsHi f'.numRegs.toNat z ds (as.map (rdReg v)))
                  (by simp [size_bind,z])
                  (by rw [size_bind]; simp only [z,Array.size_replicate]; apply size_bindHi; simp)
                  hs a sn
                first
                | obtain ⟨_,hh⟩ := st stk; exact Move.next hh
                | obtain ⟨_,hh⟩ := st (.push (d := d) pair hf hg (fromCheck more) sz facts (.inr safe) lo hi stk); exact Move.next hh
          · have h2 := callee.info.2.1 ▸ h1
            simp only [h1,h2,↓reduceDIte,↓reduceIte]
            exact .stuck

theorem forward {x y : ExecState} {k : Nat} {o : StepOutcome}
    (h : ModulePairs checkFn m n) (rel : Related m n k x y)
    (fuel : Nat) (run : runSteps fuel m x = some o) :
    ∃ j ≤ fuel, runSteps j n y = some o := by
  induction fuel generalizing k x y with
  | zero => contradiction
  | succ fuel ih =>
    cases k with
    | zero => cases rel; simp_all only [cursor_zero,Bool.false_eq_true]
    | succ k =>
      have mv := step h rel
      rw [runSteps] at run
      generalize hx : stepState m x = a at mv run
      generalize hy : stepState n y = b at mv
      cases mv with
      | stuck => contradiction
      | ret | trap => exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), by rw [runSteps,hy]; exact run⟩
      | skip r =>
        obtain ⟨j,hj,eq⟩ := ih r run
        exact ⟨j,Nat.le_succ_of_le hj,eq⟩
      | next r =>
        obtain ⟨j,hj,eq⟩ := ih r run
        exact ⟨j+1,Nat.succ_le_succ hj,by rw [runSteps,hy]; exact eq⟩

theorem backward {x y : ExecState} {k : Nat} {o : StepOutcome}
    (h : ModulePairs checkFn m n) (rel : Related m n k x y)
    (fuel : Nat) (run : runSteps fuel n y = some o) :
    ∃ j, runSteps j m x = some o := by
  induction fuel generalizing k x y with
  | zero => contradiction
  | succ fuel ih =>
    induction k generalizing x with
    | zero => cases rel; simp_all only [cursor_zero,Bool.false_eq_true]
    | succ k inner =>
      have mv := step h rel
      generalize hx : stepState m x = a at mv
      generalize hy : stepState n y = b at mv
      cases mv with
      | stuck => rw [runSteps,hy] at run; contradiction
      | ret | trap => rw [runSteps,hy] at run; exact ⟨1,by rw [runSteps,hx]; exact run⟩
      | skip r =>
        obtain ⟨j,eq⟩ := inner r
        exact ⟨j+1,by rw [runSteps,hx]; exact eq⟩
      | next r =>
        rw [runSteps,hy] at run
        obtain ⟨j,eq⟩ := ih r run
        exact ⟨j+1,by rw [runSteps,hx]; exact eq⟩

/-- Fuel counts individual slots, so exact outcomes (including traps,
    memory and snapshots) are compared up to a change in step count. -/
theorem pairs_evalModule {m n : SinterModule} (h : ModulePairs checkFn m n)
    (args : List UInt64) (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k m args mem = some o) ↔ (∃ k, evalModule k n args mem = some o) := by
  have idEq := h.entry
  unfold evalModule
  rw [← idEq]
  rcases lookup h m.entryFunc with ⟨bad,bad'⟩ | ⟨f,g,pair⟩
  · simp [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad']
  simp only [pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst]
  by_cases hf : 0 < f.blocks.size
  · have hg := pair.info.2.1 ▸ hf
    obtain ⟨off,cnt,_⟩ := pair.block hf hg
    simp only [hf,hg,↓reduceDIte,← pair.info.2.2,← off,← cnt,← pair.info.1]
    cases f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt with
    | none => rfl
    | some ds =>
      by_cases len : (ds.length == args.length) = true
      · simp only [len,↓reduceIte]
        obtain ⟨j,r⟩ := start pair hf hg (bindParams (Array.replicate f.numRegs.toNat 0) ds args)
          #[] (by simp [size_bind]) (by simp) .nil mem []
        constructor
        · rintro ⟨k,hk⟩
          obtain ⟨l,_,hl⟩ := forward h r k hk
          exact ⟨l,hl⟩
        · rintro ⟨k,hk⟩
          exact backward h r k hk
      · simp [len]
  · have hg := pair.info.2.1 ▸ hf
    simp [hf,hg]

theorem pairs_of_valid {m n : SinterModule} (h : valid m n = true) :
    ModulePairs checkFn m n := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1.2, h.1.2, fun i hm hn => ?_⟩
  have ok := h.2 i (List.mem_range.mpr hm)
  simp only [hm, hn, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true] at ok
  exact Bool.or_eq_true_iff.mpr (ok.imp_right And.right)

theorem valid_evalModule {m n : SinterModule} (h : valid m n = true)
    (args : List UInt64) (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k m args mem = some o) ↔ (∃ k, evalModule k n args mem = some o) :=
  pairs_evalModule (pairs_of_valid h) args mem o

end Split

open Sinter.Ir

def checkSsaSplit (src dst : SinterModule) := Split.valid dst src

theorem checkSsaSplit_evalModule_sound {src dst : SinterModule} (h : checkSsaSplit src dst = true)
    (args : List UInt64) (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k src args mem = some o) ↔ (∃ k, evalModule k dst args mem = some o) :=
  (Split.valid_evalModule h args mem o).symm

end Sinter.Opt
