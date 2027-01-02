/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionBuild
import Sinter.Opt.SsaDce
import Sinter.Opt.SsaRemat
import Sinter.Backend.RegAlloc

/-! Native lowering after the observation layout has been fixed. The low
bank, block labels and PC of every observation are public. A low-only
substitution uses add-immediate zero, since a move also copies the high
bank. An immediate may replace a literal only when sign extension is exact. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Sinter.Core
open Sinter.Ir Sinter.Opt
namespace RegionLower

abbrev Slots := List SinterSlot
abbrev Literals := List (VReg × UInt64)

structure Facts where
  cse : RegionFacts
  lits : Literals := []
  ty : VReg → Option ValTy
  clean : Bool

def mayCopyHi : Expr → Bool
  | .mov .. | .mux .. => true
  | _ => false

def advanceFacts (g : Facts) (d : VReg) (e : Expr) : Facts :=
  let rest := g.lits.filter fun x => x.1 != d
  let lits := match e with
    | .lit _ n => if d.toNat < g.cse.bound then (d,n) :: rest else rest
    | _ => rest
  ⟨gen g.cse ⟨d,e,.compute⟩,lits,g.ty,g.clean && !mayCopyHi e⟩

def Facts.Valid (g : Facts) (s : ExecState) : Prop :=
  g.cse.Holds emptyCache s ∧ ∀ x w, (x,w) ∈ g.lits → rdReg s.regs x = w

theorem advance_valid {s : ExecState} {g : Facts} (h : g.Valid s)
    {d : VReg} {e : Expr} {v : Value} (eq : e.eval s = some v) :
    (advanceFacts g d e).Valid (put s d v) := by
  refine ⟨gen_ok (a := ⟨d,e,.compute⟩) h.1 eq,?_⟩
  intro x w mem
  have keep (m : (x,w) ∈ g.lits.filter fun z => z.1 != d) :
      rdReg (put s d v).regs x = w := by
    simp only [List.mem_filter,bne_iff_ne] at m
    exact (readOther s.regs v.1 m.2).trans (h.2 _ _ m.1)
  cases e <;> try exact keep mem
  rename_i t n
  simp only [advanceFacts] at mem
  split at mem <;> try exact keep mem
  rename_i lt
  rcases List.mem_cons.mp mem with eq'|mh
  · cases eq'
    simp only [Expr.eval,Option.some.injEq] at eq
    subst v
    exact readSelf (Nat.lt_of_lt_of_le lt h.1.1) _
  · exact keep mh

def Clean (g : Facts) (s : ExecState) :=
  g.clean = true → s.regsHi = Array.replicate s.regs.size 0 ∨
    s.regsHi = #[] ∧ g.lits = []

theorem zero_hi (n : Nat) (d : VReg) :
    wrRegHi n (Array.replicate n 0) d 0 = Array.replicate n 0 := by
  simp only [wrRegHi,Array.size_replicate,Nat.lt_irrefl,↓reduceIte]
  split <;> try rfl
  apply Array.ext (by simp)
  intro i hi hj
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,Array.getElem_set]

theorem clean_next {s : ExecState} {g : Facts} (h : Clean g s)
    {d : VReg} {e : Expr} {v : Value} (eq : e.eval s = some v) :
    Clean (advanceFacts g d e) (put s d v) := by
  intro ok
  simp only [advanceFacts,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have old := h ok.1
  have size : (put s d v).regs.size = s.regs.size := wrReg_size ..
  rw [size]
  cases e with
  | lit t w =>
    cases eq
    left
    change wrRegHi _ _ _ 0 = _
    rcases old with hi|⟨hi,_⟩
    · rw [hi,zero_hi]
    · rw [hi]
      have pad : (if (#[] : Array UInt64).size < s.regs.size then
          #[] ++ Array.replicate (s.regs.size - (#[] : Array UInt64).size) (0 : UInt64)
          else #[]) = Array.replicate s.regs.size 0 := by
        by_cases hz : s.regs.size = 0
        · simp [hz]
        · simp [Nat.pos_of_ne_zero hz]
      change wrReg _ _ _ = _
      rw [pad]
      simpa only [wrRegHi,Array.size_replicate,Nat.lt_irrefl,↓reduceIte,wrReg] using zero_hi s.regs.size d
  | mov | mux => have := ok.2; contradiction
  | _ =>
    have lo : v.2 = none := by simp [Expr.eval] at eq; grind
    simp only [put,lo]
    rcases old with hi|⟨hi,lits⟩
    · exact .inl hi
    · exact .inr ⟨hi,by simp [advanceFacts,lits]⟩

def extend (k : UInt32) := UInt64.ofBitVec (k.toBitVec.signExtend 64)

def literal (g : Facts) (op : AluOp) (y : VReg) : Option UInt32 := do
  guard (Backend.aluOpSupportsImm op)
  let w ← g.lits.lookup y
  guard (extend w.toUInt32 == w)
  return w.toUInt32

def specialize (g : Facts) : Expr → Expr
  | .bin op x y => match literal g op y with
    | some k => .imm op x k
    | none => .bin op x y
  | e => e

private theorem mem_lookup {l : Literals} {x : VReg} {w : UInt64}
    (h : l.lookup x = some w) : (x,w) ∈ l := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rcases p with ⟨y,v⟩
    simp only [List.lookup] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem specialize_ok {g : Facts} {s : ExecState} (h : g.Valid s) (e : Expr) :
    (specialize g e).eval s = e.eval s := by
  cases e <;> try rfl
  rename_i op x y
  simp only [specialize]
  split <;> try rfl
  rename_i k eq
  simp only [literal,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at eq
  obtain ⟨_,_,w,mem,_,test,rfl⟩ := eq
  have he := h.2 y w (mem_lookup mem)
  have exactImm : extend w.toUInt32 = w := by
    simp [guard] at test
    exact test
  unfold extend at exactImm
  simp only [Expr.eval,he,exactImm]

/-- Fuse the region visitor with scalar instruction selection. The post
facts always describe the original expression even after substitution. -/
def reuse (g : Facts) (d : VReg) (e : Expr) : Assign :=
  match RegionCSE.rule g.cse (scalar d e) with
  | some (.step (.set ⟨_,_,.low x⟩)) => ⟨d,e,.low x⟩
  | _ => ⟨d,specialize g e,.compute⟩

def emit (a : Assign) : SinterSlot :=
  match a.src with
  | .low x => .aluImm .add64 a.dst x 0
  | _ => a.expr.slot a.dst

def encoded (a : Assign) : Expr :=
  match a.src with
  | .low x => .imm .add64 x 0
  | _ => a.expr

theorem emit_eq (a : Assign) : emit a = (encoded a).slot a.dst := by
  cases a with | mk _ _ src => cases src <;> rfl

theorem reuse_ok {g : Facts} {s : ExecState} (h : g.Valid s) (d : VReg) (e : Expr) :
    (encoded (reuse g d e)).eval s = e.eval s := by
  unfold reuse
  simp only [scalar,RegionCSE.rule]
  cases found : g.cse.available.find? (fun b => decide (b.e = e)) with
  | none => exact specialize_ok h _
  | some b =>
    have valid := h.1.2 b (List.mem_of_find?_eq_some found)
    have same := List.find?_some found
    have eq : b.e = e := of_decide_eq_true same
    subst e
    simp only [Option.map_some,RegionCSE.reuse,Binding.valid] at valid ⊢
    cases hr : b.reg with
    | none => exact specialize_ok h _
    | some x =>
      rw [hr] at valid
      rw [valid]
      change (evalAlu .add64 (rdReg s.regs x) 0).map (fun z => (z,none)) = some (rdReg s.regs x,none)
      simp [evalAlu]

/-- Folding to a constant clears the high bank. Require a zero bank and
an existing literal, which has already materialized its full width. -/
def fold (g : Facts) (d : VReg) : Expr → Option UInt64
  | .imm op x k => do
    guard (g.clean && g.ty d == some .i64)
    let w ← g.lits.lookup x
    evalAlu op w (extend k)
  | _ => none

def select (g : Facts) (d : VReg) (e : Expr) : Assign :=
  match fold g d e with
  | some w => ⟨d,.lit .i64 w,.compute⟩
  | none => reuse g d e

theorem fold_ok {s : ExecState} {g : Facts} (h : g.Valid s) (clean : Clean g s)
    {d : VReg} {e : Expr} {n : UInt64} (eq : fold g d e = some n) :
    e.eval s = some (n,none) ∧ put s d (n,some 0) = put s d (n,none) := by
  cases e <;> try contradiction
  rename_i op x k
  simp only [fold,Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
  obtain ⟨_,test,w,hw,alu⟩ := eq
  simp [guard] at test
  have mem := mem_lookup hw
  obtain hi|⟨_,hl⟩ := clean test.1
  · unfold extend at alu
    simp only [Expr.eval,h.2 _ _ mem,alu,Option.map_some,put,hi,zero_hi]
    exact ⟨trivial,trivial⟩
  · simp [hl] at mem

/-- A straight region is closed by a real return. Effects and other
transfers keep their original block representation. -/
def visit : Facts → Slots → SRegion
  | _, [s@(.ret ..)] => .effect s
  | g, s :: ss => match instruction s with
    | .step (.set a) =>
      .seq (.step (.set (select g a.dst a.expr))) (visit (advanceFacts g a.dst a.expr) ss)
    | .effect (.observePt ..) => .seq (.effect s) (visit g ss)
    | _ => .cfg
  | _, [] => .cfg

def flatten : SRegion → Option Slots
  | .effect s => some [s]
  | .seq (.step (.set a)) r => (flatten r).map (emit a :: ·)
  | .seq (.effect s) r => (flatten r).map (s :: ·)
  | _ => none

def pack (f : SinterFunc) (ss : Slots) : SinterFunc :=
  let fn := SinterFunc.ofSlots f.name f.arity f.retTy f.regTypes f.blocks ss.toArray #[]
  { fn with numRegs := f.numRegs, argsSlab := f.argsSlab }

def nullary (f : SinterFunc) : Bool :=
  match f.blocks[0]? with
  | some b => f.getArgs b.paramsOff b.paramsCnt == some []
  | none => false

abbrev initial (f : SinterFunc) : Facts := ⟨⟨f.numRegs.toNat,[]⟩,[],regTy? f,nullary f⟩

def region (f : SinterFunc) : SRegion :=
  match f.blocks.toList, f.decodeAllSlots with
  | [b], some ss =>
    if b.startOp == 0 && b.endOp == f.numOps && !f.regTypes.toList.contains .shapeGuard then
      visit (initial f) ss
    else .cfg
  | _,_ => .cfg

end RegionLower

def lowerRegion (f : SinterFunc) (r : SRegion) : SinterFunc :=
  if f.blocks.size == 1 then
    match RegionLower.flatten r with
    | some ss => RegionLower.pack f ss
    | none => f
  else RegionBuild.materialize f r

@[simp] theorem lower_cfg (f : SinterFunc) : lowerRegion f .cfg = f := by
  unfold lowerRegion
  split <;> rfl

/-- An opaque continuation makes all outgoing registers live. In particular
the elaborator cannot introduce a fuel-only self copy into SSA. -/
private def openBlock (f : SinterFunc) (xs : RegionLower.Slots) : SRegion :=
  let lift := fun op =>
    match instruction op with
    | .step (.set a) =>
      if regTy? f a.dst == some .i64 then scalar a.dst a.expr else .effect op
    | _ => .effect op
  xs.foldr (fun op r => SRegion.seq (lift op) r) .cfg

private def slotsOf : SRegion → Option RegionLower.Slots
  | .seq (.step (.set a)) r => (slotsOf r).map (RegionLower.emit a :: ·)
  | .seq (.effect op) r => (slotsOf r).map (op :: ·)
  | .cfg => some []
  | _ => none

/-- Across a unique forward edge the predecessor's postcondition holds
after killing the incoming parallel copies. Start a fresh scope at merges,
back edges and the function entry. Share the immutable expression graph
but never publish one sibling's bindings to another. -/
private def scheduleBlocks (f : SinterFunc) (bs : Array RegionLower.Slots) : RegionLower.Slots := Id.run do
  -- SIMD high words can cross edges in scalar-typed registers. Keep
  -- such functions block-local, with the same full-bank support boundary.
  if bs.size ≤ 1 || f.regTypes.toList.contains .v128 then
    return bs.toList.flatMap fun xs =>
      (slotsOf (elaborateRegion f.numRegs.toNat (openBlock f xs))).getD xs
  let preds := blockPredsFromSlices f bs.size bs
  let fresh := ScopedAeGraph.initial f.numRegs.toNat
  let root := (fresh,ScopedAeGraph.emptySea)
  let mut scopes : Array (ScopedAeGraph.Scope × ScopedAeGraph.PureSea) := #[]
  let mut out := #[]
  for xs in bs, i in [:bs.size] do
    let some term := xs.getLast? | return bs.toList.flatten
    let some block := f.blocks[i]? | return bs.toList.flatten
    let enter := match preds[i]? with
      | some [p] =>
        if i == 0 then root else
        match scopes[p]?, f.getArgs block.paramsOff block.paramsCnt with
        | some (scope,graph), some ps => (scope.clobber {regs := ps},graph)
        | _, _ => root
      | _ => root
    let r := ScopedAeGraph.walk enter.1 enter.2 ScopedAeGraph.off (openBlock f xs.dropLast)
    let some body := slotsOf r.frag.code | return bs.toList.flatten
    out := out.push (body ++ [term])
    scopes := scopes.push (r.next,r.graph)
  return out.toList.flatten

private def scheduleNative (g : SinterFunc) (bs : Array RegionLower.Slots) : SinterFunc :=
  let ss := scheduleBlocks g bs
  match Remat.schedule? g ss with
  | some out => out
  | none => RegionLower.pack g ss

private def reslice (g : SinterFunc) : SinterFunc :=
  match g.blockSlices with
  | none => g
  | some bs => scheduleNative g bs

private def blockLocal (f : SinterFunc) : Bool :=
  f.blocks.size < 2 || f.blocks.size > 4096 || f.regTypes.toList.contains .v128

/-- Query the lifted control structure for edits before scheduling the
    entire region. Only a materialized edit needs new block boundaries. -/
def buildNative (f : SinterFunc) : SinterFunc :=
  match f.blockSlices with
  | none => f
  | some bs =>
    if blockLocal f then scheduleNative f bs else
    match RegionBuild.native? f bs (layout f bs) with
    | some g => reslice g
    | none => scheduleNative f bs

/-- Unconditional pipeline used as the reference for edit discovery. -/
def buildNativeReference (f : SinterFunc) : SinterFunc :=
  reslice (if blockLocal f then f else lowerRegion f (optimize f.numRegs.toNat (liftFunc f) false))

/-- Exact agreement with exhaustive structured optimization and scheduling,
    including the original behavior on malformed or overlapping blocks. -/
theorem buildNative_eq (f : SinterFunc) :
    buildNative f = buildNativeReference f := by
  unfold buildNativeReference
  unfold buildNative
  by_cases small : blockLocal f = true
  · simp [small,reslice]
  have big : f.blocks.size ≠ 1 := by
    intro h
    simp [blockLocal,h] at small
  simp only [small,↓reduceIte,lowerRegion,beq_iff_eq,big,liftFunc]
  cases h : f.blockSlices with
  | none =>
    rw [RegionBuild.malformed _ _ h]
    simp [reslice,h]
  | some bs =>
    simp only [Option.map_some,Option.getD_some]
    rw [← RegionBuild.native_eq _ _ _ h]
    cases RegionBuild.native? f bs (layout f bs) <;> first | rfl | simp [reslice,h]

def prepareNative (f : SinterFunc) := Opt.Dce.beforePublish (buildNative f)

namespace RegionLower

def straight (f : SinterFunc) : SinterFunc := lowerRegion f (region f)

inductive Line : Facts → Slots → Slots → Prop
  | ret (g : Facts) (ty : ValTy) (v t : VReg) : Line g [.ret ty v t] [.ret ty v t]
  | obs {g xs ys} (i : UInt32) (t : VReg) (rest : Line g xs ys) :
      Line g (.observePt i t :: xs) (.observePt i t :: ys)
  | set {g xs ys} (d : VReg) (e : Expr)
      (rest : Line (advanceFacts g d e) xs ys) :
      Line g (e.slot d :: xs) (emit (select g d e) :: ys)

theorem visit_line {g : Facts} {xs ys : Slots}
    (h : flatten (visit g xs) = some ys) : Line g xs ys := by
  induction xs generalizing g ys with
  | nil => contradiction
  | cons s ss ih =>
    cases s <;> try simp only [visit,instruction,scalar,flatten,Option.map_eq_some_iff] at h
    all_goals try contradiction
    case ret t v k =>
      cases ss <;> simp [visit,instruction,flatten] at h
      subst ys
      exact .ret ..
    all_goals
      obtain ⟨zs,hz,rfl⟩ := h
      first | exact Line.obs _ _ (ih hz) | exact Line.set _ _ (ih hz)

theorem Line.length {g : Facts} {xs ys : Slots} (h : Line g xs ys) :
    ys.length = xs.length := by
  induction h <;> simp_all

structure Straight (f t : SinterFunc) : Prop where
  info : ∃ b xs ys, f.blocks.toList = [b] ∧ b.startOp = 0 ∧ b.endOp = f.numOps ∧
    f.regTypes.toList.contains .shapeGuard = false ∧ f.decodeAllSlots = some xs ∧
    Line (initial f) xs ys ∧ t = pack f ys

theorem cases_straight (f : SinterFunc) : straight f = f ∨ Straight f (straight f) := by
  unfold straight region
  split <;> try exact .inl (lower_cfg _)
  rename_i b xs hb hx
  split <;> try exact .inl (lower_cfg _)
  rename_i ok
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  have one : f.blocks.size = 1 := by rw [← Array.length_toList,hb]; rfl
  rw [lowerRegion,ite_eq_left (beq_iff_eq.mpr one)]
  split
  · rename_i ys h
    exact .inr ⟨b,xs,ys,hb,ok.1.1,ok.1.2,ok.2,hx,visit_line h,rfl⟩
  · exact .inl rfl

theorem decode_pack {f : SinterFunc} {xs ys : Slots}
    (dec : f.decodeAllSlots = some xs) (len : ys.length = xs.length) :
    (pack f ys).decodeAllSlots = some ys := by
  have size : ys.toArray.size.toUInt32.toNat = ys.toArray.size := by
    simp [len,SinterFunc.length_of_decode dec]
  simp only [pack,SinterFunc.ofSlots,SinterFunc.decodeAllSlots,SinterFunc.fromSlots,
    size,↓reduceDIte,Option.map_some,List.toList_toArray]

namespace Guard
open LoopFacts AlgebraicAnalysis.Guarded

def resolve (f : SinterFunc) (dst off : UInt16) (cnt : UInt8) : Option Edge := do
  let b ← f.blocks[dst.toNat]?
  let ps ← f.getArgs b.paramsOff b.paramsCnt
  let xs ← f.getArgs off cnt
  return ⟨dst,b.startOp,ps.toArray,xs.toArray⟩

def allowed (f : SinterFunc) (l : Loop) (j : UInt16) (p : Summary)
    (c : Option VReg) (dst off : UInt16) (cnt : UInt8) : Bool :=
  (resolve f dst off cnt).any (l.permits j p c)

def terminator (f : SinterFunc) (l : Loop) (j : UInt16) (p : Summary) : SinterSlot → Bool
  | .ret .. | .trap .. => true
  | .br d o n _ => allowed f l j p none d o n
  | .brCond c a b d e g h _ =>
    allowed f l j p (some c) a b d && allowed f l j p none e g h
  | _ => false

/-- Incremental left-associated fold. Retain the source summary even
    when a comparison was replaced. Only normal edges have successors. -/
def walk (f : SinterFunc) (l : Loop) (j : UInt16) : Summary → Slots → Option Slots
  | _, [] => none
  | p, [s] => if terminator f l j p s then some [l.term j p s] else none
  | p, s :: t :: ss =>
    if transfer s then none else
    (walk f l j (l.next p s) (t::ss)).map (l.replace j p s :: ·)

/-- Check both instruction slabs at the PCs actually fetched. This
    also rejects overlap and holes that would change the proposed code. -/
def matchesAt (f : SinterFunc) : UInt32 → Slots → Bool
  | _, [] => true
  | pc, s::ss => f.getSlot? pc.toNat == some s && matchesAt f (pc+1) ss

def proposed (f : SinterFunc) (bs : Array Slots) (i : Nat) : Option Loop := do
  let .brCond c dst _ _ _ _ _ _ :: .cmp .ult false flag x n :: _ := bs[i]!.reverse | none
  guard (c == flag && i != 0 && dst != 0 && dst.toNat != i)
  let body ← bs[dst.toNat]?
  guard (body.any fun
    | .cmp _ false _ a _ => a == x
    | _ => false)
  let init ← bs[0]?
  let bound := fun r => init.findSome? fun
    | .const64 _ d w => if d == r then some w.toNat else none
    | _ => none
  let start := do
    let .br h off cnt _ ← init.getLast? | none
    guard (h.toNat == i)
    let e ← resolve f h off cnt
    bound (origin x e.params.toList e.args.toList x)
  let inc := body.findSome? fun
    | .aluImm .add64 _ a k => if a == x then some k.toNat else none
    | _ => none
  return ⟨f.numRegs.toNat,i.toUInt16,dst,x,n,flag,start.getD 0,
    inc.getD 1,(bound n).getD (2^64-1)⟩

def row (f : SinterFunc) (l : Loop) (bs : Array Slots) (i : Nat) : Option Slots :=
  (bs[i]?).bind (walk f l i.toUInt16 l.init)

def check (f t : SinterFunc) (l : Loop) (bs : Array Slots) (rows : Array (Option Slots)) :=
  l.size == f.numRegs.toNat && l.header != 0 && l.body != 0 &&
  (List.range f.blocks.size).all fun i =>
    match f.blocks[i]?,bs[i]?,rows[i]? with
    | some b,some xs,some (some ys) =>
      matchesAt f b.startOp xs && matchesAt t b.startOp ys
    | _,_,_ => false

structure Valid (f t : SinterFunc) (l : Loop) : Prop where
  packed : ∃ ys, t = pack f ys
  wf : checkFuncWf #[] t = true
  cert : ∃ bs, check f t l bs ((List.range f.blocks.size).map (row f l bs)).toArray = true

def lower? (f : SinterFunc) : Option SinterFunc := do
  let bs ← f.blockSlices
  let indices := List.range f.blocks.size
  let l ← (List.range bs.size).findSome? (proposed f bs)
  let rows := (indices.map (row f l bs)).toArray
  let ys := rows.toList.flatMap (·.getD [])
  let t := pack f ys
  guard (check f t l bs rows && checkFuncWf #[] t)
  return t

theorem valid {f t : SinterFunc} (h : lower? f = some t) : ∃ l, Valid f t l := by
  simp only [lower?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨bs,_,l,_,_,test,rfl⟩ := h
  simp [guard] at test
  exact ⟨l,⟨_,rfl⟩,test.2,bs,test.1⟩

end Guard

inductive Modified (f t : SinterFunc) : Prop
  | line (h : Straight f t)
  | loop {l} (h : Guard.Valid f t l)

def lower (f : SinterFunc) :=
  if f.blocks.size < 2 then straight f else (Guard.lower? f).getD f

theorem cases_lower (f : SinterFunc) : lower f = f ∨ Modified f (lower f) := by
  unfold lower
  split
  · exact (cases_straight f).imp_right .line
  cases h : Guard.lower? f with
  | none => exact .inl rfl
  | some t =>
    obtain ⟨l,v⟩ := Guard.valid h
    exact .inr (.loop v)

end RegionLower
end Sinter.Core
