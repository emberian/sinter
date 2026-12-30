-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Opt.SsaDce

/-! Variable-length simulation for slot rewrites with observable PCs. -/
set_option autoImplicit false
namespace Sinter.Opt.LoopOpt
open Sinter.Ir Trjitt.FastByteSlab
abbrev Words := Array UInt64
abbrev Mem := Array ArenaView

def patch (f : SinterFunc) (i : Nat) (s : SinterSlot) : SinterFunc :=
  let w := s.encodeSlot
  let ext := Array.ofFn fun j : Fin f.numOps.toNat =>
    if j.val = i then s.encodeExt else f.opExt[j.val]?.getD 0
  {f with opExt := ext, opsSlab := baWriteU64LE (baWriteU64LE f.opsSlab (16*i) w.1) (16*i+8) w.2}

variable {f g : SinterFunc} {i j : Nat} {s t : SinterSlot}

theorem fetch (ok : f.getSlot? i = some t) (s : SinterSlot) (j : Nat) :
    (patch f i s).getSlot? j = if j = i then some s else f.getSlot? j := by
  unfold SinterFunc.getSlot? at ok
  split at ok <;> try contradiction
  next h =>
    simp only [patch,SinterFunc.getSlot?,baWriteU64LE_size]
    by_cases e : j = i
    · subst j
      simp only [Array.getElem?_eq_getElem (show i < (Array.ofFn (n := f.numOps.toNat) (fun j => if j.val = i then s.encodeExt else f.opExt[j.val]?.getD 0)).size by simpa using h.1), Array.getElem_ofFn, ↓reduceIte, Option.getD_some]
      rw [ite_eq_left h,baReadU64LE_write_disjoint,baReadU64LE_write_self,
        baReadU64LE_write_self,SinterSlot.decodeSlot_encodeSlot] <;> (try rw [baWriteU64LE_size]) <;> omega
    · rw [ite_eq_right e]
      split
      · rename_i hj
        have he : (Array.ofFn (n := f.numOps.toNat) (fun x => if x.val = i then s.encodeExt else f.opExt[x.val]?.getD 0))[j]?.getD 0 = f.opExt[j]?.getD 0 := by
          rw [Array.getElem?_eq_getElem (by simpa using hj.1)]
          simp [e]
        rw [he,baReadU64LE_write_disjoint,baReadU64LE_write_disjoint,
          baReadU64LE_write_disjoint,baReadU64LE_write_disjoint] <;> omega
      · rfl

#trjitt_verify_axioms fetch

def allOps (f : SinterFunc) (test : Nat → SinterSlot → Bool) : Bool :=
  (List.range f.numOps.toNat).all fun i =>
    match f.getSlot? i with | none => true | some x => test i x

theorem atOp {test : Nat → SinterSlot → Bool} (h : allOps f test = true)
    (hs : f.getSlot? i = some s) : test i s = true := by
  have lt : i < f.numOps.toNat := by
    unfold SinterFunc.getSlot? at hs
    split at hs <;> simp_all
  have := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  simpa [hs] using this

def scalarSlot : SinterSlot → Bool
  | .brTable .. | .fpSimd .. | .sliceStore .w128 .. => false
  | _ => true

def scalar (f : SinterFunc) := allOps f (fun _ s => scalarSlot s)

-- Low words, memory and every snapshot are exact. A const64 clears its
-- upper lane whereas cmp leaves it alone. Scalar code cannot observe that
-- difference, including via a suspended caller.
abbrev Inv := UInt32 → Words → Mem → Prop

inductive Value where
  | lit (ty : ValTy) (v : UInt64)
  | bin (op : AluOp) (x y : VReg)
  | imm (op : AluOp) (x : VReg) (v : UInt32)
  | test (cc : CmpCond) (w : Bool) (x y : VReg)
  | len (vid : UInt16)
  deriving Inhabited

def Value.slot (d tok : VReg) : Value → SinterSlot
  | .lit ty v => .const64 ty d v
  | .bin op x y => .alu op d x y
  | .imm op x v => .aluImm op d x v
  | .test cc w x y => .cmp cc w d x y
  | .len vid => .viewLen d vid tok

def Value.eval (r : Words) (a : Mem) : Value → Option UInt64
  | .lit _ v => some v
  | .bin op x y => evalAlu op (rdReg r x) (rdReg r y)
  | .imm op x v => evalAlu op (rdReg r x) (AeGraph.signImm v)
  | .test cc w x y => some (evalCmp cc w (rdReg r x) (rdReg r y))
  | .len vid => a[vid.toNat]?.map (·.byteLen)

def Value.trap : Value → UInt32
  | .len _ => 2
  | _ => 1

structure Info (f g : SinterFunc) : Prop where
  regs : f.numRegs = g.numRegs
  args : f.getArgs = g.getArgs
  blocks : f.blocks.size = g.blocks.size
  params : ∀ {i : Nat} (h : i < f.blocks.size) (k : i < g.blocks.size),
    f.blocks[i].paramsOff = g.blocks[i].paramsOff ∧ f.blocks[i].paramsCnt = g.blocks[i].paramsCnt
  entry : ∀ (h : 0 < f.blocks.size) (k : 0 < g.blocks.size),
    f.blocks[0].startOp = g.blocks[0].startOp

variable {P : Inv} {p q : UInt32} {r : Words} {a : Mem}

inductive Land (f : SinterFunc) (P : Inv) (p q : UInt32) (r : Words) (a : Mem) : Prop
  | same (eq : p = q) (ok : P p r a)
  | skip (d tok : VReg) (v : Value) (z : UInt64)
    (get : f.getSlot? p.toNat = some (v.slot d tok))
    (val : v.eval r a = some z) (wr : wrReg r d z = r)
    (eq : p+1 = q) (ok : P q r a)

structure Edge where
  b : UInt16
  off : UInt16
  cnt : UInt8
  deriving Inhabited, DecidableEq

def edge (f g : SinterFunc) (P : Inv) (r : Words) (a : Mem) (e : Edge) : Prop :=
  ∀ (h : e.b.toNat < f.blocks.size) (k : e.b.toNat < g.blocks.size) xs ys,
    f.getArgs e.off e.cnt = some xs →
    f.getArgs f.blocks[e.b.toNat].paramsOff f.blocks[e.b.toNat].paramsCnt = some ys →
    Land f P f.blocks[e.b.toNat].startOp g.blocks[e.b.toNat].startOp
      (bindParams r ys (xs.map (rdReg r))) a

def choose (r : Words) (d : VReg) (t u : Edge) : Edge :=
  if rdReg r d != 0 then t else u

def dsts : SinterSlot → List VReg
  | .const64 _ d _ | .alu _ d .. | .aluImm _ d .. | .mov _ d ..
  | .select _ d .. | .sliceLoad _ _ d .. | .viewLen d .. | .fpSimd _ d ..
  | .atomicLoad64 d .. | .atomicCas64 d .. | .atomicRmw64 _ d ..
  | .call _ d .. | .cmp _ _ d .. => [d]
  | .wide _ d e .. => [d,e]
  | _ => []

def effect (s : SinterSlot) (r u : Words) (a b : Mem) : Prop :=
  r.size = u.size ∧ (∀ x, x ∉ dsts s → rdReg r x = rdReg u x) ∧
  (∀ i : Nat, a[i]?.map (·.byteLen) = b[i]?.map (·.byteLen))

-- An instruction with two control successors needs only the selected edge.
def post (f g : SinterFunc) (P : Inv) (p : UInt32) (r : Words) (a : Mem) :
    SinterSlot → Prop
  | .br b o n _ => edge f g P r a ⟨b,o,n⟩
  | .brCond d b o n c k l _ => edge f g P r a (choose r d ⟨b,o,n⟩ ⟨c,k,l⟩)
  | .cmp cc w d x y =>
    P (p+1) (wrReg r d (evalCmp cc w (rdReg r x) (rdReg r y))) a
  | .call _ d .. => ∀ z a', P (p+1) (wrReg r d z) a'
  | .brTable .. | .tailCall .. | .ret .. | .trap .. => True
  | s => ∀ u b, effect s r u a b → P (p+1) u b

structure Rotation (f g : SinterFunc) (P : Inv) (p : UInt32) (r : Words) (a : Mem)
    (e : Edge) (tok d : VReg) (v : Value) : Prop where
  src : e.b.toNat < f.blocks.size
  dst : e.b.toNat < g.blocks.size
  start : f.blocks[e.b.toNat].startOp = p+1
  shifted : g.blocks[e.b.toNat].startOp = p+1+1
  slot : ∃ t, f.getSlot? (p+1).toNat = some (v.slot d t)
  jump : g.getSlot? (p+1).toNat = some (.br e.b e.off e.cnt tok)
  init : ∃ xs ys, f.getArgs e.off e.cnt = some xs ∧
    f.getArgs f.blocks[e.b.toNat].paramsOff f.blocks[e.b.toNat].paramsCnt = some ys ∧
    let r' := bindParams r ys (xs.map (rdReg r))
    v.eval r' a = v.eval r a ∧
    ∀ z, v.eval r a = some z →
      bindParams (wrReg r d z) ys (xs.map (rdReg (wrReg r d z))) = wrReg r' d z ∧
      P (p+1+1) (wrReg r' d z) a

inductive Rule (f g : SinterFunc) (P : Inv) (p : UInt32) (r : Words) (a : Mem) :
    Option SinterSlot → Option SinterSlot → Prop
  | bad : Rule f g P p r a none none
  | keep {s : SinterSlot} (ok : post f g P p r a s) : Rule f g P p r a (some s) (some s)
  | known {cc w d x y z} (val : evalCmp cc w (rdReg r x) (rdReg r y) = z)
      (ok : P (p+1) (wrReg r d z) a) :
    Rule f g P p r a (some (.cmp cc w d x y)) (some (.const64 .i64 d z))
  | taken {d : VReg} {t u e : Edge} {tok : VReg} (eq : choose r d t u = e)
      (ok : edge f g P r a e) :
    Rule f g P p r a (some (.brCond d t.b t.off t.cnt u.b u.off u.cnt tok))
      (some (.br e.b e.off e.cnt tok))
  | rotate {e : Edge} {tok d : VReg} {v : Value} (ok : Rotation f g P p r a e tok d v) :
    Rule f g P p r a (some (.br e.b e.off e.cnt tok)) (some (v.slot d tok))

structure Law (f g : SinterFunc) (P : Inv) : Prop extends Info f g where
  init : ∀ (h : 0 < f.blocks.size) (r : Words) a, r.size = f.numRegs.toNat → P f.blocks[0].startOp r a
  step : ∀ {p r a}, P p r a → Rule f g P p r a (f.getSlot? p.toNat) (g.getSlot? p.toNat)

theorem rd_other (r : Words) (d x : VReg) (z : UInt64) (ne : x ≠ d) :
    rdReg r x = rdReg (wrReg r d z) x := by
  by_cases h : d.toNat < r.size
  · change AeGraph.Strict.rd r x = AeGraph.Strict.rd (AeGraph.Strict.wr r d z) x
    rw [AeGraph.Strict.rd_wr _ _ _ _ h,ite_eq_right (Ne.symm ne)]
  · simp [wrReg,h]

theorem written (s : SinterSlot) (r : Words) (a : Mem) (d : VReg) (z : UInt64)
    (h : d ∈ dsts s) : effect s r (wrReg r d z) a a :=
  ⟨(Dce.size_wr ..).symm, fun x hx => rd_other _ _ _ _ (by rintro rfl; contradiction),fun _ => rfl⟩

theorem stored (s : SinterSlot) (r : Words) (a : Mem) (i : Nat) (v : ArenaView)
    (h : i < a.size) (len : v.byteLen = a[i].byteLen) : effect s r r a (a.set! i v) := by
  refine ⟨rfl,fun _ _ => rfl,?_⟩
  intro j
  by_cases e : i = j
  · subst j; simp [Array.set!,h,len]
  · simp [Array.set!,h,e,Ne.symm e,Array.getElem?_set]

private theorem updateBoth (s : SinterSlot) (r : Words) (a : Mem) (i : Nat)
    (v : ArenaView) (d : VReg) (z : UInt64) (h : i < a.size)
    (len : v.byteLen = a[i].byteLen) (hd : d ∈ dsts s) :
    effect s r (wrReg r d z) a (a.set! i v) :=
  ⟨(Dce.size_wr ..).symm, (written s r a d z hd).2.1, (stored s r a i v h len).2.2⟩

open Dce (atPC)

variable {m n : SinterModule} {id b : UInt16} {u w : Words} {sn : List ObserveSnap}
    {xs ys : List CallFrame}

structure Pair (m n : SinterModule) (id : UInt16) (f g : SinterFunc) (P : Inv) : Prop
    extends Law f g P where
  hm : id.toNat < m.funcs.size
  hn : id.toNat < n.funcs.size
  src : m.funcs[id.toNat] = f
  dst : n.funcs[id.toNat] = g
  low : scalar f = true

def Pairs (m n : SinterModule) := ∀ i : UInt16,
  (i.toNat ≥ m.funcs.size ∧ i.toNat ≥ n.funcs.size) ∨ ∃ f g P, Pair m n i f g P

inductive Stack (m n : SinterModule) : List CallFrame → List CallFrame → Prop
  | nil : Stack m n [] []
  | push {id b : UInt16} {f g : SinterFunc} {P : Inv} {p : UInt32} {d : VReg} {r u w : Words} {xs ys : List CallFrame} (pair : Pair m n id f g P)
      (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      (resume : ∀ z a, P p (wrReg r d z) a) (rest : Stack m n xs ys) :
    Stack m n (⟨id,b,p,d,r,u⟩::xs) (⟨id,b,p,d,r,w⟩::ys)

inductive Rel (m n : SinterModule) : ExecState → ExecState → Prop
  | mk {id b : UInt16} {f g : SinterFunc} {P : Inv} {p : UInt32} {r u w : Words} {xs ys : List CallFrame} {a : Mem} {sn : List ObserveSnap} (pair : Pair m n id f g P)
      (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      (ok : P p r a) (stk : Stack m n xs ys) :
    Rel m n (atPC id b p r u xs a sn) (atPC id b p r w ys a sn)

inductive Move (m n : SinterModule) : Option StepOutcome → Option StepOutcome → Prop
  | stuck : Move m n none none
  | next {x y} (rel : Rel m n x y) : Move m n (some (.next x)) (some (.next y))
  | ret (v a sn) : Move m n (some (.returned v a sn)) (some (.returned v a sn))
  | trap (c a sn) : Move m n (some (.trapped c a sn)) (some (.trapped c a sn))
  | left {x o} (more : Move m n (stepState m x) o) : Move m n (some (.next x)) o
  | right {y o} (more : Move m n o (stepState n y)) : Move m n o (some (.next y))

def branch (f : SinterFunc) (id : UInt16) (r u : Words) (xs : List CallFrame) (a : Mem)
    (sn : List ObserveSnap) (e : Edge) : Option StepOutcome :=
  if ht : e.b.toNat < f.blocks.size then
    let blk := f.blocks[e.b.toNat]
    match f.getArgs e.off e.cnt, f.getArgs blk.paramsOff blk.paramsCnt with
    | some rs, some ds =>
      some (.next (atPC id e.b blk.startOp (bindParams r ds (rs.map (rdReg r)))
        (bindParamsHi r.size u ds (rs.map (rdReg u))) xs a sn))
    | _, _ => none
  else none

theorem value_step (hm : id.toNat < m.funcs.size) (src : m.funcs[id.toNat] = f)
    (hb : b.toNat < f.blocks.size) (d tok : VReg) (v : Value)
    (get : f.getSlot? p.toNat = some (v.slot d tok))
    (r u : Words) (xs : List CallFrame) (a : Mem) (sn : List ObserveSnap) :
    stepState m (atPC id b p r u xs a sn) =
    match v.eval r a with
    | none => some (.trapped v.trap a sn)
    | some z => some (.next (atPC id b (p+1) (wrReg r d z)
        (match v with | .lit .. => wrRegHi r.size u d 0 | _ => u) xs a sn)) := by
  cases v <;> simp only [atPC,stepState,hm,↓reduceDIte,src,hb,get,Value.slot,Value.eval,Value.trap]
  case bin => split <;> simp_all
  case imm => unfold AeGraph.signImm; split <;> simp_all
  case len vid =>
    by_cases h : vid.toNat < a.size <;> simp [h]

theorem branch_move (pair : Pair m n id f g P) (stk : Stack m n xs ys)
    (u w : Words) (sn : List ObserveSnap) {e : Edge} (ok : edge f g P r a e) :
    Move m n (branch f id r u xs a sn e) (branch g id r w ys a sn e) := by
  by_cases h : e.b.toNat < f.blocks.size
  · have k := pair.blocks ▸ h
    obtain ⟨off,cnt⟩ := pair.params h k
    simp only [branch,h,k,↓reduceDIte,← off,← cnt,← pair.args]
    cases hr : f.getArgs e.off e.cnt <;>
      cases hd : f.getArgs f.blocks[e.b.toNat].paramsOff f.blocks[e.b.toNat].paramsCnt <;>
      try exact .stuck
    rcases ok h k _ _ hr hd with ⟨eq,hp⟩|⟨d,t,v,z,get,val,wr,eq,hp⟩
    · rw [← eq]; exact .next (.mk pair h k hp stk)
    · apply Move.left
      rw [value_step pair.hm pair.src h d t v get,val]
      simp only [wr,eq]
      exact .next (.mk pair h k hp stk)
  · have k := pair.blocks ▸ h
    simp only [branch,h,k,↓reduceDIte]; exact .stuck

theorem rotate_move (pair : Pair m n id f g P) (hf : b.toNat < f.blocks.size)
    (hg : b.toNat < g.blocks.size) (stk : Stack m n xs ys)
    (u w : Words) (sn : List ObserveSnap) {e : Edge} {d tok : VReg} {v : Value}
    (a1 : f.getSlot? p.toNat = some (.br e.b e.off e.cnt tok))
    (a2 : g.getSlot? p.toNat = some (v.slot d tok))
    (rot : Rotation f g P p r a e tok d v) :
    Move m n (stepState m (atPC id b p r u xs a sn)) (stepState n (atPC id b p r w ys a sn)) := by
  obtain ⟨t,get⟩ := rot.slot
  obtain ⟨rs,ds,ar,pr,eq,stable⟩ := rot.init
  rw [value_step pair.hn pair.dst hg d tok v a2]
  have br : stepState m (atPC id b p r u xs a sn) = branch f id r u xs a sn e := by
    simp only [stepState,atPC,pair.hm,↓reduceDIte,pair.src,hf,a1,branch]
    rfl
  rw [br]
  simp only [branch,rot.src,↓reduceDIte,ar,pr,rot.start]
  apply Move.left
  rw [value_step pair.hm pair.src rot.src d t v get,eq]
  cases ev : v.eval r a with
  | none => exact .trap ..
  | some z =>
    apply Move.right
    obtain ⟨off,cnt⟩ := pair.params rot.src rot.dst
    obtain ⟨bind,ok⟩ := stable z ev
    simp only [stepState,atPC,pair.hn,↓reduceDIte,pair.dst,hg,rot.jump,rot.dst,← off,← cnt,
      ← pair.args,ar,pr,rot.shifted,bind]
    exact .next (.mk pair rot.src rot.dst ok stk)

set_option maxHeartbeats 1400000 in
theorem transition (pairs : Pairs m n) {x y : ExecState} (rel : Rel m n x y) :
    Move m n (stepState m x) (stepState n y) := by
  cases rel with
  | @mk id b f g P p r u w xs ys a sn pair hf hg valid stk =>
    have rule := pair.step valid
    generalize h1 : f.getSlot? p.toNat = s1 at rule
    generalize h2 : g.getSlot? p.toNat = s2 at rule
    cases rule with
    | bad =>
      simp only [stepState,atPC,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,h1,h2]
      exact .stuck
    | rotate rot => exact rotate_move pair hf hg stk u w sn h1 h2 rot
    | known val ok =>
      simp only [stepState,atPC,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,h1,h2,val]
      exact .next (.mk pair hf hg ok stk)
    | @taken d t v e tok eq ok =>
      have h := branch_move pair stk u w sn ok
      rw [← eq] at h
      simp only [stepState,atPC,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,h1,h2,← eq]
      unfold choose at h ⊢
      by_cases test : (rdReg r d != 0) = true <;> simp only [test,↓reduceIte,Bool.false_eq_true,← pair.src,← pair.dst] at h ⊢ <;> exact h
    | @keep sl postok =>
      have low : scalarSlot sl = true := atOp (test := fun _ s => scalarSlot s) pair.low h1
      simp only [stepState,atPC,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,h1,h2]
      have advance {r' a' sn' u' w'} (ok : P (p+1) r' a') :
          Move m n (some (.next (atPC id b (p+1) r' u' xs a' sn')))
            (some (.next (atPC id b (p+1) r' w' ys a' sn'))) := .next (.mk pair hf hg ok stk)
      cases sl <;> simp only [post] at postok <;> dsimp only
      case cmp => exact advance postok
      case const64 | mov | select =>
        exact advance (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
      case alu | aluImm =>
        split
        · exact advance (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
        · exact .trap ..
      case wide =>
        apply advance
        apply postok
        refine ⟨by simp,?_,fun _ => rfl⟩
        intro i h
        simp [dsts] at h
        exact (rd_other _ _ _ _ h.1).trans (rd_other _ _ _ _ h.2)
      case atomicLoad64 _ _ _ vid _ _ _ | sliceLoad _ _ _ vid _ _ _ | viewLen _ vid _ =>
        by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
        · first
          | exact advance (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
          | split <;> exact advance (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
        · exact .trap ..
      case sliceStore width _ vid idx z tin disp =>
        have ne : (width == .w128) = false := by cases width <;> first | rfl | contradiction
        by_cases h : vid.toNat < a.size <;> simp only [ne,h,↓reduceDIte,Bool.false_eq_true,↓reduceIte]
        · exact advance (postok _ _ (stored _ _ _ _ _ h rfl))
        · exact .trap ..
      case atomicRmw64 _ _ _ _ vid _ _ _ _ =>
        by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
        · exact advance (postok _ _ (updateBoth _ _ _ _ _ _ _ h rfl (by simp [dsts])))
        · exact .trap ..
      case atomicCas64 d _ _ vid i x y _ off =>
        by_cases h : vid.toNat < a.size
        · simp only [h,↓reduceDIte]
          by_cases he : (a[vid.toNat].readMasked .w64 true (ArenaView.atomicIndex (rdReg r i) off) 0 == rdReg r x) = true
          · simp only [he,↓reduceIte]
            exact advance (postok _ _ (updateBoth _ _ _ _ _ _ _ h rfl (by simp [dsts])))
          · simp only [he,↓reduceIte]
            exact advance (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
        · simp only [h,↓reduceDIte]
          exact .trap ..
      case atomicOr64 _ vid _ _ | atomicStore64 _ _ vid _ _ _ _ =>
        by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
        · exact advance (postok _ _ (stored _ _ _ _ _ h rfl))
        · exact .trap ..
      case atomicFence | observePt => exact advance (postok _ _ ⟨rfl,fun _ _ => rfl,fun _ => rfl⟩)
      case brTable | fpSimd => contradiction
      case shapeGuard | shapeLoad | shapeStore => exact .stuck
      case br => exact branch_move pair stk u w sn postok
      case brCond d _ _ _ _ _ _ _ =>
        unfold choose at postok
        by_cases test : (rdReg r d != 0) = true <;> simp only [test,↓reduceIte,Bool.false_eq_true] at postok ⊢ <;>
          (have bm := branch_move pair stk u w sn postok; simp only [← pair.src,← pair.dst] at bm ⊢; exact bm)
      case trap => exact .trap ..
      case ret =>
        cases stk with
        | nil => exact .ret ..
        | push caller h k resume rest => exact .next (.mk caller h k (resume _ _) rest)
      case call ty d tok c o cnt tin | tailCall c o cnt tin =>
        rcases pairs c with ⟨bad,bad'⟩ | ⟨f',g',P',callee⟩
        · simp only [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad',↓reduceDIte]
          exact .stuck
        simp only [callee.hm,callee.hn,↓reduceDIte,callee.src,callee.dst,gt_iff_lt]
        by_cases he : 0 < f'.blocks.size
        · have he' := callee.blocks ▸ he
          obtain ⟨off,len⟩ := callee.params he he'
          simp only [he,he',↓reduceDIte,↓reduceIte,getElem!_pos f'.blocks 0 he,getElem!_pos g'.blocks 0 he',
            ← pair.args,← callee.args,← off,← len,← callee.regs,← callee.entry he he']
          cases f.getArgs o cnt <;> try exact .stuck
          cases f'.getArgs f'.blocks[0].paramsOff f'.blocks[0].paramsCnt <;> try exact .stuck
          apply Move.next
          apply Rel.mk (b := 0) callee he he'
          · apply callee.init
            simp [Dce.size_bind]
          · first | exact stk | exact .push pair hf hg postok stk
        · have he' := callee.blocks ▸ he
          simp only [he,he',↓reduceDIte,↓reduceIte]
          exact .stuck

def finish (m : SinterModule) (k : Nat) : Option StepOutcome → Option StepOutcome
  | some (.next x) => runSteps k m x
  | o => o

theorem finish_step (m : SinterModule) (x : ExecState) (k : Nat) :
    finish m k (stepState m x) = runSteps (k+1) m x := by
  rw [runSteps]
  cases stepState m x with
  | none => rfl
  | some o => cases o <;> rfl

def Both (m n : SinterModule) (k : Nat) (o : StepOutcome)
    (x y : Option StepOutcome) :=
  (∃ i ≤ k, finish m i x = some o) → (∃ j, finish n j y = some o)

theorem move_sim {o : StepOutcome} {k : Nat}
    (ih : ∀ {x y}, Rel m n x y → Both m n k o (some (.next x)) (some (.next y)) ∧
      Both n m k o (some (.next y)) (some (.next x))) {x y} (h : Move m n x y) :
    Both m n k o x y ∧ Both n m k o y x := by
  have cut (m : SinterModule) (x : ExecState)
      (h : ∃ i ≤ k, finish m i (some (.next x)) = some o) :
      ∃ i ≤ k, finish m i (stepState m x) = some o := by
    obtain ⟨i,hi,h⟩ := h
    cases i with
    | zero => contradiction
    | succ i => exact ⟨i,by omega,(finish_step ..).trans h⟩
  have push (m : SinterModule) (x : ExecState)
      (h : ∃ i, finish m i (stepState m x) = some o) :
      ∃ i, finish m i (some (.next x)) = some o := by
    obtain ⟨i,h⟩ := h
    exact ⟨i+1,(finish_step ..).symm.trans h⟩
  induction h with
  | next r => exact ih r
  | left _ t => exact ⟨fun h => t.1 (cut _ _ h),fun h => push _ _ (t.2 h)⟩
  | right _ t => exact ⟨fun h => push _ _ (t.1 h),fun h => t.2 (cut _ _ h)⟩
  | stuck | ret | trap =>
    constructor <;> rintro ⟨i,_,e⟩ <;> exact ⟨i,e⟩

theorem runs (pairs : Pairs m n) (o : StepOutcome) (k : Nat) {x y} (rel : Rel m n x y) :
    Both m n k o (some (.next x)) (some (.next y)) ∧
    Both n m k o (some (.next y)) (some (.next x)) := by
  induction k generalizing x y with
  | zero => simp [Both,finish,runSteps]
  | succ k ih =>
    have h := move_sim ih (transition pairs rel)
    constructor
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero => contradiction
      | succ i =>
        obtain ⟨j,hj⟩ := h.1 ⟨i,by omega,(finish_step ..).trans e⟩
        exact ⟨j+1,(finish_step ..).symm.trans hj⟩
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero => contradiction
      | succ i =>
        obtain ⟨j,hj⟩ := h.2 ⟨i,by omega,(finish_step ..).trans e⟩
        exact ⟨j+1,(finish_step ..).symm.trans hj⟩

theorem module_sound (pairs : Pairs m n) (eq : m.entryFunc = n.entryFunc)
    (args : List UInt64) (mem : Mem) (o : StepOutcome) :
    (∃ k, evalModule k m args mem = some o) ↔ (∃ k, evalModule k n args mem = some o) := by
  unfold evalModule
  rw [← eq]
  rcases pairs m.entryFunc with ⟨bad,bad'⟩ | ⟨f,g,P,pair⟩
  · simp [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad']
  simp only [pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst]
  by_cases hf : 0 < f.blocks.size
  · have hg := pair.blocks ▸ hf
    obtain ⟨off,cnt⟩ := pair.params hf hg
    simp only [hf,hg,↓reduceDIte,← pair.args,← off,← cnt,← pair.regs,← pair.entry hf hg]
    cases f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt with
    | none => rfl
    | some ds =>
      by_cases len : (ds.length == args.length) = true
      · simp only [len,↓reduceIte]
        have init := pair.init hf (bindParams (Array.replicate f.numRegs.toNat 0) ds args)
          mem (by simp [Dce.size_bind])
        have r := Rel.mk (b := 0) (u := #[]) (w := #[]) (sn := []) pair hf hg init .nil
        constructor
        · rintro ⟨k,hk⟩; exact (runs pairs o k r).1 ⟨k,Nat.le_refl _,hk⟩
        · rintro ⟨k,hk⟩; exact (runs pairs o k r).2 ⟨k,Nat.le_refl _,hk⟩
      · simp [len]
  · have hg := pair.blocks ▸ hf
    simp [hf,hg]

#trjitt_verify_axioms module_sound

def targets : SinterSlot → List Edge
  | .br b o n _ => [⟨b,o,n⟩]
  | .brCond _ b o n c k l _ => [⟨b,o,n⟩,⟨c,k,l⟩]
  | _ => []

def picked (r : Words) : SinterSlot → Option Edge
  | .br b o n _ => some ⟨b,o,n⟩
  | .brCond d b o n c k l _ => some (choose r d ⟨b,o,n⟩ ⟨c,k,l⟩)
  | _ => none

theorem picked_mem {e : Edge} (h : picked r s = some e) : e ∈ targets s := by
  cases s <;> simp only [picked,targets,choose] at * <;> try contradiction
  · cases h; simp
  · split at h <;> cases h <;> simp

def isCall : SinterSlot → Bool
  | .call .. => true
  | _ => false

theorem ordinary (s : SinterSlot)
    (jumps : ∀ e, picked r s = some e → edge f g P r a e)
    (more : s.isTerminator = false → ∀ u b, effect s r u a b → P (p+1) u b)
    (call : isCall s = true → ∀ d z b, d ∈ dsts s → P (p+1) (wrReg r d z) b) :
    post f g P p r a s := by
  cases s <;> simp only [post] <;> first
    | exact more rfl
    | exact jumps _ rfl
    | trivial
    | exact more rfl _ _ (written _ _ _ _ _ (by simp [dsts]))
    | exact fun _ _ => call rfl _ _ _ (by simp [dsts])

def correct (f g : SinterFunc) := ∃ P, Law f g P

theorem unchanged (f : SinterFunc) : correct f f := by
  refine ⟨fun _ _ _ => True,⟨⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => rfl⟩,
    fun _ _ _ _ => trivial,?_⟩⟩
  intro p r a _
  cases f.getSlot? p.toNat with
  | none => exact .bad
  | some s =>
    exact .keep (ordinary s (fun _ _ _ _ _ _ _ _ => .same rfl trivial)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial))

theorem bind_read (r : Words) (ds : List VReg) (vs : List UInt64) (x : VReg)
    (hx : x ∉ ds) : rdReg (bindParams r ds vs) x = rdReg r x := by
  induction ds generalizing r vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons,not_or] at hx
      exact (ih (wrReg r d v) vs hx.2).trans (rd_other _ _ _ _ hx.1).symm

theorem rd_set {d : VReg} (h : d.toNat < r.size) (z : UInt64) :
    rdReg (wrReg r d z) d = z := by
  change AeGraph.Strict.rd (AeGraph.Strict.wr r d z) d = z
  rw [AeGraph.Strict.rd_wr _ _ _ _ h,ite_eq_left rfl]

def avoids (ds : List VReg) (xs : List VReg) : Bool := xs.all fun x => !ds.contains x

theorem avoids_ok {ds xs : List VReg} (h : avoids ds xs = true) :
    ∀ x ∈ xs, x ∉ ds := by simpa [avoids] using h

#trjitt_verify_axioms atOp
#trjitt_verify_axioms rd_other
#trjitt_verify_axioms written
#trjitt_verify_axioms stored
#trjitt_verify_axioms value_step
#trjitt_verify_axioms branch_move
#trjitt_verify_axioms rotate_move
#trjitt_verify_axioms transition
#trjitt_verify_axioms finish_step
#trjitt_verify_axioms move_sim
#trjitt_verify_axioms runs
#trjitt_verify_axioms picked_mem
#trjitt_verify_axioms ordinary
#trjitt_verify_axioms unchanged
#trjitt_verify_axioms bind_read
#trjitt_verify_axioms rd_set
#trjitt_verify_axioms avoids_ok

end Sinter.Opt.LoopOpt
