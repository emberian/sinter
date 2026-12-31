/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLower

/-! Strip a runtime prefix before optimization and native replay. The producer
    only needs direct call edges. The validator checks the actual resulting
    slabs in the opposite direction, including every retained call target. -/

set_option autoImplicit false
namespace Sinter.Opt
open Sinter.Ir

structure RuntimeSlice where
  ir : SinterModule
  rtCount : Nat
  oldIds : Array UInt16
  newIds : Array UInt16

namespace RuntimeSlice

/-- Missing indices map outside every supported module, including when a
    malformed slot attempts to call past the end of the compact table. -/
def original (p : RuntimeSlice) (i : UInt16) : UInt16 :=
  p.oldIds[i.toNat]?.getD 65535

def relocate? (p : RuntimeSlice) (i : Nat) : Option Nat := do
  let j ← p.newIds[i]?
  if j.toNat < p.ir.funcs.size ∧ (p.original j).toNat = i then some j.toNat else none

def rename (ρ : UInt16 → UInt16) : SinterSlot → SinterSlot
  | .call t d k c a n w => .call t d k (ρ c) a n w
  | .tailCall c a n w => .tailCall (ρ c) a n w
  | other => other

private def checkRow (ρ : UInt16 → UInt16) (f g : SinterFunc) : Bool :=
  Dce.exactFuncEq {f with decoded := .raw, opsSlab := .empty} {g with decoded := .raw, opsSlab := .empty} &&
    match f.decodeAllSlots, g.decodeAllSlots with
    | some xs, some ys => decide (xs = ys.map (rename ρ))
    | _, _ =>
      (List.range g.numOps.toNat).all fun i =>
        decide (f.getSlot? i = (g.getSlot? i).map (rename ρ))

private def checkWith (all : List Nat → (Nat → Bool) → Bool)
    (src : SinterModule) (p : RuntimeSlice) : Bool :=
  src.funcs.size ≤ 65535 && p.oldIds.size == p.ir.funcs.size &&
  p.original p.ir.entryFunc == src.entryFunc &&
  all (List.range p.ir.funcs.size) fun i =>
    if hg : i < p.ir.funcs.size then
      let j := (p.original i.toUInt16).toNat
      if hf : j < src.funcs.size then
        checkRow p.original src.funcs[j] p.ir.funcs[i]
      else false
    else false

def check := checkWith List.all

/-- All fields read by the evaluator agree after renaming the direct
call operands. The target may have a different native layout. -/
structure Row (ρ : UInt16 → UInt16) (f g : SinterFunc) : Prop where
  regs : f.numRegs = g.numRegs
  blocks : f.blocks = g.blocks
  args : f.getArgs = g.getArgs
  table : f.getTable = g.getTable
  slots : ∀ i, f.getSlot? i = (g.getSlot? i).map (rename ρ)

private theorem row {ρ : UInt16 → UInt16} {f g : SinterFunc}
    (ok : checkRow ρ f g = true) : Row ρ f g := by
  obtain ⟨same,all⟩ := Bool.and_eq_true_iff.mp ok
  have eq := Dce.exactFuncEq_eq same
  have numRegsEq := congrArg SinterFunc.numRegs eq
  have numOpsEq := congrArg SinterFunc.numOps eq
  have blocksEq := congrArg SinterFunc.blocks eq
  have getArgsEq := congrArg SinterFunc.getArgs eq
  have getTableEq := congrArg SinterFunc.getTable eq
  refine ⟨numRegsEq, blocksEq, getArgsEq, getTableEq, ?_⟩
  split at all
  next xs ys hx hy =>
    intro i
    rw [SinterFunc.getSlot?_eq_getElem? hx, SinterFunc.getSlot?_eq_getElem? hy,
        of_decide_eq_true all, List.getElem?_map]
  all_goals
    intro i
    by_cases hi : i < g.numOps.toNat
    · exact of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    · have len : f.numOps = g.numOps := numOpsEq
      simp [SinterFunc.getSlot?, len, hi]

variable {m : SinterModule} {p : RuntimeSlice}

/-- A table may grow or be reordered. Send missing operands to missing
slots too, so malformed lookups cannot turn into successful calls.
No injectivity is needed for rows with identical behavior. -/
def Embedding (ρ : UInt16 → UInt16) (src dst : SinterModule) : Prop :=
  ∀ i : UInt16,
    (¬ (ρ i).toNat < dst.funcs.size) ∧ (¬ i.toNat < src.funcs.size) ∨
    ∃ (hf : (ρ i).toNat < dst.funcs.size) (hg : i.toNat < src.funcs.size),
      Row ρ dst.funcs[(ρ i).toNat] src.funcs[i.toNat]

theorem embedding (ok : check m p = true) : Embedding p.original p.ir m := by
  intro i
  simp only [check, checkWith, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sz,len⟩,_⟩,all⟩ := ok
  by_cases hg : i.toNat < p.ir.funcs.size
  · have h := List.all_eq_true.mp all i.toNat (List.mem_range.mpr hg)
    simp only [hg, ↓reduceDIte, UInt16.ofNat_toNat] at h
    split at h
    · exact .inr ⟨_,hg,row h⟩
    · contradiction
  · refine .inl ⟨?_,hg⟩
    have h : p.oldIds.size ≤ i.toNat := len ▸ Nat.le_of_not_gt hg
    simp only [original,Array.getElem?_eq_none h,Option.getD_none]
    exact Nat.not_lt_of_ge sz

/-! Relocation of calls does not change CFG edges, definitions, or
    observation points. Only the two call typing rules consult the table.
    Transport their bounds and signatures through the inverse index. -/
namespace Typing

private abbrev Slots := List SinterSlot
private abbrev Slices := Array Slots
variable {ρ : UInt16 → UInt16} {f g : SinterFunc} {a b : Array SinterFunc}

private structure Header (f g : SinterFunc) : Prop where
  blocks : f.blocks = g.blocks
  ops : f.numOps = g.numOps
  regs : f.numRegs = g.numRegs
  types : f.regTypes = g.regTypes
  arity : f.arity = g.arity
  ret : f.retTy = g.retTy
  ext : f.opExt = g.opExt
  args : f.getArgs = g.getArgs
  table : f.getTable = g.getTable

private theorem header (h : checkRow ρ f g = true) : Header f g := by
  have e := Dce.exactFuncEq_eq (Bool.and_eq_true_iff.mp h).1
  have x0 := congrArg SinterFunc.blocks e
  have x1 := congrArg SinterFunc.numOps e
  have x2 := congrArg SinterFunc.numRegs e
  have x3 := congrArg SinterFunc.regTypes e
  have x4 := congrArg SinterFunc.arity e
  have x5 := congrArg SinterFunc.retTy e
  have x6 := congrArg SinterFunc.opExt e
  have x7 := congrArg SinterFunc.getArgs e
  have x8 := congrArg SinterFunc.getTable e
  exact ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8⟩

private theorem Header.edges (h : Header f g) : f.tableEdges = g.tableEdges := by
  funext o n d
  simp only [SinterFunc.tableEdges,h.table]

private theorem Header.reg (h : Header f g) : regTy? f = regTy? g := by
  funext r
  simp only [regTy?,h.types]

private def back (ρ : UInt16 → UInt16) (ys : Slices) := ys.map (List.map (rename ρ))

private theorem back_at (ρ : UInt16 → UInt16) (ys : Slices) (i : Nat) :
    (back ρ ys)[i]! = ys[i]!.map (rename ρ) := by
  simp only [back,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases ys[i]? <;> rfl

private theorem slices (h : Header f g) {ss : Slots} (df : f.decodeAllSlots = some (ss.map (rename ρ)))
    (dg : g.decodeAllSlots = some ss) : f.blockSlices = g.blockSlices.map (back ρ) := by
  rw [← SinterFunc.blockSlices_eq_windows]
  simp only [SinterFunc.blockSlicesList,SinterFunc.slicesList,df,dg,h.blocks,h.ops]
  have aux (xs : List Nat) (s t : Slices → Nat → Option Slices)
      (ok : ∀ v i, s (back ρ v) i = (t v i).map (back ρ)) (v : Slices) :
      xs.foldlM s (back ρ v) = (xs.foldlM t v).map (back ρ) := by
    induction xs generalizing v with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldlM_cons,List.foldlM_cons,ok]
      cases t v i <;> simp [ih]
  have emp : back ρ Array.empty = Array.empty := by apply Array.ext'; simp [back]; rfl
  conv => lhs; arg 2; rw [← emp]
  refine aux _ _ _ ?_ Array.empty
  intro v i
  simp only [← List.map_drop,← List.map_take,List.length_map]
  split <;> try rfl
  split <;> simp [back]

private theorem pred (h : Header f g) (ρ : UInt16 → UInt16) (ys : Slices) (n : Nat) :
    blockPredsFromSlices f n (back ρ ys) = blockPredsFromSlices g n ys := by
  unfold blockPredsFromSlices
  congr 1
  funext ps i
  rw [back_at,List.getLast?_map,h.edges]
  cases ys[i]!.getLast? with
  | none => rfl
  | some t => cases t <;> rfl

private theorem localDefs (h : Header f g) (ρ : UInt16 → UInt16) (xs : Slots) (blk : SinterBlock) :
    blockLocalNonTokDefsSlice f blk (xs.map (rename ρ)) = blockLocalNonTokDefsSlice g blk xs := by
  simp only [blockLocalNonTokDefsSlice,h.args,List.length_map,← List.map_take]
  split <;> try rfl
  rw [List.foldlM_map]
  congr 1
  funext ds s
  cases s <;> rfl

private theorem tokens (ρ : UInt16 → UInt16) (xs : Slots) (ds : List VReg) :
    addBlockTokAndGuardDefsSlice (xs.map (rename ρ)) ds = addBlockTokAndGuardDefsSlice xs ds := by
  simp only [addBlockTokAndGuardDefsSlice,List.length_map,← List.map_take,List.foldlM_map]
  congr 1
  funext ds s
  cases s <;> rfl

private theorem dom (h : Header f g) (ρ : UInt16 → UInt16) (ys : Slices) :
    computeDomDefsFromSlices f (back ρ ys) = computeDomDefsFromSlices g ys := by
  have size : (back ρ ys).size = ys.size := by simp [back]
  simp only [computeDomDefsFromSlices,h.blocks,size,back_at,localDefs h,tokens,pred h]

private theorem obs (ρ : UInt16 → UInt16) (ss : Slots) :
    sliceHasObservePt (ss.map (rename ρ)) = sliceHasObservePt ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    unfold sliceHasObservePt at *
    cases s <;> simp only [List.map_cons,List.any_cons,ih] <;> rfl

private theorem observed (h : Header f g) (ρ : UInt16 → UInt16) (ys : Slices) :
    checkObserveBoundedSlices f (back ρ ys) = checkObserveBoundedSlices g ys := by
  have size : (back ρ ys).size = ys.size := by simp [back]
  simp only [checkObserveBoundedSlices,h.blocks,size,back_at,List.length_map,List.getLast?_map,obs,h.edges]
  congr 2
  funext i
  cases ys[i]!.getLast? with
  | none => rfl
  | some t => cases t <;> rfl




private def Calls (ρ : UInt16 → UInt16) (a b : Array SinterFunc) : Prop :=
  ∀ i (hi : (ρ i).toNat < a.size), ∃ hj : i.toNat < b.size,
    a[(ρ i).toNat].arity = b[i.toNat].arity ∧ a[(ρ i).toNat].retTy = b[i.toNat].retTy

set_option maxHeartbeats 2500000 in
private theorem ops (h : Header f g) (c : Calls ρ a b) (ss : Slots)
    (k : VReg) (ds : List VReg) (gs : List GuardFact) (v)
    (ok : checkBlockOps a f (ss.map (rename ρ)) k ds gs = some v) :
    checkBlockOps b g ss k ds gs = some v := by
  induction ss generalizing k ds gs with
  | nil => exact ok
  | cons s ss ih =>
    have non : isDefinedNonTok f = isDefinedNonTok g := by
      funext xs r; simp only [isDefinedNonTok,h.reg]
    have ty : isDefinedTy f = isDefinedTy g := by
      funext xs r t; simp only [isDefinedTy,h.reg]
    have defn : checkDefineNonTok f = checkDefineNonTok g := by
      funext xs r t; simp only [checkDefineNonTok,h.reg]
    have tok : checkDefineFreshTok f = checkDefineFreshTok g := by
      funext xs r; simp only [checkDefineFreshTok,h.reg]
    cases s <;> simp only [List.map_cons,rename,checkBlockOps,SinterSlot.isTerminator,
      Bool.false_eq_true,↓reduceIte,non,ty,defn,tok,h.reg,h.args,bind,Option.bind] at ok ⊢ <;> try contradiction
    case' call _ _ _ i _ _ _ =>
      split at ok <;> try contradiction
      rename_i valid
      obtain ⟨hj,ar,ret⟩ := c i valid
      simp only [hj,↓reduceDIte,ar,ret] at ok ⊢
    all_goals
      repeat' first | contradiction | split at ok | simp only at ok
      simp (disch := assumption) only [*,↓reduceIte]
    all_goals
      split <;> simp_all only [Bool.false_eq_true] <;> grind



private theorem block (h : Header f g) (c : Calls ρ a b) (ss : Slots)
    (i : Nat) (blk : SinterBlock) (ds : List VReg)
    (ok : checkBlockWfSlice a f i blk (ss.map (rename ρ)) ds = true) :
    checkBlockWfSlice b g i blk ss ds = true := by
  have jump : checkJumpEdge f = checkJumpEdge g := by
    funext ds t o n
    simp only [checkJumpEdge,h.blocks,h.args,isDefinedNonTok,h.reg]
  have table : f.validTable = g.validTable := by
    funext o n d
    simp only [SinterFunc.validTable,h.table,h.blocks]
  simp only [checkBlockWfSlice,h.ops,h.arity,h.ret,h.args,h.reg,List.length_map,List.getLast?_map,
    ← List.map_take,jump,table,isDefinedNonTok,isDefinedTy] at ok ⊢
  cases he : ss.getLast? with
  | none => rw [he] at ok; exact ok
  | some t =>
    rw [he] at ok
    simp only [Option.map_some] at ok
    have term : (rename ρ t).isTerminator = t.isTerminator := by cases t <;> rfl
    rw [term] at ok
    iterate 9 (split at ok <;> try contradiction)
    all_goals
      rename_i _ tok defs gs pass
      have hx := ops h c _ _ _ _ _ pass
      simp only [*,Bool.false_eq_true,↓reduceIte]
      cases t <;> simp only [rename] at ok <;> first | exact ok | rfl | contradiction | skip
      have non : isDefinedNonTok f = isDefinedNonTok g := by
        funext xs r; simp only [isDefinedNonTok,h.reg]
      split at ok <;> try contradiction
      rename_i valid
      obtain ⟨hj,ar,ret⟩ := c _ valid
      simpa only [hj,↓reduceDIte,ar,ret,non] using ok



private theorem transport (c : Calls ρ a b) (r : checkRow ρ f g = true)
    (live : g.blockSlices.all (Liveness.valid g) = true)
    (dg : g.decodeAllSlots.isSome = true) (ok : checkFuncWf a f = true) :
    checkFuncWf b g = true := by
  obtain ⟨ss,hg⟩ := Option.isSome_iff_exists.mp dg
  have h := header r
  have df : f.decodeAllSlots = some (ss.map (rename ρ)) := by
    obtain ⟨_,eq⟩ := Bool.and_eq_true_iff.mp r
    cases hf : f.decodeAllSlots with
    | none =>
      simp only [checkFuncWf,checkFuncSlices,← SinterFunc.blockSlices_eq_windows,
        SinterFunc.blockSlicesList,SinterFunc.slicesList,hf,Bool.and_false] at ok
      contradiction
    | some xs =>
      simp only [hf,hg,decide_eq_true_eq] at eq
      rw [eq]
  have bytes : g.opsSlab.size = 16 * g.numOps.toNat := by
    have len := SinterFunc.decoded_length _ _ _ (g.decode_spec.symm.trans hg)
    rw [Array.length_toList] at len
    exact len
  simp only [checkFuncWf,checkFuncSlices,h.blocks,h.ops,h.regs,h.types,h.ext,
    slices h df hg,Bool.and_eq_true] at ok ⊢
  refine ⟨⟨ok.1.1,beq_iff_eq.mpr bytes⟩,?_⟩
  cases hs : g.blockSlices with
  | none => simp [hs] at ok
  | some ys =>
    have pass := ok.2
    simp only [hs,Option.map_some,observed h,dom h,Bool.and_eq_true,back_at] at pass
    rw [Bool.and_eq_true]
    simp only [hs, Option.all_some] at live
    refine ⟨Bool.and_eq_true_iff.mpr ⟨pass.1.1,live⟩,?_⟩
    have all := pass.2
    split at all <;> try contradiction
    rename_i ds he
    exact List.all_eq_true.mpr fun i hi => block h c _ _ _ _ (List.all_eq_true.mp all i hi)

end Typing

/-- Check relocated liveness and the partition of the relocation table. A call into the
    original runtime must still point inside the retained prefix. -/
def partitioned (p : RuntimeSlice) (n : Nat) : Bool :=
  (p.ir.funcs.toList.take p.rtCount).all (fun g => g.blockSlices.all (Liveness.valid g)) &&
  p.rtCount ≤ p.ir.funcs.size && p.ir.funcs.size ≤ 65535 && n ≤ 65535 &&
  (List.range p.ir.funcs.size).all fun i =>
    decide (i < p.rtCount ↔ (p.original i.toUInt16).toNat < n)

/-- A linker witness and the original library proof suffice for every
    runtime row. The suffix is free to change its implementation. -/
theorem prefix_wf {rt : Array SinterFunc} {dst : SinterModule}
    (src : ∀ i (hi : i < rt.size) (hj : i < m.funcs.size), m.funcs[i] = rt[i])
    (wf : rt.toList.all (checkFuncWf rt) = true)
    (link : check m p = true) (part : p.partitioned rt.size = true)
    (size : p.ir.funcs.size = dst.funcs.size)
    (same : ∀ i (hi : i < p.ir.funcs.size) (hj : i < dst.funcs.size), i < p.rtCount →
      dst.funcs[i] = p.ir.funcs[i])
    (decoded : ∀ i (hi : i < dst.funcs.size), i < p.rtCount → dst.funcs[i].decodeAllSlots.isSome = true) :
    (dst.funcs.toList.take p.rtCount).all (checkFuncWf dst.funcs) = true := by
  simp only [check,checkWith,Bool.and_eq_true,beq_iff_eq] at link
  simp only [partitioned,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at part
  obtain ⟨⟨⟨⟨live,_⟩,small⟩,bound⟩,index⟩ := part
  have row (i : Nat) (hi : i < p.ir.funcs.size) (hj : i < dst.funcs.size) (h : i < p.rtCount)
      (old : (p.original i.toUInt16).toNat < rt.size) :
      checkRow p.original rt[(p.original i.toUInt16).toNat] dst.funcs[i] = true := by
    rw [same i hi hj h]
    have r := List.all_eq_true.mp link.2 i (List.mem_range.mpr hi)
    simp only [hi,↓reduceDIte] at r
    split at r <;> try contradiction
    rename_i h'
    rwa [src _ old h'] at r
  have calls : Typing.Calls p.original rt dst.funcs := by
    intro i hi
    have h : i.toNat < p.ir.funcs.size := by
      by_cases he : i.toNat < p.ir.funcs.size
      · exact he
      · have le : p.oldIds.size ≤ i.toNat := link.1.1.2 ▸ Nat.le_of_not_lt he
        simp only [original,Array.getElem?_eq_none le,Option.getD_none] at hi
        exact False.elim (Nat.not_lt_of_ge bound hi)
    have hj : i.toNat < dst.funcs.size := size ▸ h
    have inside := (index _ (List.mem_range.mpr h)).mpr (by simpa using hi)
    have r := row _ h hj inside (by simpa using hi)
    simp only [UInt16.ofNat_toNat] at r
    exact ⟨hj,(Typing.header r).arity,(Typing.header r).ret⟩
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hg
  simp only [List.length_take,Array.length_toList] at hi
  have hd : i < dst.funcs.size := by omega
  have hp : i < p.ir.funcs.size := by omega
  have h : i < p.rtCount := by omega
  rw [List.getElem_take,Array.getElem_toList] at eq
  subst g
  have old := (index i (List.mem_range.mpr hp)).mp h
  have lv : dst.funcs[i].blockSlices.all (Liveness.valid dst.funcs[i]) = true := by
    rw [same i hp hd h]
    apply live
    have l : i < (p.ir.funcs.toList.take p.rtCount).length := by simp; omega
    simpa using List.getElem_mem (l := p.ir.funcs.toList.take p.rtCount) l
  exact Typing.transport calls (row i hp hd h old) lv (decoded i hd h) (List.all_eq_true.mp wf _ (by simp))

namespace Embedding

def snap (ρ : UInt16 → UInt16) (s : ObserveSnap) : ObserveSnap :=
  {s with funcId := ρ s.funcId}

def frame (ρ : UInt16 → UInt16) (f : CallFrame) : CallFrame :=
  {f with callerFunc := ρ f.callerFunc}

def state (ρ : UInt16 → UInt16) (s : ExecState) : ExecState :=
  {s with
    funcId := ρ s.funcId, frames := s.frames.map (frame ρ),
    snaps := s.snaps.map (snap ρ)}

def outcome (ρ : UInt16 → UInt16) : StepOutcome → StepOutcome
  | .next s => .next (state ρ s)
  | .returned v a xs => .returned v a (xs.map (snap ρ))
  | .trapped c a xs => .trapped c a (xs.map (snap ρ))

variable {ρ : UInt16 → UInt16} {src : SinterModule}

set_option maxHeartbeats 1800000 in
theorem step (ok : Embedding ρ src m) (s : ExecState) :
    stepState m (state ρ s) = (stepState src s).map (outcome ρ) := by
  rcases ok s.funcId with ⟨hf,hg⟩ | ⟨hf,hg,r⟩
  · simp only [stepState, stepWith,state,hf,hg,↓reduceDIte,Option.map_none]
  unfold state
  simp only [stepState, stepWith,hf,hg,↓reduceDIte]
  rw [r.slots, r.args, r.table]
  rw [r.blocks]
  split
  · cases hs : src.funcs[s.funcId.toNat].getSlot? s.pc.toNat with
    | none => rfl
    | some op =>
      cases op <;> simp only [Option.map_some,rename]
      case call _ _ _ c _ _ _ | tailCall c _ _ _ =>
        rcases ok c with ⟨bad,bad'⟩ | ⟨a,b,t⟩
        · simp only [bad,bad',↓reduceDIte,Option.map_none]
        · simp only [a,b,↓reduceDIte,t.regs,t.args]
          rw [t.blocks]
          repeat' first | rfl | (split <;> try simp only [*]) | contradiction
      case ret => cases s.frames <;> rfl
      case observePt => simp [outcome,state,snap]
      all_goals repeat' first | rfl | (split <;> try simp only [*]) | contradiction
  · rfl

theorem run (ok : Embedding ρ src m) (fuel : Nat) (s : ExecState) :
    runSteps fuel m (state ρ s) = (runSteps fuel src s).map (outcome ρ) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [runSteps,runSteps,step ok]
    cases stepState src s with
    | none => rfl
    | some x => cases x <;> first | rfl | exact ih _

theorem eval (ok : Embedding ρ src m) (entry : ρ src.entryFunc = m.entryFunc)
    (fuel : Nat) (args : List UInt64) (a : Array ArenaView) :
    evalModule fuel m args a = (evalModule fuel src args a).map (outcome ρ) := by
  unfold evalModule
  rw [← entry]
  rcases ok src.entryFunc with ⟨hf,hg⟩ | ⟨hf,hg,r⟩
  · simp only [hf,hg,↓reduceDIte,Option.map_none]
  simp only [hf,hg,↓reduceDIte]
  rw [r.blocks,r.regs,r.args]
  split
  · rename_i h
    cases src.funcs[src.entryFunc.toNat].getArgs (src.funcs[src.entryFunc.toNat].blocks[0]'h).paramsOff
        (src.funcs[src.entryFunc.toNat].blocks[0]'h).paramsCnt with
    | none => rfl
    | some xs =>
      dsimp only
      split
      · exact run ok fuel {
          funcId := src.entryFunc, blkId := 0, pc := _, regs := _, frames := [], arenas := a, snaps := []}
      · rfl
  · rfl

theorem export_eval (ok : Embedding ρ src m) (i : UInt16)
    (fuel : Nat) (args : List UInt64) (a : Array ArenaView) :
    evalModule fuel {m with entryFunc := ρ i} args a =
      (evalModule fuel {src with entryFunc := i} args a).map (outcome ρ) :=
  eval (src := {src with entryFunc := i}) (m := {m with entryFunc := ρ i}) ok rfl fuel args a

end Embedding

def restoreSnap (p : RuntimeSlice) := Embedding.snap p.original
def restoreFrame (p : RuntimeSlice) := Embedding.frame p.original
def restoreState (p : RuntimeSlice) := Embedding.state p.original
def restore (p : RuntimeSlice) := Embedding.outcome p.original

theorem eval (ok : check m p = true) (fuel : Nat) (args : List UInt64) (a : Array ArenaView) :
    evalModule fuel m args a = (evalModule fuel p.ir args a).map p.restore :=
  (embedding ok).eval
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2) fuel args a

/-- Sites arrive in ascending PC order. Copy each intervening byte
    range once and replace just word zero of each call. Keeping the
    original suffix also preserves noncanonical instruction encodings. -/
private def patchCalls (ρ : UInt16 → UInt16) :
    List (Nat × SinterSlot) → Nat → List UInt8 → List UInt8
  | [], _, bytes => bytes
  | (pc,s) :: rest, pos, bytes =>
    let skip := 16 * pc - pos
    let word := (rename ρ s).encodeSlot.1
    bytes.take skip ++ SinterFunc.prependWord word
      (patchCalls ρ rest (16 * pc + 8) (bytes.drop (skip + 8)))

/-- The set of relocation sites depends solely on the source function. -/
def callSites (f : SinterFunc) : Option (List (Nat × SinterSlot)) := do
  let slots ← f.decodeAllSlots
  let mut sites := []
  for s in slots, pc in [:slots.length] do
    match s with
    | .call .. | .tailCall .. => sites := (pc,s) :: sites
    | _ => pure ()
  return sites

/-- A process call is emitted immediately after its selector constant.
Check the actual SSA after optimization, including tail calls. No fact
survives a block boundary. Unknown selectors require the full port. -/
def processSelectors (m : SinterModule) (port : Nat) (argv : Bool) : Option UInt64 := do
  let mut mask : UInt64 := if argv then (1 : UInt64) <<< 8 else 0
  for f in m.funcs do
    let mut prev : Option (VReg × UInt64) := none
    for slot in ← f.decodeAllSlots do
      match slot with
      | .call _ _ _ c off cnt _ | .tailCall c off cnt _ =>
        if c.toNat == port then
          -- In well-formed SSA the last slot of a block is a terminator,
          -- so a preceding const64 necessarily belongs to this block.
          let some (r,v) := prev | none
          let arg :: _ ← f.getArgs off cnt | none
          guard (r == arg && v < 64)
          mask := mask ||| (1 <<< v)
      | _ => pure ()
      prev := match slot with
        | .const64 .i64 r v => some (r,v)
        | _ => none
  return mask

/-- Seed all user procedures, including externally visible helpers and
    closure dispatchers. Only walk runtime bodies reached by a direct call
    or explicitly required by a host/launcher. Mark on enqueue so recursive
    SCCs are processed once. Keep the original relative order in both slices. -/
private def propose (rtCount : Nat) (roots : List Nat) (src : SinterModule)
    (sitesFor : Nat → SinterFunc → Option (List (Nat × SinterSlot)) := fun _ => callSites)
    (gather : (UInt16 → SinterFunc) → List UInt16 → List SinterFunc := List.map) :
    Option RuntimeSlice := do
  let size := src.funcs.size
  guard (size ≤ 65535 && rtCount ≤ size && src.entryFunc.toNat < size)
  let mut live := Array.replicate size false
  let mut todo := Array.emptyWithCapacity size
  for i in src.entryFunc.toNat :: roots do
    guard (i < size)
    unless live[i]! do
      live := live.set! i true
      todo := todo.push i
  for i in [rtCount:size] do
    unless live[i]! do
      live := live.set! i true
      todo := todo.push i
  let mut calls : Array (List (Nat × SinterSlot)) := Array.replicate size []
  for cursor in [:size] do
    if cursor >= todo.size then break
    let i := todo[cursor]!
    let sites ← sitesFor i src.funcs[i]!
    for (_,s) in sites do
      match s with
      | .call _ _ _ c .. | .tailCall c .. =>
        let j := c.toNat
        guard (j < size)
        unless live[j]! do
          live := live.set! j true
          todo := todo.push j
      | _ => none
    calls := calls.set! i sites
  let mut newIds := Array.replicate size (65535 : UInt16)
  let mut oldIds := Array.emptyWithCapacity todo.size
  let mut kept := 0
  for i in [:size] do
    if live[i]! then
      newIds := newIds.set! i oldIds.size.toUInt16
      oldIds := oldIds.push i.toUInt16
      if i < rtCount then kept := kept + 1
  let relocate := fun (id : UInt16) => Id.run do
    let f := src.funcs[id.toNat]!
    if calls[id.toNat]!.all (fun (_,s) => match s with
        | .call _ _ _ c .. | .tailCall c .. => newIds[c.toNat]! == c
        | _ => false) then
      return f
    -- Repack only a byte-exact canonical stream. Foreign layouts or
    -- ignored padding retain the original surgical call-site patch.
    if let some (ss, true) := f.decoded.read () then
      let g := Core.RegionLower.pack f (ss.map (rename (fun c => newIds[c.toNat]!)))
      if g.opExt.toList == f.opExt.toList then
        return g
    let bytes := patchCalls (fun c => newIds[c.toNat]!)
      (calls[id.toNat]!.reverse) 0 f.opsSlab.data.toList
    return {f with decoded := .raw, opsSlab := ⟨⟨bytes⟩⟩}
  let fs := (gather relocate oldIds.toList).toArray
  let ir := {src with funcs := fs, entryFunc := newIds[src.entryFunc.toNat]!}
  return ⟨ir,kept,oldIds,newIds⟩

/-- Trusted producer for the ordinary fast path. Require the exact runtime
    objects and their own precomputed call lists. Validate the inverse
    renaming for every user procedure. Certified linking uses check above. -/
def linkFast (runtime : Array SinterFunc)
    (sites : Array (Thunk (Option (List (Nat × SinterSlot)))))
    (roots : List Nat) (src : SinterModule) : Option RuntimeSlice := do
  let p ← propose runtime.size roots src fun i f => do
    if i ≥ runtime.size then return ← callSites f
    guard (Dce.exactFuncEq f (← runtime[i]?))
    (← sites[i]?).get
  guard (p.original p.ir.entryFunc == src.entryFunc)
  for i in [p.rtCount:p.ir.funcs.size] do
    let j := (p.original i.toUInt16).toNat
    guard (checkRow p.original (← src.funcs[j]?) (← p.ir.funcs[i]?))
  return p

end RuntimeSlice

def pruneUnreachableRuntime (rtCount : Nat) (roots : List Nat) (src : SinterModule) :
    Option RuntimeSlice :=
  (RuntimeSlice.propose rtCount roots src).filter (RuntimeSlice.check src)

/-- After reachability fixes the inverse map, both call relocation and
validation are independent per procedure. Use the same ordered map for
both. The CLI proves its schedule equal to List.map. -/
def pruneWith (map : {α β : Type} → (α → β) → List α → List β)
    (rtCount : Nat) (roots : List Nat) (src : SinterModule) : Option RuntimeSlice :=
  (RuntimeSlice.propose rtCount roots src (gather := map)).filter
    (RuntimeSlice.checkWith (fun xs f => (map f xs).all id) src)

theorem pruneWith_eq (rtCount : Nat) (roots : List Nat) (src : SinterModule) :
    pruneWith (@List.map) rtCount roots src = pruneUnreachableRuntime rtCount roots src := by
  have eq : (fun (xs : List Nat) (f : Nat → Bool) => (xs.map f).all id) = List.all := by
    funext xs f
    simp [List.all_map,Function.comp_def]
  unfold pruneWith pruneUnreachableRuntime RuntimeSlice.check
  rw [eq]

/-- Exact for every fuel, including failure, traps, memory and the entire
    observation history. Translate compact snapshot IDs back to source IDs. -/
theorem pruneReachableFuncs_eval_sound {rtCount : Nat} {roots : List Nat}
    {src : SinterModule} {p : RuntimeSlice}
    (h : pruneUnreachableRuntime rtCount roots src = some p)
    (fuel : Nat) (args : List UInt64) (a : Array ArenaView) :
    evalModule fuel src args a = (evalModule fuel p.ir args a).map p.restore :=
  RuntimeSlice.eval (Option.filter_eq_some_iff.mp h).2 fuel args a

/-- The same guarantee applies when the host starts at another export.
    `relocate?` checks the inverse lookup before exposing any symbol. -/
theorem pruneReachableFuncs_export_eval_sound {rtCount : Nat} {roots : List Nat}
    {src : SinterModule} {p : RuntimeSlice} {i j : Nat}
    (h : pruneUnreachableRuntime rtCount roots src = some p) (e : p.relocate? i = some j)
    (fuel : Nat) (args : List UInt64) (a : Array ArenaView) :
    evalModule fuel {src with entryFunc := i.toUInt16} args a =
      (evalModule fuel {p.ir with entryFunc := j.toUInt16} args a).map p.restore := by
  have check := (Option.filter_eq_some_iff.mp h).2
  have eq : p.original j.toUInt16 = i.toUInt16 := by
    unfold RuntimeSlice.relocate? at e
    cases hh : p.newIds[i]? with
    | none => rw [hh] at e; contradiction
    | some k =>
      rw [hh] at e
      by_cases h' : k.toNat < p.ir.funcs.size ∧ (p.original k).toNat = i
      · simp [h'.1,h'.2] at e
        simp only [← e,← h'.2, UInt16.ofNat_toNat]
      · simp [h'] at e
  let q := {p with ir := {p.ir with entryFunc := j.toUInt16}}
  have recheck : RuntimeSlice.check {src with entryFunc := i.toUInt16} q = true := by
    simp only [RuntimeSlice.check,RuntimeSlice.checkWith,Bool.and_eq_true] at check ⊢
    exact ⟨⟨check.1.1, beq_iff_eq.mpr eq⟩,check.2⟩
  exact RuntimeSlice.eval recheck fuel args a

end Sinter.Opt
