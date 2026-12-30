/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.SsaDce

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

def check (src : SinterModule) (p : RuntimeSlice) : Bool :=
  src.funcs.size ≤ 65535 && p.oldIds.size == p.ir.funcs.size &&
  p.original p.ir.entryFunc == src.entryFunc &&
  (List.range p.ir.funcs.size).all fun i =>
    if hg : i < p.ir.funcs.size then
      let j := (p.original i.toUInt16).toNat
      if hf : j < src.funcs.size then
        checkRow p.original src.funcs[j] p.ir.funcs[i]
      else false
    else false

private structure Row (ρ : UInt16 → UInt16) (f g : SinterFunc) : Prop where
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

private theorem lookup (ok : check m p = true) (i : UInt16) :
    (¬ (p.original i).toNat < m.funcs.size) ∧ (¬ i.toNat < p.ir.funcs.size) ∨
    ∃ (hf : (p.original i).toNat < m.funcs.size) (hg : i.toNat < p.ir.funcs.size),
      Row p.original m.funcs[(p.original i).toNat] p.ir.funcs[i.toNat] := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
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

def restoreSnap (p : RuntimeSlice) (s : ObserveSnap) : ObserveSnap :=
  {s with funcId := p.original s.funcId}

def restoreFrame (p : RuntimeSlice) (f : CallFrame) : CallFrame :=
  {f with callerFunc := p.original f.callerFunc}

def restoreState (p : RuntimeSlice) (s : ExecState) : ExecState :=
  {s with
    funcId := p.original s.funcId, frames := s.frames.map p.restoreFrame,
    snaps := s.snaps.map p.restoreSnap}

def restore (p : RuntimeSlice) : StepOutcome → StepOutcome
  | .next s => .next (p.restoreState s)
  | .returned v a xs => .returned v a (xs.map p.restoreSnap)
  | .trapped c a xs => .trapped c a (xs.map p.restoreSnap)

set_option maxHeartbeats 1800000 in
private theorem step (ok : check m p = true) (s : ExecState) :
    stepState m (p.restoreState s) = (stepState p.ir s).map p.restore := by
  rcases lookup ok s.funcId with ⟨hf,hg⟩ | ⟨hf,hg,r⟩
  · simp only [stepState,restoreState,hf,hg,↓reduceDIte,Option.map_none]
  unfold restoreState
  simp only [stepState,hf,hg,↓reduceDIte]
  rw [r.slots, r.args, r.table]
  rw [r.blocks]
  split
  · cases hs : p.ir.funcs[s.funcId.toNat].getSlot? s.pc.toNat with
    | none => rfl
    | some op =>
      cases op <;> simp only [Option.map_some,rename]
      case call _ _ _ c _ _ _ | tailCall c _ _ _ =>
        rcases lookup ok c with ⟨bad,bad'⟩ | ⟨a,b,t⟩
        · simp only [bad,bad',↓reduceDIte,Option.map_none]
        · simp only [a,b,↓reduceDIte,t.regs,t.args]
          rw [t.blocks]
          repeat' first | rfl | (split <;> try simp only [*]) | contradiction
      case ret => cases s.frames <;> rfl
      case observePt => simp [restore,restoreState,restoreSnap]
      all_goals repeat' first | rfl | (split <;> try simp only [*]) | contradiction
  · rfl

private theorem run (ok : check m p = true) (fuel : Nat) (s : ExecState) :
    runSteps fuel m (p.restoreState s) = (runSteps fuel p.ir s).map p.restore := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [runSteps,runSteps,step ok]
    cases stepState p.ir s with
    | none => rfl
    | some x => cases x <;> first | rfl | exact ih _

theorem eval (ok : check m p = true) (fuel : Nat) (args : List UInt64) (a : Array ArenaView) :
    evalModule fuel m args a = (evalModule fuel p.ir args a).map p.restore := by
  have entry : p.original p.ir.entryFunc = m.entryFunc :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  unfold evalModule
  rw [← entry]
  rcases lookup ok p.ir.entryFunc with ⟨hf,hg⟩ | ⟨hf,hg,r⟩
  · simp only [hf,hg,↓reduceDIte,Option.map_none]
  simp only [hf,hg,↓reduceDIte]
  rw [r.blocks,r.regs,r.args]
  split
  · rename_i h
    cases p.ir.funcs[p.ir.entryFunc.toNat].getArgs (p.ir.funcs[p.ir.entryFunc.toNat].blocks[0]'h).paramsOff
        (p.ir.funcs[p.ir.entryFunc.toNat].blocks[0]'h).paramsCnt with
    | none => rfl
    | some xs =>
      dsimp only
      split
      · exact run ok fuel {
          funcId := p.ir.entryFunc, blkId := 0, pc := _, regs := _, frames := [], arenas := a, snaps := []}
      · rfl
  · rfl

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

/-- Seed all user procedures, including externally visible helpers and
    closure dispatchers. Only walk runtime bodies reached by a direct call
    or explicitly required by a host/launcher. Mark on enqueue so recursive
    SCCs are processed once. Keep the original relative order in both slices. -/
private def propose (rtCount : Nat) (roots : List Nat) (src : SinterModule)
    (sitesFor : Nat → SinterFunc → Option (List (Nat × SinterSlot)) := fun _ => callSites) :
    Option RuntimeSlice := do
  let size := src.funcs.size
  guard (size ≤ 65535 && rtCount ≤ size && src.entryFunc.toNat < size)
  let mut live := Array.replicate size false
  let mut todo := #[]
  for i in src.entryFunc.toNat :: (roots ++ (List.range size).drop rtCount) do
    guard (i < size)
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
  let mut oldIds := #[]
  let mut kept := 0
  for i in [:size] do
    if live[i]! then
      newIds := newIds.set! i oldIds.size.toUInt16
      oldIds := oldIds.push i.toUInt16
      if i < rtCount then kept := kept + 1
  let mut fs := #[]
  for id in oldIds do
    let f := src.funcs[id.toNat]!
    if calls[id.toNat]!.isEmpty then
      fs := fs.push f
      continue
    -- Repack only a byte-exact canonical stream. Foreign layouts or
    -- ignored padding retain the original surgical call-site patch.
    if let some (ss, true) := f.decoded.read () then
      let g := AeGraph.replaceOps f ⟨ss.map (rename (fun c => newIds[c.toNat]!))⟩
      if g.opExt.toList == f.opExt.toList then
        fs := fs.push g
        continue
    let bytes := patchCalls (fun c => newIds[c.toNat]!)
      (calls[id.toNat]!.reverse) 0 f.opsSlab.data.toList
    fs := fs.push {f with decoded := .raw, opsSlab := ⟨⟨bytes⟩⟩}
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
    simp only [RuntimeSlice.check,Bool.and_eq_true] at check ⊢
    exact ⟨⟨check.1.1, beq_iff_eq.mpr eq⟩,check.2⟩
  exact RuntimeSlice.eval recheck fuel args a

end Sinter.Opt
