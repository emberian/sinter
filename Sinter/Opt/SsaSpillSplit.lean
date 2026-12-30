/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RegAlloc
import Sinter.Opt.SsaSplitCheck

/-! SSA renaming for MIN evictions. The register file is observable, so
lowering reserves any extra names before the checked middle end. DCE
holes can also be used. No renaming crosses a snapshot or a block edge.
On edges the allocator uses the existing parallel block arguments. -/

set_option autoImplicit false
namespace Sinter.Opt
open Sinter.Ir Sinter.Backend

namespace Split

/-- Space for fresh SSA names is fixed at lowering time. Only procedures
with enough pressure, calls,
or block length to benefit from splitting or rematerialization need this allowance.
The arrays at both ends of the checked rewrite have identical lengths. -/
def reserve (f : SinterFunc) : SinterFunc := Id.run do
  if f.numOps < 6 then return f
  let some bodies := f.blockSlices | return f
  let mut hasCall := false
  let mut hasLong := false
  for b in List.range f.blocks.size do
    let body := bodies[b]!
    if body.length > 13 then hasLong := true
    for s in body do
      match s with
      | .call .. => hasCall := true
      | _ => pure ()
  let mut gprs := 0
  for ty in f.regTypes.toList do
    match ty with
    | .i64 | .i32 | .i16 | .i8 => gprs := gprs + 1
    | _ => pure ()
  if !hasCall && !hasLong && gprs <= 9 then return f
  let room := min (65535 - f.regTypes.size) (min 128 (2 + f.numOps.toNat / 4))
  let tys := f.regTypes ++ Array.replicate room ValTy.i64
  return { f with regTypes := tys, numRegs := tys.size.toUInt16 }

private def spare (fn : SinterFunc) (flow : TreeScan.Flow) : List VReg := Id.run do
  let mut taken := flow.used
  for b in List.range fn.blocks.size do
    for x in flow.params[b]! do taken := taken.set! x.toNat true
    for s in flow.bodies[b]! do
      for x in slotDefs s do taken := taken.set! x.toNat true
  return (List.range fn.numRegs.toNat).filterMap fun i =>
    if !taken[i]! && fn.regTypes[i]? == some .i64 then some i.toUInt16 else none

-- Arguments in the slab are common to both programs. Leave their
-- original names available as well as all outgoing live values.
private def fixed (fn : SinterFunc) : SinterSlot → List VReg
  | .brCond _ _ o n _ p k _ => (fn.getArgs o n).getD [] ++ (fn.getArgs p k).getD []
  | s@(.br ..) | s@(.tailCall ..) | s@(.call ..) | s@(.fpSimd ..) | s@(.wide ..)
  | s@(.shapeGuard ..) | s@(.shapeStore ..) | s@(.shapeLoad ..) => slotUses fn s
  | _ => []

private structure Segment where
  facts : Facts := {}
  literals : List (VReg × UInt64 × Nat) := []
  callPos : Nat := 0
  sleeping : List VReg := []

private def materialize (x : VReg) (pos : Nat) (state : Segment) (reload : Bool) :
    Option (VReg → SinterSlot) :=
  let src := state.facts.reg x
  match state.literals.lookup x with
  | some (w,start) =>
    if state.facts.lits.lookup w == some x &&
        (reload || start < state.callPos || start + 12 < pos) then
      some fun d => .const64 .i64 d w
    else none
  | none => if reload then some fun d => .mov .i64 d src else none

private def rewrite (fn : SinterFunc) (flow : TreeScan.Flow) (plan : Min.Plan)
    (free : List VReg) : SinterFunc := Id.run do
  let mut available := free
  let mut code : Array SinterSlot := #[]
  let mut blocks := #[]
  let mut locked := Array.replicate fn.numRegs.toNat (fn.blocks.size,0)
  for b in List.range fn.blocks.size do
    let start := code.size
    let body := flow.bodies[b]!
    -- A call reads its original arguments. Their local uses after the
    -- final fixed read are free to use a new name, even for a constant
    -- which was itself passed into the call.
    for (s, i) in body.zipIdx do
      for r in fixed fn s do
        if r.toNat < locked.size then locked := locked.set! r.toNat (b,i)
    for r in flow.outs[b]! do locked := locked.set! r.toNat (b,body.length)
    let mut state : Segment := {}
    for (e, i) in (plan.steps[b]!).zip (List.range body.length) do
      let pinnedAt := fun (x : VReg) =>
        let (block,last) := locked[x.toNat]!
        block == b && i <= last
      let pos := code.size + 1
      let uses := slotUses fn e.slot
      let defs := slotDefs e.slot
      -- Give the cold segment its own name before pressure peaks.
      -- A literal needs no save. Reload it from the immediate instead.
      for x in e.evict do
        if fn.regTypes[x.toNat]? != some .i64 || pinnedAt x then continue
        if !defs.contains x && !uses.contains x && !state.sleeping.contains x &&
            (state.literals.lookup x).isNone then
          if let d :: ds := available then
            code := code.push (.mov .i64 d (state.facts.reg x))
            available := ds
            state := { state with facts := state.facts.add x d }
        state := { state with sleeping := x :: state.sleeping }
      for x in uses do
        if fn.regTypes[x.toNat]? != some .i64 || pinnedAt x then continue
        let reload := e.load.contains x || state.sleeping.contains x
        if let some emit := materialize x pos state reload then
          if let d :: ds := available then
            code := code.push (emit d)
            available := ds
            let lits := match state.literals.lookup x with
              | some (w,_) => (x,w,pos) :: state.literals
              | none => state.literals
            state := { state with facts := state.facts.add x d, sleeping := state.sleeping.erase x, literals := lits }
      code := code.push (rename state.facts.reg (fun _ => none) e.slot)
      state := { state with facts := state.facts.record e.slot }
      match e.slot with
      | .const64 .i64 x w => state := { state with literals := (x,w,pos) :: state.literals }
      | .call .. => state := { state with callPos := pos }
      | _ => pure ()
    if code.size - start > 2048 then return fn
    blocks := blocks.push { fn.blocks[b]! with startOp := start.toUInt32, endOp := code.size.toUInt32 }
  if code.size == fn.numOps.toNat then return fn
  let g := SinterFunc.ofSlots fn.name fn.arity fn.retTy fn.regTypes blocks code #[]
  return { g with argsSlab := fn.argsSlab }

/-- Split a literal at a call or a long gap, directly into the immediate
    field of its consumer. This works even at maximum SSA capacity. Entry
    literals are checked on every incoming edge by the split validator. -/
def rewriteObserved (fn : SinterFunc) (bodies : Array (List SinterSlot)) : SinterFunc := Id.run do
  let mut code := #[]
  let mut changed := false
  let mut entry : List (VReg × UInt64 × Nat) := []
  for (body, b) in bodies.toList.zipIdx do
    let mut literals := entry
    let mut callPos := 0
    for sl in body do
      let pos := code.size + 1
      match sl with
      | .const64 .i64 d w =>
        literals := (d,w,pos) :: literals
        if b == 0 then entry := (d,w,0) :: entry
      | .call .. => callPos := pos
      | .alu op d x y =>
        if let some (w,start) := literals.lookup y then
          if aluOpSupportsImm op && (start == 0 || start < callPos || start + 12 < pos) && extend w.toUInt32 == w then
            code := code.push (.aluImm op d x w.toUInt32)
            changed := true
            continue
      | _ => pure ()
      code := code.push sl
  if !changed then return fn
  let g := SinterFunc.ofSlots fn.name fn.arity fn.retTy fn.regTypes fn.blocks code #[]
  return { g with argsSlab := fn.argsSlab }

end Split

def ssaSpillSplit (fn : SinterFunc) (k : Nat := 9) : SinterFunc := Id.run do
  if fn.numOps < 3 then return fn
  let some bodies := fn.blockSlices | return fn
  let nr := fn.numRegs.toNat
  let nb := fn.blocks.size
  let mut taken := Array.replicate nr false
  let mut hasCall := false
  let mut hasConstBeforeCall := false
  let mut hasLongConst := false
  for b in List.range nb do
    let blk := fn.blocks[b]!
    for x in (fn.getArgs blk.paramsOff blk.paramsCnt).getD [] do
      if x.toNat < nr then taken := taken.set! x.toNat true
    let body := bodies[b]!
    let mut sawConstInBlk := false
    for s in body do
      match s with
      | .const64 .i64 .. =>
        sawConstInBlk := true
        if body.length > 13 then hasLongConst := true
      | .call .. =>
        hasCall := true
        if sawConstInBlk then hasConstBeforeCall := true
      | _ => pure ()
      for x in slotDefs s do
        if x.toNat < nr then taken := taken.set! x.toNat true
      for x in slotUses fn s do
        if x.toNat < nr then taken := taken.set! x.toNat true
  let mut freeRev : List VReg := []
  let mut gprUsed : Nat := 0
  for i in List.range nr do
    if taken[i]! then
      if Min.gpr fn i.toUInt16 then gprUsed := gprUsed + 1
    else if fn.regTypes[i]? == some .i64 then
      freeRev := i.toUInt16 :: freeRev
  if freeRev.isEmpty then return fn
  if Split.observed fn bodies.toList.flatten then return Split.rewriteObserved fn bodies
  let limit := if hasCall then min 4 k else k
  if !hasConstBeforeCall && !hasLongConst && gprUsed <= limit then return fn
  let flow := TreeScan.analyzeWithSlices fn bodies
  let tree := TreeScan.dominators flow
  let plan := Min.plan fn flow tree k (min 4 k)
  return Split.rewrite fn flow plan freeRev.reverse

def checkedSplit (m : SinterModule) : SinterModule :=
  let n := { m with funcs := (m.funcs.toList.map fun f => ssaSpillSplit f).toArray }
  if (m.funcs.toList.zip n.funcs.toList).any (fun (f,g) => !Dce.exactFuncEq f g) &&
      checkSsaSplit m n then n else m

theorem checkedSplit_eval (m : SinterModule) (args : List UInt64)
    (a : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k (checkedSplit m) args a = some o) ↔
    (∃ k, evalModule k m args a = some o) := by
  unfold checkedSplit
  dsimp only
  split
  · rename_i h
    exact (checkSsaSplit_evalModule_sound (Bool.and_eq_true_iff.mp h).2 args a o).symm
  · rfl

#trjitt_verify_axioms checkedSplit_eval

end Sinter.Opt
