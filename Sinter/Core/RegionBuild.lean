/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionDemand
import Sinter.Ir.WfFast

/-! Assign physical slot positions, block numbers and fresh SSA names before
the frontend publishes an observation layout. The edge on entry to a
linear arm binds its parameters in parallel. The last edge supplies the
operands of the selects. A table has its own namespace of block ordinals. -/
set_option autoImplicit false
namespace Sinter.Core.RegionBuild
open Sinter.Ir Sinter.Backend

def rename (r : VReg → VReg) : Expr → Expr
  | .bin op x y => .bin op (r x) (r y)
  | .imm op x k => .imm op (r x) k
  | .cmp cc w x y => .cmp cc w (r x) (r y)
  | .mov t x => .mov t (r x)
  | .mux t c x y => .mux t (r c) (r x) (r y)
  | e => e

structure Arm where
  via : Option Nat
  body : List SinterSlot
  dest : UInt16
  args : List VReg

private def body (r : VReg → VReg) : Linear → Option (List SinterSlot × Edge)
  | .atom (.edge e) => some ([],e)
  | .append (.atom (.set a)) tail => do
    let (ops,e) ← body r tail
    return ((rename r a.expr).slot a.dst :: ops,e)
  | _ => none

private def arm (pred : Array (List Nat)) (b : Nat) : Linear → Option Arm
  | .atom (.edge e) => some ⟨none,[],e.target,e.args.toList⟩
  | .append (.atom (.edge e)) rest => do
    let i := e.target.toNat
    guard (i != 0 && i != b && pred[i]? == some [b] && e.params.size == e.args.size)
    let names := e.params.toList.zip e.args.toList
    let r := fun x => (names.lookup x).getD x
    let (ops,out) ← body r rest
    guard (ops.length ≤ 4)
    return ⟨some i,ops,out.target,out.args.toList.map r⟩
  | _ => none

/-- Each nontrivial arm starts at the edge to a private block. The
predecessor of that block is the site of the region's original branch. -/
private def site (pred : Array (List Nat)) : Linear → Option Nat
  | .append (.atom (.edge e)) _ =>
    match pred[e.target.toNat]? with
    | some [i] => some i
    | _ => none
  | _ => none

private def entry : Linear → Option Edge
  | .append (.atom (.edge e)) _ | .atom (.edge e) => some e
  | _ => none

private abbrev Choice := VReg × Linear × Linear

private def choices : Linear → List Choice → List Choice
  | .atom _, acc => acc
  | .append a b, acc => choices a (choices b acc)
  | .select c a b, acc => (c,a,b) :: choices a (choices b acc)

/-- Lifted switch arms contain table edges. Branches nested in a linear
plan are collected recursively. Only private arms can consume a block. -/
private def collect : SRegion → List Expr × List Choice → List Expr × List Choice
  | .letVal e r, (es,qs) => collect r (e::es,qs)
  | .loop _ _ _ r _, acc => collect r acc
  | .seq a b, acc | .branch _ a b _, acc | .join _ a b, acc =>
    collect b (collect a acc)
  | .linear p, (es,qs) => (es,choices p qs)
  | _, acc => acc

structure Edit where
  remove : List Nat
  slots : List SinterSlot
  types : Array ValTy
  actuals : Array VReg

private def diamond (f : SinterFunc) (pred : Array (List Nat)) (b base off : Nat)
    (ops : List SinterSlot) (cond : VReg) (left right : Linear) : Option Edit := do
  let some (.brCond c t a n z d k tok) := ops.getLast? | none
  let l ← entry left
  let r ← entry right
  guard (c == cond && t == l.target && z == r.target &&
    f.getArgs a n == some l.args.toList && f.getArgs d k == some r.args.toList)
  let yes ← arm pred b left
  let no ← arm pred b right
  let remove := [yes.via,no.via].filterMap id
  let j := yes.dest
  guard (!remove.isEmpty && !remove.contains j.toNat && j == no.dest && b < j.toNat)
  let join ← f.blocks[j.toNat]?
  let params ← f.getArgs join.paramsOff join.paramsCnt
  let len := params.length
  guard (len ≤ 3 && len == yes.args.length && len == no.args.length &&
    base + len ≤ 65535 && off + len ≤ 65535)
  let ts ← params.mapM fun p => f.regTypes[p.toNat]?
  let args := (List.range len).map fun i => (base+i).toUInt16
  let mux := ((ts.zip args).zip (yes.args.zip no.args)).map fun ((ty,p),x,y) =>
    SinterSlot.select ty p cond x y
  let slots : List SinterSlot := ops.dropLast ++ yes.body ++ no.body ++ mux ++ [.br j off.toUInt16 len.toUInt8 tok]
  guard (slots.length ≤ 2048)
  return ⟨remove,slots,ts.toArray,args.toArray⟩

private def hasCall (xs : Array (List SinterSlot)) : Bool :=
  xs.toList.any (fun ops => ops.any (fun | .call .. => true | _ => false))

/-- A negative answer rules out both kinds of edits. Positive answers still
    go through the original eligibility, geometry and independence checks. -/
def requested (xs : Array (List SinterSlot)) (r : SRegion) : Bool :=
  (RegionDemand.view (!hasCall xs) r).edit

/-- Hoist only total computations available at the end of the entry block.
In particular a view query in a zero-trip loop must stay latent. -/
private def choose (f : SinterFunc) (xs : Array (List SinterSlot))
    (pred : Array (List Nat)) (items : List Expr) : List Expr :=
  if items.isEmpty || pred[0]! != [] ||
      hasCall xs then [] else
  let b := f.blocks[0]!
  let avail := (f.getArgs b.paramsOff b.paramsCnt).getD [] ++ xs[0]!.flatMap slotDefs
  let eligible := fun (e : Expr) => e.numbered && e.safe && e.reads.all avail.contains
  (items.filter eligible).eraseDups.take 16

private def update (bs : List (Expr × VReg)) (op : SinterSlot) : SinterSlot :=
  match instruction op with
  | .step (.set a) =>
    match bs.lookup a.expr with
    | some v => .aluImm .add64 a.dst v 0
    | none => op
  | _ => op

/-- Entry dominates every reachable block. Fit temporary registers in
the existing 16-bit namespace and leave the original argument slab intact. -/
private def construct (f : SinterFunc) (r : SRegion) (xs : Array (List SinterSlot)) : Option SinterFunc := do
  let pred := blockPredsFromSlices f xs.size xs
  let (items,plans) := collect r ([],[])
  let es := choose f xs pred items
  let mut types := f.regTypes
  let mut bodies := xs
  let mut removed := Array.replicate xs.size false
  let mut extra := #[]
  let base := f.argsSlab.size / 2
  let mut changed := false
  for (cond,left,right) in plans do
    let some i := site pred left <|> site pred right | continue
    if let some edit := diamond f pred i types.size (base+extra.size) xs[i]! cond left right then
      bodies := bodies.set! i edit.slots
      types := types ++ edit.types
      extra := extra ++ edit.actuals
      for j in edit.remove do removed := removed.set! j true
      changed := true
  if !es.isEmpty && types.size + es.length ≤ 65535 && bodies[0]!.length + es.length ≤ 2048 then
    let bs := es.zipIdx.map fun (e,i) => (e,(types.size+i).toUInt16)
    let pre := bodies[0]!
    let last ← pre.getLast?
    bodies := bodies.set! 0 (pre.dropLast ++ bs.map (fun (e,d) => e.slot d) ++ [last])
    for i in [1:xs.size] do
      bodies := bodies.set! i (bodies[i]!.map (update bs))
    types := types ++ Array.replicate es.length .i64
    changed := true
  guard changed
  let old ← f.getTable 0 base.toUInt16
  let mut args := old.toArray ++ extra
  let mut ids := #[]
  let mut blocks : Array SinterBlock := #[]
  let mut pc := 0
  for i in List.range xs.size do
    ids := ids.push blocks.size.toUInt16
    unless removed[i]! do
      let stop := pc + bodies[i]!.length
      blocks := blocks.push { f.blocks[i]! with startOp := pc.toUInt32, endOp := stop.toUInt32 }
      pc := stop
  let mut slots : Array SinterSlot := #[]
  for i in List.range xs.size do
    unless removed[i]! do
      for s in bodies[i]! do
        match s with
        | .br j o n tok => slots := slots.push (.br ids[j.toNat]! o n tok)
        | .brCond c j o n k p m tok =>
          slots := slots.push (.brCond c ids[j.toNat]! o n ids[k.toNat]! p m tok)
        | .brTable x off cnt d tok =>
          let pos := args.size
          guard (pos + cnt.toNat ≤ 65535)
          let table ← f.getTable off cnt
          for j in table do args := args.push ids[j.toNat]!
          slots := slots.push (.brTable x pos.toUInt16 cnt ids[d.toNat]! tok)
        | _ => slots := slots.push s
  return SinterFunc.ofSlots f.name f.arity f.retTy types blocks slots args

def materialize (f : SinterFunc) (r : SRegion) : SinterFunc :=
  match r with
  | .cfg => f
  | _ =>
    if f.blocks.size > 4096 || f.argsSlab.size % 2 != 0 || f.argsSlab.size / 2 > 65535
    then f else ((WfFast.slices f f.decodeAllSlots).bind (construct f r)).getD f

open RegionDemand

private theorem body_exit {renameReg : VReg → VReg} {p : Linear} {ops : List SinterSlot} {e : Edge}
    (ok : body renameReg p = some (ops,e)) :
    (linear p).port = .edge e.target ∨ (linear p).port = .body e.target := by
  induction p using body.induct generalizing ops e <;> rw [body] at ok <;>
    try contradiction
  case case1 => cases ok; exact .inl rfl
  case case2 a p ih =>
    cases hp : body renameReg p with
    | none => rw [hp] at ok; contradiction
    | some v =>
      obtain ⟨xs,t⟩ := v
      rw [hp] at ok; cases ok
      right
      rcases ih hp with h|h <;> simp [linear,sequence,atom,h,End.thenDo]
  all_goals assumption

private theorem arm_exit {pred : Array (List Nat)} {i : Nat} {p : Linear} {a : Arm}
    (ok : arm pred i p = some a) :
    (linear p).port = if a.via.isSome then .via a.dest else .edge a.dest := by
  unfold arm at ok
  split at ok
  · cases ok; rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,_,⟨ops,e⟩,bodyOk,_,_,rfl⟩ := ok
    rcases body_exit bodyOk with h|h <;> simp [linear,sequence,atom,h,End.thenDo]
  · contradiction

private def inactive (p : Choice) :=
  (linear p.2.1).port.diamond (linear p.2.2).port = false

private theorem no_diamond {c : VReg} {a b : Linear} (no : inactive (c,a,b))
    (f : SinterFunc) (pred : Array (List Nat)) (i start off : Nat) (ops : List SinterSlot) :
    diamond f pred i start off ops c a b = none := by
  cases hit : diamond f pred i start off ops c a b with
  | none => rfl
  | some edit =>
    unfold diamond at hit
    split at hit <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨l,_,r,_,_,_,x,ha,y,hb,_,guarded,_⟩ := hit
    change (linear a).port.diamond (linear b).port = false at no
    rw [arm_exit ha,arm_exit hb] at no
    simp [guard] at guarded
    cases hx : x.via <;> cases hy : y.via <;>
      simp [hx,hy,End.diamond] at no guarded <;> grind

private theorem choices_inactive (r : Linear) (no : (linear r).edit = false)
    (qs : List Choice) (ok : ∀ q ∈ qs, inactive q) :
    ∀ q ∈ choices r qs, inactive q := by
  induction r generalizing qs with
  | atom => exact ok
  | append a b ia ib =>
    simp only [linear,sequence,Bool.or_eq_false_iff] at no
    exact ia no.1 _ (ib no.2 _ ok)
  | select c a b ia ib =>
    simp only [linear,branch,Bool.or_eq_false_iff] at no
    rw [choices,List.forall_mem_cons]
    exact ⟨no.2,ia no.1.1 _ (ib no.1.2 _ ok)⟩

private def inactiveAll (h : Bool) (acc : List Expr × List Choice) :=
  (h → acc.1 = []) ∧ ∀ q ∈ acc.2, inactive q

private theorem collect_inactive {h : Bool} (r : SRegion) (no : RegionDemand.reads h r = false)
    (acc : List Expr × List Choice) (ok : inactiveAll h acc) :
    inactiveAll h (collect r acc) := by
  induction r using RegionDemand.view.induct generalizing acc <;>
    simp only [collect,RegionDemand.reads,Bool.or_eq_false_iff] at * <;> try exact ok
  case case2 c => exact ⟨ok.1,choices_inactive _ no _ ok.2⟩
  all_goals grind [inactiveAll]

private theorem skip_all {σ : Type} (xs : List Choice) (start : σ)
    (step : Choice → σ → Option (ForInStep σ))
    (same : ∀ q ∈ xs, step q start = some (.yield start)) :
    forIn xs start step = some start := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.forIn_cons,same q (by simp),Option.bind_eq_bind,Option.bind_some]
    exact ih (fun _ h => same _ (.tail _ h))


private theorem construct_none (f : SinterFunc) (r : SRegion) (xs : Array (List SinterSlot))
    (no : RegionDemand.reads (!hasCall xs) r = false) :
    construct f r xs = none := by
  obtain ⟨empty,quiet⟩ := collect_inactive r no ([],[]) (by simp [inactiveAll])
  have es : choose f xs (blockPredsFromSlices f xs.size xs) (collect r ([],[])).1 = [] := by
    unfold choose
    by_cases hoist : (!hasCall xs) = true
    · simp [empty hoist]
    · simp at hoist
      simp [hoist]
  unfold construct
  dsimp only
  rw [es,skip_all]
  · rfl
  · rintro ⟨c,a,b⟩ mem
    have e := no_diamond (quiet (c,a,b) mem)
    dsimp only
    split
    · simp only [e]; rfl
    · rfl

private def attempt (f : SinterFunc) (xs : Array (List SinterSlot)) (r : SRegion) :=
  if f.blocks.size > 4096 || f.argsSlab.size % 2 != 0 || f.argsSlab.size / 2 > 65535
  then none else construct f r xs

/-- The same block slices feed the eligibility test and materializer.
    Dropping a rejected plan also lets the scheduler retain these slices. -/
def native? (f : SinterFunc) (xs : Array (List SinterSlot)) (r : SRegion) :=
  if requested xs r then attempt f xs (optimize f.numRegs.toNat r false)
  else none

private theorem attempt_eq (f : SinterFunc) (xs : Array (List SinterSlot)) (r : SRegion)
    (ok : f.blockSlices = some xs) :
    (attempt f xs r).getD f = materialize f r := by
  have hs := (WfFast.slices_eq f f.decodeAllSlots).trans ok
  have cfg : construct f .cfg xs = none := construct_none _ _ _ rfl
  unfold attempt
  cases r <;> simp only [materialize,hs,Option.bind_some,cfg] <;> split <;> rfl

theorem native_eq (f : SinterFunc) (xs : Array (List SinterSlot)) (r : SRegion)
    (ok : f.blockSlices = some xs) :
    (native? f xs r).getD f = materialize f (optimize f.numRegs.toNat r false) := by
  rw [← attempt_eq _ _ _ ok]
  unfold native?
  split
  · rfl
  next no =>
    have quiet := no_edits (!hasCall xs) f.numRegs.toNat r (Bool.eq_false_iff.mpr no)
    unfold attempt
    rw [construct_none _ _ _ quiet]
    simp

theorem malformed (f : SinterFunc) (r : SRegion) (bad : f.blockSlices = none) :
    materialize f r = f := by
  have hs := (WfFast.slices_eq f f.decodeAllSlots).trans bad
  cases r <;> simp [materialize,hs]

end Sinter.Core.RegionBuild
