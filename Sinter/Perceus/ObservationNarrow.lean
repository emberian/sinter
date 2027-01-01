-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationPaths
import Sinter.Perceus.ObservationVirtual
import Sinter.Perceus.ObservationSearch

/-!
Expose small boxed producers at callers with finite result questions.
The path solver distinguishes occurrences, including multiple questions
under one outer field. A whole sibling or an unrelated reader call in
the same function triggers a selective traversal of the original row.

Every function may be an external root. Leave the producer and its ABI
available. Commit a batch only after checking the closed residual callers
for eliminated calls and allocations. Those are static observations. The
existing inliner and specializer supply the simulation independently of
the heuristic, worklist and cost estimate.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationNarrow
open ObservationVirtual (Site)

/-!
A call list follows ObservationGraph's declaration-local preorder, including
tail calls, join steps before bodies, and case alternatives before default.
Consume exactly that list, checking callee IDs even on unselected edges.
Do not advance the list when copying a callee. Its calls belong to a
different declaration.

The list is a search hint. All changes still carry Inline.Code for the
original expression, including the copied branches and joins between
selected occurrences. The ordinary unmasked path uses Inline.sweep.
-/
namespace AtCall
open Inline CallArity

abbrev Mask := List (Nat × Bool)

private def next? (todo : Mask) (f : Nat) : Option (Bool × Mask) := do
  let (g,selected)::rest := todo | none
  guard (g == f)
  return (selected,rest)

private abbrev Walk (ds : Table) :=
  ∀ (c : Inline.Site) (s : Vars) (_st : Meta) (_todo : Mask) (e : AnfExp),
    Option (Code ds c s e × Mask)

variable {ds : Table}

private def arms (go : Walk ds) (c : Inline.Site) (s : Vars) (st : Meta) (todo : Mask)
    (as : List AnfAlt) (d : Option AnfExp) : Option (Arms ds c s as d × Mask) :=
  match as with
  | [] => match d with
    | none => some (⟨[],none,st,by intro _ _ _ _ _ _ _ _ _; exact Rel.const _ _⟩,todo)
    | some e => do
      let (a,next) ← go c s st todo e
      return (⟨[],some a.exp,a.state,by intro _ _ _ _ _ _ _ h _; exact a.ok h⟩,next)
  | .mk t sc ps e :: as => do
    let (a,next) ← go c (ps++s) st todo e
    let (b,last) ← arms go c s a.state next as d
    return (armCode t sc ps a b,last)

private def limits : Inline.Plan := {cost := fun _ _ => 40,hot := false,growth := 128}

/-- An ordinary returning spine pays for the call step with its first
    parameter move. A nullary producer has no such move. Bind a fresh,
    unused scalar instead. This gives the same guarded simulation, and
    the ordinary substitution pass removes the scalar without introducing
    a join between the dictionary and its consumers. -/
private def closedSpine {c : Inline.Site} {s : Vars} {e : AnfExp} {rep : SlotRep}
    {f x b : Nat} {d : AnfFunDecl} (root : c.dest = none)
    (hd : ds[f]? = some d) (empty : d.params = [])
    (low : ∀ z ∈ s, c.base+z < b) (st : Meta)
    (body : Spine ds (b+1) [] d.body) (rest : Code ds c (x::s) e) :
    Code ds c s (.letVal x (.directCall f []) e rep) :=
  ⟨.letVal b (.atom (.scalar 0)) (body.emit (c.base+x) rest.exp),st,by
    intro os n ρ σ js ks p h
    have hp := h.2.2.2.1 root
    subst p
    rw [seqDone,eLet,rDirect,eTail,evalPureAtoms,Option.elim,
      callBody ds f d hd [] (by simp [empty]),laterSeq]
    apply Rel.left
    cases n with
    | zero => exact Rel.zero ..
    | succ n =>
      rw [eLet,show R os σ (.atom (.scalar 0)) = later (now (some (.scalar 0))) by
        funext i; cases i <;> rfl]
      apply Rel.step
      apply Rel.symm
      apply gated (v := .scalar 0) _ rfl
      apply Rel.symm
      rw [empty]
      apply body.ok (h.1.down (by omega))
      · simp [Renamed]
      intro τ ht v
      have ren : Renamed c.base s ρ τ := by
        intro y hy
        obtain ⟨z,hz,he⟩ := h.2.1 y hy
        have bound := low y hy
        refine ⟨z,hz,?_⟩
        rw [ht _ (by omega),lookup,ite_eq_right (by omega)]
        exact he
      have run := rest.ok (ρ := ρ.bind x v) (σ := τ.bind (c.base+x) v)
        ⟨h.1,ren.add x v,h.2.2.1,by rw [root]; exact doneReturns⟩
      rw [seqDone] at run
      exact shiftRel run (i := 1) (m := n) (by omega)⟩

private def expandClosed? {c : Inline.Site} {s : Vars} {e : AnfExp} {rep : SlotRep}
    (rows : Rows ds) (x : Nat) (r : AnfRhs) (rest : Code ds c (x::s) e) :
    Option (Code ds c s (.letVal x r e rep)) :=
  match r with
  | .directCall f [] => do
    let st := rest.state
    match hd : rows.data[f]? with
    | none => none
    | some d =>
      guard (eligible limits false f d st && d.layout.wideResult == st.layout.wide.contains (c.base+x))
      if h : c.dest = none ∧ d.params = [] ∧ ∀ z ∈ s, c.base+z < st.next then
        let a ← spine ds (st.next+1) [] d.body
        return closedSpine h.1 (rows.hit hd) h.2.1 h.2.2 (room d st (st.next+1)) a rest
      else none
  | _ => none

private def walk (straight : Bool) (rows : Rows ds) : Nat → Walk ds
  | 0, _, _, _, _, _ => none
  | k+1,c,s,st,todo,e =>
    let go := walk straight rows k
    match e with
    | .letVal x r b _ =>
      if h : ∀ y ∈ reads r, y ∈ s then do
        let (selected,todo) ← match r with
          | .directCall f _ => next? todo f
          | _ => some (false,todo)
        let (t,rest) ← go c (x::s) st todo b
        if selected then
          let a ← (if straight then expandClosed? rows x r t else none) <|>
            expand rows limits (copy rows limits k false) false x r h t
          return (a,rest)
        else return (letCode x r h t,rest)
      else none
    | .ifScalar a u b =>
      if h : ∀ x ∈ av a, x ∈ s then do
        let (l,next) ← go c s st todo u
        let (r,last) ← go c s l.state next b
        return (ifCode a h l r,last)
      else none
    | .cases x as d =>
      if h : x ∈ s then do
        let (t,rest) ← arms go c s st todo as d
        return (caseCode x h t,rest)
      else none
    | .jp j ps u b =>
      if h : j ∉ c.labels.map Prod.fst ∧ c.base+j ∉ c.pins then do
        let (l,next) ← go (c.push j) (ps++s) st todo u
        let (r,last) ← go (c.push j) s l.state next b
        return (joinCode j ps h.1 h.2 l r,last)
      else none
    | .tailCall f xs => do
      let (selected,next) ← next? todo f
      return (← copy rows limits (k+1) selected c s st false (.tailCall f xs),next)
    | e => do return (← copy rows limits (k+1) false c s st false e,todo)

private def expose? (straight : Bool) (rows : Rows ds) (pick : String → Option Mask) (d : AnfFunDecl) :
    Option (Code ds root (d.params.map Prod.fst) d.body) := do
  let mask ← pick d.name
  let before := size d.body
  guard (before < bodyLimit)
  let (t,[]) ← walk straight rows 256 root (d.params.map Prod.fst) ⟨ceilingDecl d,d.layout⟩ mask d.body
    | none
  guard (depth t.exp < 231 && size t.exp ≤ min bodyLimit (before + limits.growth))
  return t

private def change (straight : Bool) (rows : Rows ds) (pick : String → Option Mask) (d : AnfFunDecl) : AnfFunDecl :=
  match expose? straight rows pick d with
  | none => d
  | some t =>
    let bound := ({d with body := t.exp, signature := {}} : AnfFunDecl).layout.slots
    let slots := t.state.layout.slots.filter fun s => (bound.lookup s.1).isNone
    {d with body := t.exp, nextFreshId := t.state.next, signature := {d.signature with slots}}

private theorem correct (straight : Bool) (rows : Rows ds) (pick : String → Option Mask) :
    Correct ds (ds.map (change straight rows pick)) := by
  intro n w b f xs
  unfold C evalPureModule
  rw [List.getElem?_map]
  cases ds[f]? with
  | none => exact Rel.const _ _
  | some d =>
    simp only [Option.map_some,change]
    cases expose? straight rows pick d with
    | none =>
      by_cases len : d.params.length = xs.length
      · simp [len]; exact b _ _ _
      · simp [len]; exact Rel.const _ _
    | some t =>
      by_cases len : d.params.length = xs.length
      · simp [len]; exact code_ok (vs := xs) w t (by simp [len])
      · simp [len]; exact Rel.const _ _

private def stepWith (straight : Bool) (m : AnfModule) (todo : List (String × Mask)) : Specialize.Bundle m :=
  if todo.isEmpty then ⟨m,[],fun _ _ => Iff.rfl⟩ else
    let rows : Rows m.funcs := ⟨m.funcs.toArray,by simp⟩
    let pick := fun n => todo.lookup n
    ⟨⟨m.funcs.map (change straight rows pick),m.entryFunc⟩,[],fun xs v =>
      equivalent (fun n => (simulation (correct straight rows pick) n).2.1 m.entryFunc xs) v⟩

def step := stepWith false

/-- Prefer straight substitution for closed nullary producers. -/
def stepClosed := stepWith true

end AtCall

/-- Require a concrete boxed return. A sum may have another arm with
    an immediate value, and different arms can have different shapes. -/
private def returnsBox : Nat → AnfExp → Bool
  | 0, _ => false
  | k+1, e =>
    match e with
    | .letVal x (.ctorBox ..) (.ret (.var y)) _ => x == y
    | .letVal _ _ b _ => returnsBox k b
    | .ifScalar _ a b | .jp _ _ a b => returnsBox k a || returnsBox k b
    | .cases _ arms other =>
      arms.any (fun (.mk _ _ _ b) => returnsBox k b) || other.any (returnsBox k)
    | _ => false

/-- Global limits apply to actual demand work. Local limits are
    independent of the number and size of unrelated declarations. -/
structure Limits where
  maxRoots : Nat := 128
  maxUnits : Nat := 131072
  islandUnits : Nat := 4096
  targets : Nat := 64
  readers : Nat := 8
  deriving Repr, Inhabited

/-- Count nodes, formal parameters, pattern fields and actual operands.
    Stop inside an oversized spine, arm list or constructor. PAP tables
    and dispatch carry additional references not covered by Relocate.edit.
    Treat such a reader as opaque and decline such a root. -/
private def spend {α : Type} : Nat → List α → Option Nat
  | n, [] => some n
  | 0, _::_ => none
  | n+1, _::xs => spend n xs

private def operands (n : Nat) : AnfRhs → Option Nat
  | .ctorBox _ xs | .directCall _ xs | .mkArray xs | .runtimeCall _ xs
  | .mkPap _ _ xs | .returnFields _ xs | .applyN _ xs => spend n xs
  | .papData .. | .dispatch .. | .reuseCtor .. => none
  | _ => if n < 3 then none else some (n-3)

mutual
private def spendBody (n : Nat) (e : AnfExp) : Option Nat := do
  let n+1 := n | none
  match e with
  | .letVal _ r b _ => spendBody (← operands n r) b
  | .ifScalar _ a b => spendBody (← spendBody n a) b
  | .jp _ ps a b => spendBody (← spendBody (← spend n ps) a) b
  | .cases _ arms d =>
    let left ← spendArms n arms
    match d with | some b => spendBody left b | none => some left
  | .jmp _ xs | .tailCall _ xs => spend n xs
  | .ret _ => some n
  | _ => none
private def spendArms (n : Nat) : List AnfAlt → Option Nat
  | [] => some n
  | .mk _ _ ps b :: rest => do spendArms (← spendBody (← spend n ps) b) rest
end

private def weight? (budget : Nat) (d : AnfFunDecl) : Option Nat := do
  guard d.signature.returns.isNone
  let n ← spend budget d.params
  let n ← spend n d.signature.slots
  let n ← spendBody n d.body
  return budget - n

private def producer (d : AnfFunDecl) : Bool :=
  d.signature.returns.isNone && (spend 32 d.params).isSome &&
  (spendBody 2048 d.body).isSome && returnsBox 40 d.body &&
  Inline.size d.body + d.params.length ≤ 40 + Inline.moves d.body

/-- Search a bounded prefix of the row, sharing the node allowance
    across siblings. Stop at the first promising call (none). A PAP or
    a forwarded result alone cannot benefit a local reader. -/
private def scan (ds : Array AnfFunDecl) (i : Nat) : Nat → Nat → AnfExp → Option Nat
  | 0, _, _ | _, 0, _ => some 0
  | k+1, n+1, e =>
    let go := scan ds i k
    match e with
    | .letVal _ _ (.ret _) _ => some (n-1)
    | .letVal _ (.directCall f _) b _ =>
      if f != i && ds[f]?.any producer then none else go n b
    | .letVal _ _ b _ => go n b
    | .ifScalar _ a b | .jp _ _ a b => do go (← go n a) b
    | .cases _ arms other => do
      let mut left := n
      for .mk _ _ _ b in arms do
        if left == 0 then return 0
        left ← go left b
      match other with | none => some left | some b => go left b
    | _ => some n

/-- A boundary consumes every argument. ObservationGraph assigns an
    'other' use to each array element, which seeds whole demand even
    for an unused result. These rows are analysis-only, never emitted. -/
private def boundary (arity : Nat) : AnfFunDecl :=
  let ps := List.range arity
  { name := "", params := ps.map (·,.owned)
    body := .letVal arity (.mkArray (ps.map .var)) (.ret (.scalar 0)) }

/-- Each call keeps its original position and kind. PAP edges are
    relocated but never counted as calls by either graph or visitor. -/
private def ordinals : Nat → AnfExp → List (Nat × Bool)
  | 0,_ => []
  | n+1,e =>
    let go := ordinals n
    match e with
    | .letVal _ (.directCall f _) b _ => (f,true)::go b
    | .letVal _ _ b _ => go b
    | .tailCall f _ => [(f,false)]
    | .jp _ _ a b | .ifScalar _ a b => go a ++ go b
    | .cases _ arms d => arms.flatMap (fun (.mk _ _ _ b) => go b) ++ d.toList.flatMap go
    | _ => []

private structure Island where
  original : Array Nat
  body : AnfModule
  readers : List Nat
  calls : Array (Nat × Bool)
  units : Nat

/-- The root has local number zero. Import only direct small readers,
    with all their dependencies at conservative boundaries. Declarations
    outside this set never have their ANF copied into the path graph. -/
private def island? (ds : Array AnfFunDecl) (i : Nat) (d : AnfFunDecl)
    (limits : Limits) (budget : Nat) : Option Island := do
  let mut units ← weight? budget d
  guard (Inline.size d.body ≤ 230)
  let calls := (ordinals 230 d.body).toArray
  let refs := (i :: Inline.edges d.body).eraseDups
  guard (refs.length ≤ limits.targets + 1)
  let mut ids := refs.toArray
  let mut readers := []
  for j in refs.tail do
    if readers.length >= limits.readers then break
    unless calls.any (·.1 == j) do continue
    let f ← ds[j]?
    let some charge := weight? (min 512 (budget - units)) f | continue
    if Inline.size f.body + f.params.length > 40 || producer f then continue
    let deps := Inline.edges f.body
    if deps.contains j then continue
    let new := deps.eraseDups.filter (fun k => !ids.contains k)
    if ids.size + new.length > limits.targets + 1 then continue
    ids := ids ++ new.toArray
    units := units + charge
    readers := j :: readers
  let remap := ids.idxOf
  let mut rows := #[]
  for j in ids do
    let f ← ds[j]?
    if i == j || readers.contains j then
      rows := rows.push {f with body := Relocate.edit remap f.body}
    else
      -- One parameter and one use per argument, two expression nodes.
      let n ← spend 255 f.params
      let ar := 255 - n
      units := units + 2 + 2*ar
      guard (units ≤ budget)
      rows := rows.push (boundary ar)
  return ⟨ids,⟨rows.toList,0⟩,readers,calls,units⟩

/-- A nested singleton often survives outer-field simplification. Try it
    before exposing unrelated clients in the same body. Keep nested tag
    and multi-field demands as a second tier, then outer observations. -/
private def priority (d : ObservationPaths.Demand) : Nat :=
  if d.whole || d.dead then 0
  else if d.single?.any (·.length > 1) then 3
  else if d.paths.any (·.length > 1) || d.tags.any (!·.isEmpty) then 2
  else 1

/-- The mask spans every direct or tail occurrence in one original row. -/
structure Selection where
  site : Site
  name : String
  mask : AtCall.Mask
  deriving Repr, Inhabited

/-- Most rows still use the whole-target fast path. -/
def Selection.mixed (a : Selection) : Bool :=
  a.mask.any fun (g,selected) => !selected && a.site.2.2.contains g

/-- Discovery counters are separate from the checked emitter. Units
    include the synthetic boundary rows. A refused island yields no
    partial occurrence mask. -/
structure Inspection where
  scanned : Nat := 0
  attempts : Nat := 0
  solved : Nat := 0
  units : Nat := 0
  readers : Nat := 0
  boundaries : Nat := 0
  clipped : Nat := 0
  invalid : Nat := 0
  limited : Bool := false
  selected : List Selection := []
  deriving Repr, Inhabited

/-- Number local graph calls back into the source row, checking the
    entire ordered sequence before allowing any of its suggestions.
    The emitter independently rebuilds Inline.Code on the global table. -/
private def Island.probe (a : Island) (ds : Array AnfFunDecl) :
    Option (Option (Nat × Selection)) := do
  let s ← ObservationPaths.infer? a.body (List.range a.original.size)
  let root ← a.original[0]?
  let d ← ds[root]?
  let mut ready := []
  for h : k in [:a.calls.size] do
    let c ← s.graph.calls[k]?
    let target ← a.original[c.callee]?
    guard (c.caller == 0 && a.calls[k] == (target,c.result.isSome))
    if c.result.isNone || target == root || !ds[target]?.any producer then continue
    let rank := priority (s.call k)
    if rank > 0 then ready := (rank,target,k) :: ready
  guard (!(s.graph.calls[a.calls.size]?.any (·.caller == 0)))
  if ready.isEmpty || ready.length > 32 then return none
  let best := ready.foldl (fun n (r,_) => max n r) 0
  let choices := ready.filter (·.1 == best)
  let ts := (choices.map (·.2.1)).eraseDups.take 4
  let ids := ready.filterMap fun (_,j,k) => if ts.contains j then some k else none
  let mut selected := ids
  let mut extra := []
  if best ≥ 2 then
    -- Follow transparent local aliases and join arguments. A reader
    -- can be in the step preceding its incoming jump in graph order.
    -- Queue each binding once, including on lexical back edges.
    let mut todo := #[]
    let mut seen : Std.HashSet Nat := {}
    for id in ids do
      let c ← s.graph.calls[id]?
      let x ← c.result
      todo := todo.push x
      seen := seen.insert x
    for k in [:s.graph.bindings.size] do
      let some x := todo[k]? | break
      let b ← s.graph.bindings[x]?
      for u in b.uses do
        let dst ← match u.role with
          | .alias y => pure y
          | .jump j i => do
            let edge ← s.graph.jumps[j]?
            let label ← s.graph.joins[edge.target]?
            label.params[i]?
          | .call j _ => do
            let client ← s.graph.calls[j]?
            guard (client.caller == 0 && j < a.calls.size)
            let g ← a.original[client.callee]?
            if a.readers.contains g && (extra.contains g || extra.length < 2) then
              if !extra.contains g then extra := g :: extra
              selected := j::selected
            continue
          | _ => do continue
        if !seen.contains dst then
          todo := todo.push dst
          seen := seen.insert dst
  let mask := a.calls.toList.zipIdx.map fun ((g,_),k) => (g,selected.contains k)
  return some (best,⟨(root,Inline.size d.body,ts ++ extra.reverse),d.name,mask⟩)

/-- A producer with no nested ANF call, PAP or dynamic application
    can often collapse to its selected fields in one exposure. Use a
    separate share of the proposal budget for this hypothesis. -/
private structure Opportunity where
  caller : Nat
  target : Nat
  cost : Nat
  uses : Nat

private def before (a b : Opportunity) : Bool :=
  a.cost * b.uses ≤ b.cost * a.uses

private def opportunity (ds : Array AnfFunDecl) (i size : Nat) (edges : List Nat) :
    Option Opportunity := Id.run do
  let mut best := none
  for g in edges.eraseDups do
    if g == i then continue
    let some f := ds[g]? | continue
    if !producer f then continue
    let c := Specialize.count ⟨[f],0⟩
    if c.calls != 0 || c.apply != 0 || c.pap != 0 then continue
    let count := edges.count g
    let offer : Opportunity := ⟨i,g,size + Inline.size f.body * count,count⟩
    if best.all (fun b => !before b offer) then best := some offer
  return best

/-- Preserve the first half of a congested queue. For the remaining
    slots take one inexpensive caller per producer before repeats,
    ranking by syntax exposed per potentially displaced call. Fall
    back to the original order for unfilled slots. Preserve relative
    order on replay since inlining can observe earlier row edits. -/
private def diverse {α : Type} (limit : Nat) (xs : List α)
    (row : α → Nat) (probe : α → Option Opportunity) : List α := Id.run do
  if xs.length ≤ limit || limit ≤ 1 then return xs.take limit
  let keep := (limit+1)/2
  let rest := xs.drop keep
  let sorted := (rest.filterMap probe).mergeSort before
  let mut seen : Std.HashSet Nat := {}
  let mut chosen : Std.HashSet Nat := {}
  let mut repeated := []
  for p in sorted do
    if chosen.size == limit-keep then break
    if seen.contains p.target then repeated := p.caller::repeated
    else
      seen := seen.insert p.target
      chosen := chosen.insert p.caller
  for i in repeated.reverse do
    if chosen.size == limit-keep then break
    chosen := chosen.insert i
  for x in rest do
    if chosen.size == limit-keep then break
    chosen := chosen.insert (row x)
  return xs.take keep ++ rest.filter (fun x => chosen.contains (row x))

private def rootBudget (ds : Array AnfFunDecl) (limits : Limits) (xs : List Nat) :=
  diverse limits.maxRoots xs id fun i => do
    let d ← ds[i]?
    discard <| weight? limits.islandUnits d
    let size := Inline.size d.body
    guard (size ≤ 230)
    let edges := (ordinals 230 d.body).filterMap (fun (g,direct) => if direct then some g else none)
    opportunity ds i size edges

private def exposureBudget (ds : Array AnfFunDecl) (xs : List Selection) :=
  diverse 24 xs (·.site.1) fun p =>
    let edges := p.mask.filterMap fun (g,selected) => if selected then some g else none
    opportunity ds p.site.1 p.site.2.1 edges

/-- Search an optional caller frontier. A whole-table search does one
    shallow prefilter pass. Only actual proposals need name collision
    checks against the other declarations. -/
def inspect (m : AnfModule) (limits : Limits := {}) (roots : Option (Array Nat) := none) :
    Inspection := Id.run do
  if limits.maxRoots == 0 || limits.maxUnits == 0 then return {limited := true}
  let ds := m.funcs.toArray
  if m.entryFunc ≥ ds.size then return {invalid := 1}
  let mut report : Inspection := {}
  let mut ranked := Array.replicate 4 ([] : List Selection)
  let mut names : Std.HashMap String Nat := {}
  let mut eligible := []
  for k in [:roots.elim ds.size Array.size] do
    let i := roots.elim k (fun rs => rs[k]!)
    report := {report with scanned := report.scanned + 1}
    let some d := ds[i]? | do
      report := {report with invalid := report.invalid + 1}
      continue
    if d.signature.returns.isSome || (scan ds i 230 230 d.body).isSome then continue
    eligible := i::eligible
  if eligible.length > limits.maxRoots then report := {report with limited := true}
  let front := if roots.isSome then eligible.reverse.take limits.maxRoots else
    rootBudget ds limits eligible.reverse
  for i in front do
    if report.units ≥ limits.maxUnits then
      report := {report with limited := true}
      break
    let d := ds[i]!
    report := {report with attempts := report.attempts + 1}
    let room := min limits.islandUnits (limits.maxUnits-report.units)
    let some a := island? ds i d limits room | do
      report := {report with clipped := report.clipped + 1}
      continue
    report := {report with
      units := report.units + a.units,
      readers := report.readers + a.readers.length,
      boundaries := report.boundaries + (a.original.size - a.readers.length - 1)}
    let some found := a.probe ds | do
      report := {report with invalid := report.invalid + 1}
      continue
    report := {report with solved := report.solved + 1}
    let some (rank,p) := found | continue
    if names.contains p.name then continue
    names := names.insert p.name 0
    ranked := ranked.modify rank (p :: ·)
  if names.isEmpty then return report
  for d in ds do
    if let some n := names[d.name]? then names := names.insert d.name (n+1)
  let ordered := ranked[3]!.reverse ++ ranked[2]!.reverse ++ ranked[1]!.reverse
  return {report with selected := exposureBudget ds (ordered.filter fun p => names[p.name]? == some 1)}

def selections (m : AnfModule) : List Selection := (inspect m).selected

def sites (m : AnfModule) : List Site := (selections m).map Selection.site

/-- A shared return continuation can be copied into mutually exclusive
    arms. Recognize only an acyclic tree with one constructor per path,
    returned immediately with the same tag and arity on every arm.
    Refuse extra constructors, jumps and unrecognized exits. -/
private def exitShell : Nat → AnfExp → Option (UInt16 × Nat)
  | 0, _ => none
  | k+1, e =>
    match e with
    | .letVal x (.ctorBox t fields) (.ret (.var y)) _ =>
      if x == y then some (t,fields.length) else none
    | .letVal _ (.ctorBox ..) _ _ => none
    | .letVal _ _ b _ => exitShell k b
    | .ifScalar _ l r => do
      let shell ← exitShell k l
      guard (exitShell k r == some shell)
      return shell
    | .cases _ (.mk _ _ _ b :: arms) d => do
      let shell ← exitShell k b
      guard (arms.all fun (.mk _ _ _ u) => exitShell k u == some shell)
      guard (d.all fun u => exitShell k u == some shell)
      return shell
    | _ => none

/-- Every targeted builder must lose a call. Keep the static allocation
    bound, allowing a retained builder and narrow siblings to share one
    return constructor dynamically even when it moved into branches. -/
def useful (m out : AnfModule) (site : Site) : Bool := Id.run do
  let (i,n,ts) := site
  let some before := m.funcs[i]? | return false
  let some after := out.funcs[i]? | return false
  let edges := Inline.edges before.body
  let builders := ts.filter fun j => m.funcs[j]?.any producer
  let residual := Inline.edges after.body
  let lost := edges.countP builders.contains - residual.countP builders.contains
  if lost == 0 || residual.length + lost > edges.length then return false
  if builders.any (fun g => edges.count g ≤ residual.count g) then return false
  if Inline.size after.body > n + 32 * min 2 lost then return false
  let prior := ObservationSearch.measure [before]
  let cost := ObservationSearch.measure [after]
  let oldBoxes := (Specialize.count ⟨[before],0⟩).box
  let newBoxes := (Specialize.count ⟨[after],0⟩).box
  if newBoxes ≤ oldBoxes then return cost.alloc ≤ prior.alloc
  if !residual.any builders.contains || newBoxes > 8 ||
      cost.alloc - newBoxes > prior.alloc - oldBoxes then return false
  let some shell := exitShell 256 before.body | return false
  return exitShell 256 after.body == some shell

/-- Count residual edges, including PAP references. A mixed row must
    retain exactly as many edges as its unselected occurrences require. -/
def Selection.accounted (a : Selection) (m out : AnfModule) : Bool := Id.run do
  let (i,_,targets) := a.site
  let some before := m.funcs[i]? | return false
  let some after := out.funcs[i]? | return false
  let edges := Inline.edges before.body
  let residual := Inline.edges after.body
  return targets.all fun g =>
    let removed := a.mask.count (g,true)
    let kept := a.mask.count (g,false)
    removed > 0 && kept ≤ residual.count g && edges.count g == residual.count g + removed

structure Plan (m : AnfModule) where
  out : AnfModule
  proposed : List Site
  accepted : List Site
  edits : List Selection
  exactSites : accepted = edits.map Selection.site
  accounted : edits.all (fun p => p.accounted m out) = true
  productive : accepted.all (useful m out) = true
  sound : ∀ xs v, (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j out xs = some v)

/-- Both sides of the edge budget survive a retry. Every targeted
    builder or reader lost exactly the selected count. The residual
    count covers all unselected occurrences and may also include PAPs. -/
theorem Plan.edge_balance {m : AnfModule} (p : Plan m) {a : Selection}
    (installed : a ∈ p.edits) (g : Nat) (target : g ∈ a.site.2.2) :
    ∃ before after,
      m.funcs[a.site.1]? = some before ∧ p.out.funcs[a.site.1]? = some after ∧
      0 < a.mask.count (g,true) ∧
      a.mask.count (g,false) ≤ (Inline.edges after.body).count g ∧
      (Inline.edges before.body).count g =
        (Inline.edges after.body).count g + a.mask.count (g,true) := by
  have h := List.all_eq_true.mp p.accounted a installed
  rcases a with ⟨⟨i,n,ts⟩,name,mask⟩
  cases hm : m.funcs[i]? with
  | none => simp [Selection.accounted,hm] at h
  | some before =>
    cases ho : p.out.funcs[i]? with
    | none => simp [Selection.accounted,hm,ho] at h
    | some after =>
      simp [Selection.accounted,hm,ho] at h
      obtain ⟨⟨lost,kept⟩,balance⟩ := h g target
      exact ⟨before,after,rfl,rfl,by simpa using lost,kept,balance⟩

private def skip (m : AnfModule) (proposed : List Site) : Plan m :=
  ⟨m,proposed,[],[],rfl,rfl,rfl,fun _ _ => Iff.rfl⟩

/-- Retry once after removing disappointing rows. Recompute against
    the original table and recheck the new residual as a unit. A masked
    row has already exposed its chosen occurrences. Give the ordinary
    simplifier that caller with an empty inline target set. -/
private def trial (m : AnfModule) (proposed : List Site) (active : List Selection) :
    Nat → Plan m
  | 0 => skip m proposed
  | k+1 =>
    if active.isEmpty then skip m proposed else
    let mixed := active.filter Selection.mixed
    let a := AtCall.step m (mixed.map fun p => (p.name,p.mask))
    let targets := active.map fun p =>
      if p.mixed then (p.site.1,p.site.2.1,[]) else p.site
    let b := ObservationVirtual.step a.out targets
    let out := ObservationVirtual.close b.out
    let passes := fun p : Selection => p.accounted m out && useful m out p.site
    if h : active.all passes then
      ⟨out,proposed,active.map Selection.site,active,rfl,by
        simp only [List.all_eq_true,passes,Bool.and_eq_true] at h
        exact List.all_eq_true.mpr fun p mp => (h p mp).1,
      by
        simp only [List.all_eq_true,passes,Bool.and_eq_true] at h
        exact List.all_eq_true.mpr fun _ mem => by
          obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
          exact (h p mp).2,
        fun xs v => (a.sound xs v).trans
          ((b.sound xs v).trans (ObservationVirtual.close_sound _ xs v))⟩
    else trial m proposed (active.filter passes) k

def planWith (m : AnfModule) (limits : Limits) (roots : Option (Array Nat) := none) : Plan m :=
  let todo := (inspect m limits roots).selected
  trial m (todo.map Selection.site) todo 2

def plan (m : AnfModule) : Plan m := planWith m {}
def run (m : AnfModule) := (plan m).out

theorem sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (run m) xs = some v) :=
  (plan m).sound xs v

end Sinter.Perceus.ObservationNarrow
