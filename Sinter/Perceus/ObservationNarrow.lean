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

/-- Bound operand occurrences too. A single constructor, call, or
    dispatch table can be much larger than its contribution to Inline.size. -/
private def operands : AnfRhs → Nat
  | .ctorBox _ xs | .directCall _ xs | .mkArray xs | .runtimeCall _ xs
  | .mkPap _ _ xs | .returnFields _ xs | .applyN _ xs | .reuseCtor _ _ xs => 1 + xs.length
  | .papData _ ts _ xs | .dispatch ts _ xs => 1 + ts.length + xs.length
  | _ => 3

mutual
private def volume : AnfExp → Nat
  | .letVal _ r b _ => 1 + operands r + volume b
  | .ifScalar _ a b => 2 + volume a + volume b
  | .jp _ ps a b => 1 + ps.length + volume a + volume b
  | .cases _ arms d => 2 + armVolume arms + (match d with | some b => volume b | none => 0)
  | .jmp _ xs | .tailCall _ xs => 1 + xs.length
  | .ret _ => 2
  | _ => 262145  -- RC-elaborated input is outside this pass.
private def armVolume : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ ps b :: rest => 1 + ps.length + volume b + armVolume rest
end

private def producer (d : AnfFunDecl) : Bool :=
  d.signature.returns.isNone && d.params.length ≤ 32 && returnsBox 40 d.body &&
  Inline.size d.body + d.params.length ≤ 40 + Inline.moves d.body

/-- A PAP or tail edge alone cannot trigger this pass. Stop on the first
    direct result without allocating call lists for every declaration. -/
private def callsBox (boxed : Array Bool) : Nat → AnfExp → Bool
  | 0, _ => false
  | k+1, e =>
    let go := callsBox boxed k
    match e with
    | .letVal _ (.directCall f _) b _ => boxed[f]?.getD false || go b
    | .letVal _ _ b _ => go b
    | .ifScalar _ a b | .jp _ _ a b => go a || go b
    | .cases _ arms other => arms.any (fun (.mk _ _ _ b) => go b) || other.any go
    | _ => false

/-- Reject large tables and tables without a direct result from a boxed
    producer before constructing lexical scopes or propagating demand. -/
private def prepare? (m : AnfModule) : Option (Array Bool) := do
  guard (m.funcs.length ≤ 4096)
  let ds := m.funcs.toArray
  let boxed := ds.map producer
  guard (boxed.contains true)
  let mut cost := 0
  let mut hit := false
  for d in ds do
    cost := cost + 1 + d.params.length + d.signature.slots.length + volume d.body
    guard (cost ≤ 262144)
    unless hit do hit := callsBox boxed 230 d.body
  guard hit
  return boxed

/-- A nested singleton often survives outer-field simplification. Try it
    before exposing unrelated clients in the same body. Keep nested tag
    and multi-field demands as a second tier, then outer observations. -/
private def priority (d : ObservationPaths.Demand) : Nat :=
  if d.whole || d.dead then 0
  else if d.single?.any (·.length > 1) then 3
  else if d.paths.any (·.length > 1) || d.tags.any (!·.isEmpty) then 2
  else 1

/-- Record reader occurrences reached from the selected builders.
    Repeated arguments in one call still charge only one expansion. -/
private def readers (s : ObservationPaths.Solution) (boxed : Array Bool)
    (ds : Array AnfFunDecl) (i : Nat) (ids : List Nat) : List (Nat × Nat) := Id.run do
  let mut calls := #[]
  for id in ids do
    let some c := s.graph.calls[id]? | continue
    let some x := c.result | continue
    let some b := s.graph.bindings[x]? | continue
    for u in b.uses do
      let .call j _ := u.role | continue
      let some site := s.graph.calls[j]? | continue
      let g := site.callee
      if g == i || boxed[g]?.getD true || calls.contains (j,g) then continue
      calls := calls.push (j,g)
  if calls.isEmpty then return []
  let targets := ((calls.toList.map Prod.snd).eraseDups.filter fun j =>
    ds[j]?.any fun d => d.signature.returns.isNone && Inline.size d.body + d.params.length ≤ 40 &&
      !(Inline.edges d.body).contains j).take 2
  return calls.toList.filter (fun (_,g) => targets.contains g)

/-- The mask spans every direct or tail occurrence in one original row. -/
structure Selection where
  site : Site
  name : String
  mask : AtCall.Mask
  deriving Repr, Inhabited

/-- Most rows still use the whole-target fast path. -/
def Selection.mixed (a : Selection) : Bool :=
  a.mask.any fun (g,selected) => !selected && a.site.2.2.contains g

def selections (m : AnfModule) : List Selection := Id.run do
  let some boxed := prepare? m | return []
  let some s := ObservationPaths.infer? m (List.range boxed.size) | return []
  let ds := m.funcs.toArray
  let mut wants := Array.replicate boxed.size ([] : List (Nat × Nat × Nat))
  let mut calls := Array.replicate boxed.size ([] : List Nat)
  for h : i in [:s.graph.calls.size] do
    let c := s.graph.calls[i]
    calls := calls.modify c.caller (i :: ·)
    if c.callee == c.caller || !boxed[c.callee]?.getD false then continue
    let rank := priority (s.call i)
    if c.result.isSome && rank > 0 then
      wants := wants.modify c.caller ((rank,c.callee,i) :: ·)
  let mut buckets := Array.replicate 4 ([] : List Selection)
  for d in m.funcs, i in [:boxed.size] do
    if wants[i]!.isEmpty || d.signature.returns.isSome then continue
    let size := Inline.size d.body
    if size > 230 || wants[i]!.length > 32 then continue
    let ready := wants[i]!
    let best := ready.foldl (fun n (r,_) => max n r) 0
    if best == 0 || buckets[best]!.length ≥ 24 then continue
    -- ObservationVirtual.step selects simplification by declaration name.
    -- A collision could silently include another client in the batch.
    if (m.funcs.countP (·.name == d.name)) != 1 then continue
    let choices := ready.filter (·.1 == best)
    let ts := (choices.map (·.2.1)).eraseDups.take 4
    let ids := ready.filterMap fun (_,j,k) => if ts.contains j then some k else none
    let extra := if best ≥ 2 then readers s boxed ds i ids else []
    let selected := ids ++ extra.map Prod.fst
    let mask := calls[i]!.reverse.map fun k => (s.graph.calls[k]!.callee,selected.contains k)
    let site := (i,size,ts ++ (extra.map Prod.snd).eraseDups)
    buckets := buckets.modify best (⟨site,d.name,mask⟩ :: ·)
  return (buckets[3]!.reverse ++ buckets[2]!.reverse ++ buckets[1]!.reverse).take 24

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

def plan (m : AnfModule) : Plan m :=
  let todo := selections m
  trial m (todo.map Selection.site) todo 2

def run (m : AnfModule) := (plan m).out

theorem sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (run m) xs = some v) :=
  (plan m).sound xs v

end Sinter.Perceus.ObservationNarrow
