/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.StructuredRegion
import Sinter.Opt.SsaDce

/-! Physical basic block layout. A snapshot exposes both the block ID and the
source PC. Also, observation slack is checked on logical backward edges.
Keep that coordinate system for the interpreter, the allocator and the
checker. Resolve *all* native references through the inverse permutation,
including table words that share the argument slab with register operands. -/
set_option autoImplicit false
namespace Sinter.Opt.CodeLayout
open Sinter.Ir Sinter.Backend

/-- An absent counter means unknown. Only an explicit zero means unvisited.
Call IDs are local to the linked image (runtime pruning changes the IDs). -/
structure ProfileHints where
  hits : Array Nat := #[]
  edges : Array (List (Nat × Nat)) := #[]
  slowCalls : List UInt16 := []
  deriving Inhabited

/-- Runtime names after lowering. Ordinary array reads and in-place writes
do not by themselves imply a slow edge. -/
def slowHelper (s : String) : Bool :=
  s.startsWith "BigNat." || (s.startsWith "nat_" && s.endsWith "_slow") ||
  s.startsWith "mach_drain" || s.startsWith "panic" || s.startsWith "lean_panic" ||
  ["nat_alloc", "mach_drop_lazy", "drop_lazy", "mach_array_realloc", "mach_array_clone",
   "mach_incin_drain_remote", "mach_alloc_obj", "mach_promote_shared_rc0",
   "mach_reuse_or_alloc", "mach_array_alloc", "mach_array_prepare", "mach_array_replicate",
   "mach_bytes_prepare", "mach_bytes_alloc", "mach_array_copy", "mach_array_grow",
   "arrayRealloc", "arrayCopy", "arrayClone", "arrayAlloc", "array_grow", "array_copy",
   "array_alloc", "mach_panic", "panicWithPos"].contains s

def callee : SinterSlot → Option UInt16
  | .call _ _ _ i .. | .tailCall i .. => some i
  | _ => none

def deps (windows : Option (Array (List SinterSlot))) :=
  (windows.getD #[]).toList.flatMap fun xs => xs.filterMap callee

def slowCalls (m : SinterModule) (ids : List UInt16) :=
  ids.filter fun i => m.funcs[i.toNat]?.any fun f => slowHelper f.name

def cold (h : ProfileHints) (b : Nat) (xs : List SinterSlot) : Bool :=
  b != 0 && (h.hits[b]? == some 0 || (match xs.getLast? with
    | some (.trap _) => true
    | _ => false) || xs.any fun s => (callee s).any h.slowCalls.contains)

/-- Both directions are total on the finite domain. Check the inverse in
linear time even when a caller supplied an arbitrary order. -/
def valid (n : Nat) (ids rank : Array Nat) : Bool :=
  ids.size == n && rank.size == n && ids[0]? == (List.range n)[0]? &&
    (List.range n).all fun i =>
      ids[rank[i]!]? == some i && rank[ids[i]!]? == some i

structure Plan where
  size : Nat
  ids : Array Nat
  rank : Array Nat
  ok : valid size ids rank = true

def identity (n : Nat) : Plan :=
  let a := (List.range n).toArray
  ⟨n,a,a,by
    simp only [a,valid,List.size_toArray,List.length_range,List.getElem?_toArray,
      beq_self_eq_true,Bool.true_and]
    apply List.all_eq_true.mpr
    intro i hi
    have lt := List.mem_range.mp hi
    simp [lt]⟩

def checked (n : Nat) (xs : Array Nat) : Plan :=
  let pos := xs.toList.zipIdx.foldl (init := Array.replicate n n)
    fun a (b,k) => a.setIfInBounds b k
  if h : valid n xs pos then ⟨n,xs,pos,h⟩ else identity n

theorem Plan.entry (p : Plan) : p.ids[0]? = (List.range p.size)[0]? := by
  have h := p.ok
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.2

theorem Plan.sizes (p : Plan) : p.ids.size = p.size ∧ p.rank.size = p.size := by
  have h := p.ok
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1

theorem Plan.inverse (p : Plan) {i : Nat} (hi : i < p.size) :
    p.ids[p.rank[i]!]? = some i ∧ p.rank[p.ids[i]!]? = some i := by
  have h := p.ok
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  exact h.2 i (List.mem_range.mpr hi)

/-- The same map resolves a direct branch, both arms of a conditional,
and every indexed/default table destination. Invalid labels stay invalid. -/
def Plan.position (p : Plan) (b : Nat) := p.rank[b]?.getD b

theorem Plan.lookup (p : Plan) (b : Nat) :
    p.ids[p.position b]? = if b < p.size then some b else none := by
  have ⟨sz,r⟩ := p.sizes
  by_cases h : b < p.size
  · have lt : b < p.rank.size := by omega
    rw [Plan.position,ite_eq_left h,getElem?_pos p.rank b lt]
    simpa only [getElem!_pos p.rank b lt, Option.getD_some] using (p.inverse h).1
  · simp [Plan.position,h,getElem?_neg p.rank b (by omega),getElem?_neg p.ids b (by omega)]

/-- Read a table of physical addresses in logical label order. -/
def Plan.labels (p : Plan) (offsets : Array Nat) :=
  p.rank.map fun pos => offsets[pos]?.getD 0

theorem Plan.label (p : Plan) (offsets : Array Nat) (sz : offsets.size = p.size)
    (i : Nat) (h : i < p.size) : (p.labels offsets)[p.ids[i]!]? = offsets[i]? := by
  rw [Plan.labels,Array.getElem?_map,(p.inverse h).2,Option.map_some,getElem?_pos offsets i (by omega)]
  rfl

/-- Direct edges and table words use exactly the address of the target
in the physical stream. Out-of-domain labels cannot acquire an address. -/
theorem Plan.target (p : Plan) (offsets : Array Nat) (sz : offsets.size = p.size)
    (b : Nat) : (p.labels offsets)[b]? = offsets[p.position b]? := by
  by_cases h : b < p.size
  · obtain ⟨lt,eq⟩ := Array.getElem_of_getElem? ((p.lookup b).trans (ite_eq_left h))
    have dest := p.label offsets sz (p.position b) (by rwa [← p.sizes.1])
    rwa [getElem!_pos p.ids (p.position b) lt,eq] at dest
  · have r := p.sizes.2
    simp [Plan.position,Plan.labels,Array.getElem?_map,getElem?_neg p.rank b (by omega),
      getElem?_neg offsets b (by omega)]

/-- This covers both arms of a conditional, the default and every case of
a table, including repeated targets. No argument-slab word is rewritten. -/
theorem Plan.targets (p : Plan) (offsets : Array Nat) (sz : offsets.size = p.size)
    (f : SinterFunc) (term : SinterSlot) :
    let edges := TreeScan.successors f p.size [term]
    edges.map (fun b => (p.labels offsets)[b]?) =
      (edges.map p.position).map (fun k => offsets[k]?) := by
  simp only [List.map_map,Function.comp_def,p.target offsets sz]

def Plan.visit (p : Plan) (n : Nat) :=
  if n ≤ 1 ∨ p.size ≠ n then List.range n else p.ids.toList

theorem Plan.visits (p : Plan) {i n : Nat} (hi : i < n) : i ∈ p.visit n := by
  unfold visit
  split
  · exact List.mem_range.mpr hi
  · rename_i h
    rw [Array.mem_toList_iff]
    exact Array.mem_of_getElem? (p.inverse (i := i) (by omega)).1

/-- A numerical successor in the IR need not be the next emitted block. -/
def Plan.next (p : Plan) :=
  p.rank.map fun k => p.ids[k+1]?.getD p.size

theorem Plan.adjacent (p : Plan) (i : Nat) (hi : i+1 < p.size) :
    p.next[p.ids[i]!]? = p.ids[i+1]? := by
  rw [Plan.next,Array.getElem?_map,(p.inverse (by omega : i < p.size)).2,Option.map_some,
    getElem?_pos p.ids (i+1) (by rw [p.sizes.1]; exact hi)]
  rfl

/-- Swapping arms also swaps their argument moves. Only the conditional
branch encoding changes polarity. -/
theorem invert {α : Type} (test : Bool) (t f : α) :
    (if !test then f else t) = (if test then t else f) := by cases test <;> rfl

/- Bottom-up stable merge. Structural recursion keeps small binary
certificates reducible by the kernel, including ties and long chains. -/
private def mergeRuns {α : Type} (le : α → α → Bool) :
    Nat → List α → List α → List α → List α
  | _, [], ys, acc => acc.reverse ++ ys
  | _, xs, [], acc => acc.reverse ++ xs
  | 0, xs, ys, acc => acc.reverse ++ xs ++ ys
  | k+1, x::xs, y::ys, acc =>
    if le x y then mergeRuns le k xs (y::ys) (x::acc)
    else mergeRuns le k (x::xs) ys (y::acc)

private def mergePairs {α : Type} (le : α → α → Bool) :
    List (List α) → List (List α) → List (List α)
  | [], acc => acc.reverse
  | [xs], acc => (xs::acc).reverse
  | xs::ys::rest, acc =>
    mergePairs le rest (mergeRuns le (xs.length + ys.length) xs ys [] :: acc)

private def collapse {α : Type} (le : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [xs] => xs
  | 0, runs => runs.flatten
  | k+1, runs => collapse le k (mergePairs le runs [])

def stableSort {α : Type} (xs : List α) (le : α → α → Bool) :=
  collapse le xs.length (xs.map fun x => [x])

private structure Edge where
  src : Nat
  dst : Nat
  weight : Nat

private structure Chains where
  next : Array Nat
  prev : Array Nat
  head : Array Nat
  tail : Array Nat

/-- Join only a free tail and a free head. The two live endpoint entries
suffice to reject a cycle without relabelling the interior of either chain. -/
private def join (c : Chains) (e : Edge) : Chains :=
  let a := e.src
  let b := e.dst
  let n := c.next.size
  if c.next[a]! != n || c.prev[b]! != n || c.head[a]! == b then c else
  let h := c.head[a]!
  let t := c.tail[b]!
  ⟨c.next.set! a b,c.prev.set! b a,c.head.set! t h,c.tail.set! h t⟩

private def follow (next : Array Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k+1, b, acc =>
    if b < next.size then follow next k next[b]! (b :: acc) else acc

private def chainOrder (n : Nat) (edges : List Edge) : List Nat :=
  let ids := List.range n
  let free := Array.replicate n n
  let c := (stableSort edges (fun a b => a.weight >= b.weight)).foldl join
    ⟨free,free,ids.toArray,ids.toArray⟩
  (ids.foldl (fun acc b =>
    if c.prev[b]! == n then follow c.next n b acc else acc) []).reverse

/-- Visit a loop's remaining chains immediately after its header, before
returning to chains in the enclosing loop. Nested loops are expanded once. -/
private def expand (children : Array (List Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc | _, [], acc => acc.reverse
  | k+1, b::bs, acc => expand children k (children[b]! ++ bs) (b::acc)

private def groupLoops (flow : TreeScan.FlowFlat) (loops : Min.Loops) (bs : List Nat) :=
  let n := flow.bodies.size
  -- The dominator preorder visits an enclosing loop before any nested
  -- header. A fall in depth pops precisely the loops exited on this path.
  let stacks := flow.order.toList.foldl (init := Array.replicate n ([] : List Nat)) fun a i =>
    let b := i.toNat
    let parent := flow.idom[b]!.toNat
    let chain := a[parent]?.getD []
    let depth := loops.depth[b]!
    let outer := chain.drop (chain.length - (depth - (if loops.heads[b]! then 1 else 0)))
    a.set! b (if loops.heads[b]! then b :: outer else outer)
  let children := bs.reverse.foldl (init := Array.replicate (n+1) ([] : List Nat)) fun a b =>
    let chain := stacks[b]!
    let outer := if loops.heads[b]! then chain.drop 1 else chain
    a.modify (outer.headD n) (b :: ·)
  expand children n children[n]! []

private def score (h : ProfileHints) (loops : Min.Loops) (b t : Nat) (single : Bool) : Nat :=
  let base := 16 * min loops.depth[b]! loops.depth[t]! +
    (if single then 8 else 4) + (if t == b+1 then 2 else 0)
  match (h.edges[b]?.getD []).lookup t with
  | some count => count * 1024 + min base 1023
  | none =>
    match h.hits[t]? with
    | some count => min count (h.hits[b]?.getD count) * 1024 + min base 1023
    | none => base

/-- A direct predecessor that can only enter cold code belongs with it.
Each label enters the worklist at most once. Restrict propagation to
one- and two-way branches and respect a positive recorded hit count. -/
private def propagate (flow : TreeScan.FlowFlat) (h : ProfileHints) :
    Nat → List Nat → Array Bool → Array Bool
  | 0, _, rare | _, [], rare => rare
  | k+1, b::bs, rare =>
    let step := fun (acc : List Nat × Array Bool) (p : Nat) =>
      let (todo,r) := acc
      if p == 0 || r[p]! || h.hits[p]?.any (· > 0) then (todo,r) else
      match flow.bodies[p]!.getLast? with
      | some (.br ..) | some (.brCond ..) =>
        if flow.succ[p]!.all (fun t => r[t]!) then (p::todo,r.set! p true) else (todo,r)
      | _ => (todo,r)
    let (todo,r) := flow.pred[b]!.foldl step (bs,rare)
    propagate flow h k todo r

/-- Pettis–Hansen chain merging in descending frequency order. A table
ends a chain. Edges into a loop from outside can join its header, but a
latch cannot steal it from the preheader. Cold blocks form a stable tail. -/
def schedule (flow : TreeScan.FlowFlat) (loops : Min.Loops) (h : ProfileHints) : Plan :=
  let n := flow.bodies.size
  let ids := List.range n
  let rare := (ids.map fun i => cold h i flow.bodies[i]!).toArray
  let rare := propagate flow h n (ids.filter (fun b => rare[b]!)) rare
  let edges := ids.flatMap fun b =>
    let targets := match flow.bodies[b]!.getLast? with
      | some (.br ..) | some (.brCond ..) => flow.succ[b]!
      | _ => []
    targets.filterMap fun t =>
      if t == 0 || t == b || rare[b]! != rare[t]! ||
          (loops.heads[t]! && loops.depth[t]! ≤ loops.depth[b]!) then none
      else some (Edge.mk b t (score h loops b t (targets.length == 1)))
  let chains := chainOrder n edges
  let order := if loops.heads.toList.any id then groupLoops flow loops chains else chains
  let (coldBlocks,hotBlocks) := order.partition fun i => rare[i]!
  checked n (hotBlocks ++ coldBlocks).toArray

private def fit (n : Nat) (p : Plan) : Plan :=
  if p.size == n then p else identity n

private theorem fit_size (n : Nat) (p : Plan) : (fit n p).size = n := by
  unfold fit
  split
  · exact beq_iff_eq.mp (by assumption)
  · rfl

/-- Honor explicit profile placement. An invalid or stale permutation can
only select the identity order. Never interpret profile data as offsets. -/
def placement (fn : SinterFunc) (flow : TreeScan.FlowFlat) (points : TreeScan.Points)
    (slow : List UInt16) : Plan :=
  if fn.blocks.size ≤ 1 then identity fn.blocks.size
  else if !fn.nativeOrder.isEmpty then checked fn.blocks.size fn.nativeOrder
  else fit fn.blocks.size (schedule flow points.schedule.get.loops.get {slowCalls := slow})

def planFor (fn : SinterFunc) (profile : Option ProfileHints) : Plan :=
  let flow := TreeScan.analyze fn
  fit fn.blocks.size (schedule flow (Min.loops flow flow.toTree) (profile.getD {}))

def layoutFunc (fn : SinterFunc) (profile : Option ProfileHints) : SinterFunc :=
  {fn with nativeOrder := (planFor fn profile).ids}

/-- The attached physical order always fixes the entry and has a
two-sided inverse on all source labels, independently of the profile. -/
theorem layoutFunc_permutation (fn : SinterFunc) (h : Option ProfileHints) :
    valid fn.blocks.size (layoutFunc fn h).nativeOrder (planFor fn h).rank = true := by
  have size : (planFor fn h).size = fn.blocks.size := fit_size _ _
  exact size ▸ (planFor fn h).ok

def withOrders (m : SinterModule) (order : SinterFunc → Array Nat) :=
  {m with funcs := m.funcs.map fun (fn : SinterFunc) => {fn with nativeOrder := order fn}}

private def orders (m : SinterModule) (profile : SinterFunc → Option ProfileHints) (fn : SinterFunc) :=
  let h := (profile fn).getD {}
  (layoutFunc fn (some {h with slowCalls := slowCalls m (deps fn.blockSlices) ++ h.slowCalls})).nativeOrder

def layoutModule (m : SinterModule) (profile : SinterFunc → Option ProfileHints := fun _ => none) :=
  withOrders m (orders m profile)

private theorem order_wf (mods : Array SinterFunc) (f : SinterFunc) (xs : Array Nat) :
    checkFuncWf mods {f with nativeOrder := xs} = checkFuncWf mods f := by
  have ops : checkBlockOps mods {f with nativeOrder := xs} = checkBlockOps mods f := by
    funext ss
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      funext tok ds gs
      cases s <;> simp only [checkBlockOps,ih] <;> rfl
  have block : checkBlockWfSlice mods {f with nativeOrder := xs} = checkBlockWfSlice mods f := by
    funext i b ss ds
    simp only [checkBlockWfSlice,ops]
    rfl
  simp only [checkFuncWf,checkFuncSlices,block]
  rfl

theorem layoutFunc_wf (mods : Array SinterFunc) (f : SinterFunc) (h : Option ProfileHints) :
    checkFuncWf mods (layoutFunc f h) = checkFuncWf mods f := order_wf _ _ _

theorem withOrders_wf (m : SinterModule) (order : SinterFunc → Array Nat) :
    checkModuleWf (withOrders m order) = checkModuleWf m := by
  simp only [checkModuleWf,withOrders,Array.size_map,Array.toList_map,List.all_map,
    Function.comp_def,order_wf]
  congr 1
  apply congrArg (List.all m.funcs.toList)
  funext f
  apply Dce.wf_signatures
  · simp
  · intros
    simp

/-- Layout changes neither branch operands nor stack and snapshot labels.
In particular a call can cross arbitrarily many rescheduled procedures. -/
private theorem step (m : SinterModule) (order : SinterFunc → Array Nat) (s : ExecState) :
    stepState (withOrders m order) s = stepState m s := by
  simp only [stepState,stepWith,withOrders,Array.size_map,Array.getElem_map]
  rfl

theorem layout_steps (m : SinterModule) (order : SinterFunc → Array Nat)
    (fuel : Nat) (s : ExecState) :
    runSteps fuel (withOrders m order) s = runSteps fuel m s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih => simp only [runSteps,step,ih]

/-- Exact equality includes zero fuel, invalid inputs, traps and the
entire observation trace. No execution or WF check is replayed by layout. -/
theorem withOrders_sound (m : SinterModule) (order : SinterFunc → Array Nat)
    (fuel : Nat) (args : List UInt64) (arenas : Array ArenaView) :
    evalModule fuel (withOrders m order) args arenas = evalModule fuel m args arenas ∧
    Core.evalFunc fuel (withOrders m order) args arenas = Core.evalFunc fuel m args arenas ∧
    checkModuleWf (withOrders m order) = checkModuleWf m := by
  rw [Core.evalFunc_eq_evalModule,withOrders_wf]
  suffices evalModule fuel (withOrders m order) args arenas = evalModule fuel m args arenas from
    ⟨this,this,rfl⟩
  simp only [evalModule,layout_steps]
  simp only [withOrders,Array.size_map,Array.getElem_map]
  rfl

theorem layoutModule_wf (m : SinterModule) (profile : SinterFunc → Option ProfileHints) :
    checkModuleWf (layoutModule m profile) = checkModuleWf m :=
  withOrders_wf m (orders m profile)

theorem layoutFunc_sound (m : SinterModule) (profile : SinterFunc → Option ProfileHints)
    (fuel : Nat) (args : List UInt64) (arenas : Array ArenaView) :
    evalModule fuel (layoutModule m profile) args arenas = evalModule fuel m args arenas ∧
    Core.evalFunc fuel (layoutModule m profile) args arenas = Core.evalFunc fuel m args arenas ∧
    checkModuleWf (layoutModule m profile) = checkModuleWf m :=
  withOrders_sound m (orders m profile) fuel args arenas

end Sinter.Opt.CodeLayout
