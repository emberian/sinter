-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.SlotRewrite

/-! Representation inference for saturated closures. Equate values that must
share an ABI, including recursive edges, lexical jumps, and the fields of
values in the same component. A tag alone never identifies a type. -/
set_option autoImplicit false
namespace Sinter.Perceus.Defunc

private inductive Node where
  | localVar (fn x : Nat)
  | result (fn : Nat)
  | joinArg (fn j i : Nat)
  deriving Inhabited, BEq, Hashable

private abbrev Label := Nat × Nat -- target and capture count
private abbrev Forest := Std.HashMap Node Node

private def root (p : Forest) (x : Node) : Node :=
  go p.size x
where
  go : Nat → Node → Node
    | 0, v => v
    | k+1, v => match p[v]? with
      | some y => go k y
      | none => v

private structure App where
  fn : Nat
  dst : Nat
  clos : Node
  args : List AnfAtom

private structure Flow where
  parents : Forest := {}
  ranks : Std.HashMap Node Nat := {}
  moved : List Node := []
  fields : List (Node × Nat × Option Node) := []
  labels : List (Node × Label) := []
  captures : List (Node × List Node) := []
  calls : List App := []
  ordinary : List Node := []
  exposed : List Node := []
  next : Nat := 0

private abbrev Scan := StateT Flow Option

-- Compute both roots inside the update. Holding the previous forest in
-- the update closure forces a copy of the hash table on every union.
private def link (a b : Node) : Scan Unit :=
  modify fun s =>
    let x := root s.parents a
    let y := root s.parents b
    if x == y then s else
    -- Repeated links from one formal to successive actuals otherwise
    -- create a linear chain. A rank increase requires two equal ranks,
    -- so a root of rank r represents at least 2^r distinct nodes.
    let rx := s.ranks.getD x 0
    let ry := s.ranks.getD y 0
    if rx > ry then {s with parents := s.parents.insert y x, moved := y :: s.moved}
    else {s with parents := s.parents.insert x y
                 moved := x :: s.moved
                 ranks := if rx == ry then s.ranks.insert y (ry+1) else s.ranks}

private def ordinary (x : Node) : Scan Unit :=
  modify fun s => {s with ordinary := x :: s.ordinary}

private def expose (xs : List Node) : Scan Unit :=
  modify fun s => {s with exposed := xs ++ s.exposed}

private def node (f : Nat) : AnfAtom → Option Node
  | .var x => some (.localVar f x)
  | .scalar _ => none

private def assign (x : Node) : Option Node → Scan Unit
  | none => ordinary x
  | some y => link x y

private def fields (x : Node) (ys : List (Option Node)) : Scan Unit :=
  modify fun s => {s with fields := ys.zipIdx.map (fun (y,i) => (x,i,y)) ++ s.fields}

private def formals (i : Nat) (d : AnfFunDecl) :=
  d.params.map fun p => Node.localVar i p.1

private def connect (f : Nat) (ps : List Node) (args : List AnfAtom) : Scan Unit := do
  guard (ps.length == args.length)
  for (x,a) in ps.zip args do assign x (node f a)

private def scan (ds : Array AnfFunDecl) (layouts : Array FieldLayout) (f : Nat) :
    Nat → AnfExp → Scan Unit
  | 0, _ => failure
  | fuel+1, e => do
    let go := scan ds layouts f fuel
    let v := Node.localVar f
    let call := fun (z : Node) (g : Nat) (xs : List AnfAtom) => do
      let some d := ds[g]? | failure
      connect f (formals g d) xs
      link z (.result g)
    match e with
    | .ret a => assign (.result f) (node f a)
    | .tailCall g xs => call (.result f) g xs
    | .jmp j xs =>
      for (a,i) in xs.zipIdx do assign (.joinArg f j i) (node f a)
    | .jp j ps a b =>
      modify fun s => {s with next := max s.next (j+1)}
      for (x,i) in ps.zipIdx do link (.joinArg f j i) (v x)
      go a
      go b
    | .ifScalar c l r =>
      if let .var x := c then ordinary (v x)
      go l
      go r
    | .cases x alts fb =>
      ordinary (v x)
      for .mk _ _ ps b in alts do
        fields (v x) (ps.map fun y => some (v y))
        go b
      if let some b := fb then go b
    | .letVal x r b _ =>
      let z := v x
      match r with
      | .atom a => assign z (node f a)
      | .directCall g xs => call z g xs
      | .ctorBox _ xs =>
        ordinary z
        fields z (xs.map (node f))
      | .projField y i =>
        ordinary (v y)
        modify fun s => {s with fields := (v y,i,some z)::s.fields}
      | .mkPap g ar xs =>
        let some d := ds[g]? | failure
        guard (ar == d.params.length && xs.length < ar)
        connect f ((formals g d).take xs.length) xs
        -- Ordinary constructors can only scan tagged captures.
        if xs.any (fun | .var y => layouts[f]!.wide.contains y | _ => false) ||
            d.signature.wideResult || d.signature.returns.isSome ||
            d.params.any (fun p => layouts[g]!.wide.contains p.1) then
          ordinary z
        modify fun s => {s with
          labels := (z,g,xs.length)::s.labels
          captures := (z,xs.filterMap (node f))::s.captures}
      | .applyN (.var y) xs =>
        modify fun s => {s with calls := ⟨f,x,v y,xs⟩::s.calls}
      | .applyN .. | .reuseCtor .. => failure
      | _ =>
        -- Arrays, runtime state and opaque producers are ABI boundaries.
        let inputs := match r with
          | .runtimeCall _ xs | .mkArray xs => xs
          | .arraySetCow _ _ a | .arrayPushCow _ a | .arrayReplicate _ a => [a]
          | .prim _ a b => [a,b]
          | _ => []
        expose (z :: inputs.filterMap (node f))
      go b
    | _ => failure

private abbrev Groups := Std.HashMap Node (List Label)

-- The label order is observable in the generated dispatch. Keep that
-- order, using a separate index for first-insertion tests. In particular,
-- do not enumerate the index to assign constructor tags.
private abbrev Seen := Std.HashSet (Node × Label)

private def add (key : Node) (k : Label) (s : Groups × Seen) : Groups × Seen :=
  let (g,seen) := s
  let (hit,seen) := seen.containsThenInsert (key,k)
  let out := if hit then g else g.insert key (k :: g.getD key [])
  (out,seen)

private def groups (s : Flow) : Groups :=
  (s.labels.foldl (fun acc (x,k) => add (root s.parents x) k acc) (∅,∅)).1

private instance : LawfulBEq Node where
  rfl := by intro x; cases x <;> simp [BEq.beq, instBEqNode.beq]
  eq_of_beq := by
    intro x y h
    cases x <;> cases y <;> simp [BEq.beq, instBEqNode.beq] at h <;> simp_all

private def Agrees (s : Groups × Seen) : Prop :=
  ∀ x k, (x,k) ∈ s.2 ↔ k ∈ s.1.getD x []

private theorem add_agrees (s : Groups × Seen) (h : Agrees s) (key : Node) (k : Label) :
    Agrees (add key k s) := by
  rcases s with ⟨g,seen⟩
  intro x l
  simp only [add, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd,
    Std.HashSet.mem_insert, beq_iff_eq, Prod.mk.injEq]
  specialize h x l
  simp only at h
  split
  · next hit =>
      rw [← h]
      have had := Std.HashSet.contains_iff_mem.mp hit
      exact or_iff_right_of_imp (by rintro ⟨rfl,rfl⟩; exact had)
  · rw [Std.HashMap.getD_insert]
    by_cases eq : key = x
    · subst key
      simp [h, eq_comm]
    · simp [eq,h]

/-- The index permits skipping a scan, but never changes the order
    of first occurrences. A dispatch tag is an index in this list. -/
private theorem groups_order (s : Flow) (seed : Groups × Seen) (h : Agrees seed) :
    (s.labels.foldl (fun acc (x,k) => add (root s.parents x) k acc) seed).1 = s.labels.foldl (fun (out : Groups) (x,k) =>
      let key := root s.parents x
      let ks := out.getD key []
      if ks.contains k then out else out.insert key (k :: ks)) seed.1 := by
  induction s.labels generalizing seed with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨x,k⟩ := a
    simp only [List.foldl_cons]
    rw [ih _ (add_agrees _ h _ _)]
    rcases seed with ⟨g,seen⟩
    have hit := h (root s.parents x) k
    simp only at hit
    simp only [add,Std.HashSet.containsThenInsert_fst,Std.HashSet.contains_iff_mem,hit,
      List.contains_iff_mem]

private theorem groups_spec (s : Flow) :
    groups s = s.labels.foldl (fun (out : Groups) (x,k) =>
      let key := root s.parents x
      let ks := out.getD key []
      if ks.contains k then out else out.insert key (k :: ks)) ∅ :=
  groups_order s (∅,∅) (by intro _ _; simp)

private abbrev Fields := List (Node × Nat × Option Node)
private abbrev Slots := Std.HashMap (Node × Nat) (Option Node)
private abbrev Keys := Std.HashMap Node (List Nat)

/-- Only a class that lost its root can contribute new field equations.
Each slot already represents all the values assigned to it before the
merge. A scalar in a mixed slot has already marked that class ordinary.
Keep the original field edges separately for the escape analysis. -/
private def relocate (moved : List Node) (slots : Slots) (keys : Keys) : Fields := Id.run do
  let mut out := []
  for x in moved do
    for i in keys.getD x [] do
      out := (x,i,slots.getD (x,i) none) :: out
  return out

/-- A class only needs work when it gains a new connection. Retain
    uncalled labels and unresolved calls so a later merge can pair them. -/
private structure Bucket where
  labels : List Label := []
  apps : List App := []

/-- Given the internal equations, the two products traversed by
    `merge` below suffice, even if labels occur in both buckets.
    A relation can impose different obligations for each arity. -/
private theorem merge_coverage (old now : Bucket) (R : Label → App → Prop)
    (left : ∀ k ∈ old.labels, ∀ a ∈ old.apps, R k a)
    (right : ∀ k ∈ now.labels, ∀ a ∈ now.apps, R k a) :
    (∀ k ∈ old.labels ++ now.labels, ∀ a ∈ old.apps ++ now.apps, R k a) ↔
    (∀ k ∈ old.labels, ∀ a ∈ now.apps, R k a) ∧
    (∀ k ∈ now.labels, ∀ a ∈ old.apps, R k a) := by
  simp only [List.mem_append]
  constructor
  · exact fun all => ⟨fun k hk a ha => all k (.inl hk) a (.inr ha),
                       fun k hk a ha => all k (.inr hk) a (.inl ha)⟩
  · rintro ⟨toRight,toLeft⟩ k (hk|hk) a (ha|ha)
    · exact left k hk a ha
    · exact toRight k hk a ha
    · exact toLeft k hk a ha
    · exact right k hk a ha

private abbrev Index := Std.HashMap Node Bucket

/-- Every matching call must agree with every matching worker. Each
    argument which is a variable (and the result) can use one common
    representative for subsequent calls of the same shape. Scalar
    positions carry no value node, hence the mask is part of the key. -/
private def pair (ds : Array AnfFunDecl) (labels : List Label) (calls : List App) :
    Scan Unit := do
  if labels.isEmpty || calls.isEmpty then return
  let mut pivots : Std.HashMap (List Bool) (Option Label) := {}
  for a in calls do
    let mask := a.args.map fun | .var _ => true | .scalar _ => false
    let apply := fun (g,n) => do
      connect a.fn ((formals g ds[g]!).drop n) a.args
      link (.localVar a.fn a.dst) (.result g)
    match pivots[mask]? with
    | some (some pivot) => apply pivot
    | some none => pure ()
    | none =>
      let mut pivot := none
      for (g,n) in labels do
        if n + a.args.length == ds[g]!.params.length then
          apply (g,n)
          pivot := some (g,n)
      pivots := pivots.insert mask pivot

private def initial (s : Flow) : Index := Id.run do
  let mut index : Index := {}
  for (x,ks) in groups s do index := index.insert x {labels := ks}
  for a in s.calls do
    let x := root s.parents a.clos
    let b := index.getD x {}
    index := index.insert x {b with apps := a :: b.apps}
  return index

/-- Move each losing bucket directly to its final root for this round.
    Internal pairs have already been visited. Only pairs crossing the
    merge can introduce new equations. New unions enter the next round,
    just like the field equations. -/
private def merge (ds : Array AnfFunDecl) (parents : Forest) (moved : List Node)
    (index : Index) : Scan Index := do
  let mut pending := index
  for x in moved do
    let some old := pending[x]? | continue
    let y := root parents x
    pending := pending.erase x
    if let some now := pending[y]? then
      pair ds old.labels now.apps
      pair ds now.labels old.apps
      pending := pending.insert y ⟨old.labels ++ now.labels, old.apps ++ now.apps⟩
    else pending := pending.insert y old
  return pending

/-- Each round that continues merges two distinct classes of potential
    endpoints. A field equation uses only values in the scanned fields
    (relocation only copies them). A call equation uses an actual and
    formal, or a destination and result. Even with cyclic dataflow,
    there are at most this many endpoint occurrences, counting each
    formal and result once per declaration. Allow a final quiet round. -/
private def closureBudget (ds : Array AnfFunDecl) (s : Flow) : Nat :=
  let actuals := s.calls.foldl (fun n a => n + a.args.length + 1) 0
  let targets := ds.foldl (fun n d => n + d.params.length + 1) 0
  s.fields.length + actuals + targets + 1

/-- Resolve field aliases and the remaining arguments of dynamic calls
    together. Every changing round joins two previously separate classes. -/
private def close (ds : Array AnfFunDecl) : Nat → Fields → Slots → Keys → Option Index → Scan Unit
  | 0, _, _, _, _ => failure
  | fuel+1, pending, slots, keys, previous => do
    let s ← get
    let before := s.parents.size
    set {s with moved := []}
    let find := root s.parents
    let mut table := slots
    let mut indices := keys
    for (x,i,y) in pending do
      let owner := find x
      let key := (owner,i)
      match table[key]? with
      | some (some a) => assign a y
      | some none =>
        if let some b := y then
          ordinary b
          table := table.insert key y
      | none =>
        table := table.insert key y
        indices := indices.insert owner (i :: indices.getD owner [])
    let index ← match previous with
      | none => do
        let index := initial s
        for (_,b) in index do pair ds b.labels b.apps
        pure index
      | some index => merge ds s.parents s.moved index
    let moved := (← get).moved
    unless moved.isEmpty do
      -- A losing root acquires a parent exactly once. Never accept a
      -- partial solution if that progress invariant is broken.
      guard ((← get).parents.size > before)
      close ds fuel (relocate moved table indices) table indices (some index)

private def flood (es : List (Node × Node)) : Nat → Std.HashSet Node → Option (Std.HashSet Node)
  | 0, _ => none
  | fuel+1, seen => do
    let more := es.foldl (fun acc (x,y) => if acc.contains x then acc.insert y else acc) seen
    if more.size == seen.size then return seen
    flood es fuel more

private def select (ds : Array AnfFunDecl) (layouts : Array FieldLayout) (s : Flow) : Option Groups := do
  let find := root s.parents
  let sets := groups s
  let bad := (s.ordinary ++ s.exposed).map find
  let mut edges := s.fields.filterMap fun (x,_,y) => y.map fun w => (find x,find w)
  let mut openValues := s.exposed.map find
  let mut used : Std.HashSet Node := {}
  for a in s.calls do
    let key := find a.clos
    used := used.insert key
    let ks := sets[key]?.getD []
    if ks.isEmpty || ks.any (fun (g,n) =>
        n + a.args.length != ds[g]!.params.length ||
        layouts[g]!.wideResult || layouts[a.fn]!.wide.contains a.dst) then
      openValues := key :: openValues
    for x in Node.localVar a.fn a.dst :: a.args.filterMap (node a.fn) do
      edges := (key,find x)::edges
  -- An escaped closure exposes its captured values, remaining parameters
  -- and result, even if there is no application inside this module.
  for (x,g,_) in s.labels do
    let key := find x
    for y in Node.result g :: formals g ds[g]! do edges := (key,find y)::edges
  let escaped ← flood edges (edges.length + 1) (Std.HashSet.ofList openValues)
  let banned := Std.HashSet.ofList bad
  return sets.filter fun x ks =>
    used.contains x && !escaped.contains x && !banned.contains x && ks.length ≤ 8

private def fresh (n : Nat) : StateM Nat (List Nat) := do
  let base ← get
  set (base+n)
  return (List.range n).map (base + ·)

private def lowerDispatch : Nat → AnfExp → StateM Nat AnfExp
  | 0, e => pure e
  | fuel+1, e => do
    let go := lowerDispatch fuel
    match e with
    | .letVal x r b rep =>
      let k ← go b
      match r with
      | .papData i _ _ xs =>
        let rhs := if xs.isEmpty then AnfRhs.atom (.scalar i.toUInt64) else .ctorBox i xs
        return .letVal x rhs k rep
      | .dispatch labels (.var y) args =>
        let tail := match k with | .ret (.var z) => z == x | _ => false
        -- With one possible target the continuation has just one use.
        -- Keep its cases adjacent to the direct call for CPR, and let
        -- an enclosing reset reach constructors in that continuation.
        if let [(g,n)] := labels then
          let ps ← fresh n
          let xs := ps.map AnfAtom.var ++ args
          let arm := if tail then AnfExp.tailCall g xs else .letVal x (.directCall g xs) k rep
          return .cases y [.mk 0 (n == 0) ps arm] none
        let j ← get
        set (j+1)
        let arms ← labels.zipIdx.mapM fun ((g,n),i) => do
          let ps ← fresh n
          let xs := ps.map AnfAtom.var ++ args
          let tmp ← get
          set (tmp+1)
          let arm := if tail then AnfExp.tailCall g xs else
            .letVal tmp (.directCall g xs) (.jmp j [.var tmp])
          return AnfAlt.mk i.toUInt16 (n == 0) ps arm
        let dispatch := AnfExp.cases y arms none
        return if tail then dispatch else .jp j [x] k dispatch
      | _ => return .letVal x r k rep
    | .cases x alts fb =>
      return .cases x (← alts.mapM fun (.mk t sc ps b) => do return .mk t sc ps (← go b)) (← fb.mapM go)
    | .ifScalar a l r => return .ifScalar a (← go l) (← go r)
    | .jp j ps l r => return .jp j ps (← go l) (← go r)
    | _ => return e

/-- Seed ownership only for closure carriers and parents of captured
    fields. Borrowing a parent until after the recursive call would keep
    the entire continuation chain shared and defeat unique reset. -/
private def carriers (s : Flow) (chosen : Groups) : Std.HashSet Node := Id.run do
  -- Representation is shared by an entire flow class. Consumption is
  -- local to an occurrence. Other users of the same type (for example
  -- a read-only height query on a tree) must still be able to borrow.
  let converted := fun x => chosen.contains (root s.parents x)
  let applied := s.calls.filterMap fun a => if converted a.clos then some a.clos else none
  let mut kept := Std.HashSet.ofList applied
  for (x,ys) in s.captures do
    if converted x then
      for y in ys do kept := kept.insert y
  let mut result := Std.HashSet.ofList applied
  for (x,_,y) in s.fields do
    if y.any kept.contains then result := result.insert x
  return result

/-- On success the parameter modes are the lower bounds for subsequent
    borrow inference. Splitting workers copies these modes unchanged. -/
private def plan? (m : AnfModule) (exports : List Nat) (fuel : Nat) : Option SlotRewrite.Plan := do
  guard (LowerM.modHasApplyN m)
  let ds := m.funcs.toArray
  -- Capture and result checks share the same layout across call sites.
  let layouts := ds.map AnfFunDecl.layout
  let act : Scan Unit := do
    for (d,f) in m.funcs.zipIdx do
      if f == m.entryFunc || exports.contains f then expose (.result f :: formals f d)
      scan ds layouts f fuel d.body
    let s ← get
    close ds (closureBudget ds s) s.fields {} {} none
  let (_,s) ← act.run {}
  let chosen ← select ds layouts s
  guard (!chosen.isEmpty)
  let consumed := carriers s chosen
  return {rule := fun f _ =>
    let d := ds[f]!
    {labels := fun x => chosen[root s.parents (.localVar f x)]?.getD []
     next := max s.next (Inline.ceilingDecl d)
     mode := fun x _ =>
       let owns := consumed.contains (.localVar f x) &&
         !layouts[f]!.wide.contains x && !layouts[f]!.scalarParams.contains x
       if owns then .owned else .borrowed}}

def prepare? (m : AnfModule) (exports : List Nat) (fuel : Nat) : Option AnfModule :=
  (plan? m exports fuel).map (fun p => SlotRewrite.run p m)

theorem prepare?_sound {m out : AnfModule} {exports : List Nat} {fuel : Nat}
    (ok : prepare? m exports fuel = some out) (n : Nat) (args : List PureVal) (v : PureVal)
    (eval : evalPureModule n m args = some v) : evalPureModule n out args = some v := by
  obtain ⟨plan,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact SlotRewrite.sound plan m n args v eval

/-- Lower the closed label sets to ordinary cases and direct calls before
    ownership inference can insert any retains around the captures. -/
def lower (m : AnfModule) : AnfModule :=
  {m with funcs := m.funcs.map fun d =>
    let (body,next) := (lowerDispatch (Inline.depth d.body + 1) d.body).run (Inline.ceilingDecl d)
    {d with body, nextFreshId := next}}

def run (m : AnfModule) (exports : List Nat) (fuel : Nat := 512) : AnfModule :=
  (prepare? m exports fuel).getD m

end Sinter.Perceus.Defunc
