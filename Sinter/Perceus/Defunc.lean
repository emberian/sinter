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

private def scan (ds : Array AnfFunDecl) (f : Nat) (layout : FieldLayout) :
    Nat → AnfExp → Scan Unit
  | 0, _ => failure
  | fuel+1, e => do
    let go := scan ds f layout fuel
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
        if xs.any (fun | .var y => layout.wide.contains y | _ => false) ||
            d.signature.wideResult || d.signature.returns.isSome ||
            d.params.any (fun p => d.layout.wide.contains p.1) then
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

private def groups (s : Flow) : Groups := Id.run do
  let mut out : Groups := {}
  for (x,k) in s.labels do
    let id := root s.parents x
    let ks := out[id]?.getD []
    if !ks.contains k then out := out.insert id (k :: ks)
  return out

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

/-- Resolve field aliases and the remaining arguments of dynamic calls
    together. Every changing round joins two previously separate classes. -/
private def close (ds : Array AnfFunDecl) : Nat → Fields → Slots → Keys → Scan Unit
  | 0, _, _, _ => failure
  | fuel+1, pending, slots, keys => do
    let s ← get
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
    let sets := groups s
    -- Calls of the same arity and scalar mask constrain the same set
    -- of formals. Connect the first call to all matching workers and
    -- subsequent calls to one of them. Each variable and the result
    -- are then in the same classes as in the full Cartesian product.
    -- A scalar carries no node, so its position must agree as well.
    let mut pivots : Std.HashMap (Node × List Bool) (Option Label) := {}
    for a in s.calls do
      let cls := find a.clos
      let mask := a.args.map fun | .var _ => true | .scalar _ => false
      let key := (cls,mask)
      let apply := fun (g,n) => do
        connect a.fn ((formals g ds[g]!).drop n) a.args
        link (.localVar a.fn a.dst) (.result g)
      match pivots[key]? with
      | some (some pivot) => apply pivot
      | some none => pure ()
      | none =>
        let mut pivot := none
        for (g,n) in sets[cls]?.getD [] do
          if n + a.args.length == ds[g]!.params.length then
            apply (g,n)
            pivot := some (g,n)
        pivots := pivots.insert key pivot
    let moved := (← get).moved
    unless moved.isEmpty do
      close ds fuel (relocate moved table indices) table indices

private def flood (es : List (Node × Node)) : Nat → Std.HashSet Node → Option (Std.HashSet Node)
  | 0, _ => none
  | fuel+1, seen => do
    let more := es.foldl (fun acc (x,y) => if acc.contains x then acc.insert y else acc) seen
    if more.size == seen.size then return seen
    flood es fuel more

private def select (ds : Array AnfFunDecl) (s : Flow) : Option Groups := do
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
        ds[g]!.layout.wideResult || ds[a.fn]!.layout.wide.contains a.dst) then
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
  let act : Scan Unit := do
    for (d,f) in m.funcs.zipIdx do
      if f == m.entryFunc || exports.contains f then expose (.result f :: formals f d)
      scan ds f d.layout fuel d.body
    close ds 128 (← get).fields {} {}
  let (_,s) ← act.run {}
  let chosen ← select ds s
  guard (!chosen.isEmpty)
  let consumed := carriers s chosen
  return {rule := fun f _ =>
    let d := ds[f]!
    {labels := fun x => chosen[root s.parents (.localVar f x)]?.getD []
     next := max s.next (Inline.ceilingDecl d)
     mode := fun x _ =>
       let owns := consumed.contains (.localVar f x) &&
         !d.layout.wide.contains x && !d.layout.scalarParams.contains x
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
