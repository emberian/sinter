-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.RepIso
import Sinter.Perceus.CprUnbox
import Sinter.Perceus.ObservationFoldWorker
import Sinter.Perceus.ObservationVirtual

/-! Scalar replacement before ownership inference. The input is closed-slot
    Join-ANF. A ref is usable only through a checked operation or a direct
    edge with one distinguished formal. An edit is committed together with
    all its reachable workers, including every back edge. -/
set_option autoImplicit false
namespace Sinter.Core.MonadUnbox
open Perceus

/-- The emitter clears the physical slot on take. Keep vacancy distinct
    from an occupied cell containing the tagged value zero. -/
def transfer {α : Type} (unit : α) : RefOp → Option α → List α → Option (α × Option α)
  | .get, some old, [] => some (old,some old)
  | .take, some old, [] => some (old,none)
  | .put, none, [v] => some (unit,some v)
  | .set, some _, [v] => some (unit,some v)
  | .swap, some old, [v] => some (old,some v)
  | _,_,_ => none

/-- Refinement of the emitter's cell instruction sequences. The caller
    contributes the new edge, if any. The live count afterwards consists
    of the outside edges, the new cell contents and the returned snapshot.
    Zero is the vacant word and is never a heap address. -/
theorem transfer_conserves (op : RefOp) (p outside : Nat) (hp : p ≠ 0)
    (slot : Option Nat) (args : List Nat) (res : Nat) (next : Option Nat)
    (ok : transfer 0 op slot args = some (res,next)) :
    let edge := RefOp.edge p
    let old := slot.getD 0
    let new := args.headD 0
    RefOp.run p new op.steps ⟨old,outside + edge old + edge new⟩ =
      some ⟨next.getD 0,outside + edge (next.getD 0) + edge res⟩ := by
  have zero : RefOp.edge p 0 = 0 := by simp [RefOp.edge,Ne.symm hp]
  cases args with
  | nil =>
    cases op <;> cases slot <;> simp [transfer] at ok
    all_goals obtain ⟨rfl,rfl⟩ := ok; simp [RefOp.steps,RefOp.run,zero]
  | cons v vs =>
    cases vs <;> cases op <;> cases slot <;> simp [transfer] at ok
    all_goals
      obtain ⟨rfl,rfl⟩ := ok
      simp [RefOp.steps,RefOp.run,zero,Nat.add_right_comm]
      <;> first | omega | (split <;> simp <;> omega)

/-- The symbolic instruction selected on ANF atoms commutes with
    reading those atoms in any environment, also for pointer payloads. -/
theorem transfer_map {α β : Type} (f : α → β) (unit : α) (op : RefOp)
    (s : Option α) (xs : List α) :
    transfer (f unit) op (s.map f) (xs.map f) =
    (transfer unit op s xs).map (fun (a,t) => (f a,t.map f)) := by
  cases xs with
  | nil => cases op <;> cases s <;> rfl
  | cons _ xs => cases xs <;> cases op <;> cases s <;> rfl

/-- The result selected by promotion agrees with the concrete evaluator.
    The steps discharge exactly the cell's RC obligations before the
    operation releases its incoming handle. -/
theorem transfer_evalRef (h : RcHeap) (fuel addr rc : Nat) (op : RefOp)
    (s : Option RcVal) (xs : List RcVal) (v : RcVal) (t : Option RcVal)
    (live : h.getCell addr = .live (rc+1) (.ctor refObjTag s.toList))
    (ok : transfer (.scalar 0) op s xs = some (v,t)) :
    h.evalRef fuel op (.ptr addr :: xs) = (do
      let next ← h.refSteps fuel addr (rc+1) (s.getD (.scalar 0))
        (xs.headD (.scalar 0)) op.steps
      return (v,← next.dropVal fuel (.ptr addr))) := by
  cases xs with
  | nil =>
    cases op <;> cases s <;> simp [transfer] at ok
    all_goals obtain ⟨rfl,rfl⟩ := ok; simp [RcHeap.evalRef,live]
  | cons _ xs =>
    cases xs <;> cases op <;> cases s <;> simp [transfer] at ok
    all_goals obtain ⟨rfl,rfl⟩ := ok; simp [RcHeap.evalRef,live]

private abbrev Key := Nat × Nat
private structure Build where
  next : Nat
  base : Nat
  keys : Array Key := #[]

private abbrev Edit := StateT Build Option
private def fresh : Edit Nat := do
  let s ← get
  set {s with next := s.next+1}
  return s.next

/-- Reserve the target before visiting its body, so recursive uses share
    one signature. Clone only reachable (function, ref position) pairs. -/
private def target (g i : Nat) : Edit Nat := do
  let s ← get
  let idx := s.keys.idxOf (g,i)
  if idx == s.keys.size then
    guard (s.base + idx < 65535)
    set {s with keys := s.keys.push (g,i)}
  return s.base + idx

private structure Scope where
  refs : List Nat
  value : Option AnfAtom
  joins : List (Nat × Bool × Option Nat) := []
  worker : Bool := false

private def Scope.alias (c : Scope) : AnfAtom → Bool
  | .var x => c.refs.contains x
  | _ => false

private def Scope.valid (c : Scope) (xs : List Nat) : Bool :=
  xs.all fun x => !c.refs.contains x && !(c.value.any (atomTouchesVar x))

/-- Propose one forwarded formal from the entry edge. The rewriter
    checks this choice again at *every* incoming edge, including jumps
    out of a nested continuation and recursive jumps via the formal. -/
private def incoming (j : Nat) : Nat → Scope → AnfExp → Option Nat
  | 0,_,_ => none
  | fuel+1,c,e =>
    let go := incoming j fuel c
    match e with
    | .jmp i xs => if j == i then xs.findIdx? c.alias else none
    | .letVal x (.atom a) b _ =>
      if c.alias a then incoming j fuel {c with refs := x::c.refs} b else go b
    | .letVal _ _ b _ => go b
    | .jp i _ l r => if i == j then none else go r <|> go l
    | .ifScalar _ l r => go l <|> go r
    | .cases _ as d => as.findSome? (fun (.mk _ _ _ b) => go b) <|> d.bind go
    | _ => none

private def edge (c : Scope) (g : Nat) (args : List AnfAtom) :
    Edit (Nat × List AnfAtom) := do
  let some a := c.value | failure
  let [i] := args.zipIdx.filterMap fun (v,i) => if c.alias v then some i else none
    | failure
  return (← target g i, args.set i a)

private def finish (c : Scope) (a : AnfAtom) : Edit AnfExp := do
  guard (!c.alias a)
  if !c.worker then return .ret a
  let some s := c.value | failure
  let pair ← fresh
  return .letVal pair (.ctorBox 0 [a,s]) (.ret (.var pair))

private def call (c : Scope) (g : Nat) (args : List AnfAtom) (x : Nat)
    (k : Scope → Edit AnfExp) : Edit AnfExp := do
  let (f,as) ← edge c g args
  let pair ← fresh
  let state ← fresh
  let body ← k {c with value := some (.var state)}
  return .letVal pair (.directCall f as) (.cases pair [.mk 0 false [x,state] body] none)

private def thread : Nat → Scope → AnfExp → Edit AnfExp
  | 0,_,_ => failure
  | fuel+1,c,e => do
    let go := thread fuel
    match e with
    | .ret a => finish c a
    | .letVal x r b rep =>
      guard (c.valid [x])
      match r with
      | .atom a =>
        if c.alias a then return ← go {c with refs := x::c.refs} b
      | .runtimeCall (.ref op) (cell::args) =>
        if c.alias cell then
          guard (!args.any c.alias && !rep.wide)
          let some (v,s) := transfer (.scalar 0) op c.value args | failure
          return .letVal x (.atom v) (← go {c with value := s} b) rep
      | .directCall g args =>
        if args.any c.alias then
          guard (!rep.wide)
          return ← call c g args x (fun ctx => go ctx b)
      | _ => pure ()
      guard (!c.refs.any (fun y => rhsTouchesVar y r))
      return .letVal x r (← go c b) rep
    | .tailCall g args =>
      if args.any c.alias then
        if c.worker then
          let (f,as) ← edge c g args
          return .tailCall f as
        let x ← fresh
        return ← call c g args x (fun _ => pure (.ret (.var x)))
      if !c.worker then return e
      let x ← fresh
      return .letVal x (.directCall g args) (← finish c (.var x))
    | .ifScalar a l r =>
      guard (!c.alias a)
      return .ifScalar a (← go c l) (← go c r)
    | .cases x alts fb =>
      guard (!c.refs.contains x)
      let arms ← alts.mapM fun (.mk t sc ps b) => do
        guard (c.valid ps)
        return AnfAlt.mk t sc ps (← go c b)
      return .cases x arms (← fb.mapM (go c))
    | .jp j ps u b =>
      guard (c.valid ps && ps.length < 255)
      let via := incoming j fuel c b
      let ctx := {c with joins := (j,c.value.isSome,via)::c.joins}
      let slot ← fresh
      let (formals,refs) ← match via with
        | none => pure (ps,c.refs)
        | some i => do
          let some x := ps[i]? | failure
          pure (ps.eraseIdx i,x::c.refs)
      let params := if c.value.isSome then formals ++ [slot] else formals
      let body ← go {ctx with refs,value := c.value.map fun _ => .var slot} u
      return .jp j params body (← go ctx b)
    | .jmp j args =>
      let some (full,via) := c.joins.lookup j | do
        guard (!args.any c.alias)
        return e
      guard (full == c.value.isSome && args.findIdx? c.alias == via)
      let actuals := match via with | some i => args.eraseIdx i | none => args
      guard (!actuals.any c.alias)
      return .jmp j (actuals ++ c.value.toList)
    | _ => failure

private def privateBody (fuel : Nat) (c : Scope) (e : AnfExp) : Edit AnfExp :=
  fun s =>
    match (thread fuel c e).run s with
    | some (b,t) => if c.refs.any (fun x => expMentionsVar x b) then none else some (b,t)
    | none => none

/-- The removed binder is absent even from closures, indirect arguments,
    stores, defaults and back edges of a committed body. -/
private theorem privateBody_no_escape {fuel c e st out st'}
    (h : (privateBody fuel c e).run st = some (out,st')) :
    ∀ x ∈ c.refs, expMentionsVar x out = false := by
  unfold StateT.run privateBody at h
  split at h
  · split at h
    · contradiction
    next clean =>
      cases h
      simpa [List.any_eq_true] using clean
  · contradiction

private def complete (ds : Array AnfFunDecl) (st : Build) (done : Array AnfFunDecl) :
    Nat → Option (Array AnfFunDecl)
  | 0 => none
  | fuel+1 => do
    let some (g,i) := st.keys[done.size]? | return done
    let d ← ds[g]?
    let (cell,_) ← d.params[i]?
    guard (!d.signature.wideResult && d.signature.returns.isNone &&
      !(d.signature.rep cell).wide)
    let slot := Inline.ceilingDecl d
    let ctx : Scope := {refs := [cell],value := some (.var slot),worker := true}
    let (body,next) ← (privateBody (Inline.depth d.body + 1) ctx d.body).run
      {st with next := slot + 1}
    let worker := {d with
      name := d.name ++ "$ref" ++ toString i
      origin := d.origin.map (·.child "ref" i)
      params := d.params.set i (slot,.owned)
      signature := {d.signature with result := .scannedPtr 0}
      body, nextFreshId := next.next}
    complete ds next (done.push worker) fuel

private structure Output where
  next : Nat
  extra : Array AnfFunDecl := #[]

private def rewrite (ds : Array AnfFunDecl) :
    Nat → AnfExp → StateM Output AnfExp
  | 0,e => pure e
  | fuel+1,e => do
    let go := rewrite ds fuel
    match e with
    | .letVal x r b rep =>
      let b ← go b
      if let .runtimeCall (.ref .new) [v] := r then
        let state ← get
        let ctx : Scope := {refs := [x],value := some v}
        let build : Build := {next := state.next,base := ds.size + state.extra.size}
        if let some (body,st) := (privateBody (Inline.depth b + 1) ctx b).run build then
          if let some extra := complete ds st #[] (ds.size * 8 + 1) then
            set (Output.mk st.next (state.extra ++ extra))
            return body
      return .letVal x r b rep
    | .ifScalar a l r => return .ifScalar a (← go l) (← go r)
    | .jp j ps u b => return .jp j ps (← go u) (← go b)
    | .cases x alts fb =>
      let arms ← alts.mapM fun (.mk t sc ps b) => do return AnfAlt.mk t sc ps (← go b)
      return .cases x arms (← fb.mapM go)
    | _ => return e

mutual
private def allocates : AnfExp → Bool
  | .letVal _ (.runtimeCall (.ref .new) _) _ _ => true
  | .letVal _ _ b _ => allocates b
  | .jp _ _ a b | .ifScalar _ a b => allocates a || allocates b
  | .cases _ as d => allocatesArm as || (match d with | none => false | some b => allocates b)
  | _ => false
private def allocatesArm : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => allocates b || allocatesArm as
end

/-- Specialization is opt-in per allocation. The original declaration at
    every callable index remains available to unknown clients. -/
def promoteLocalRefs (m : AnfModule) : AnfModule := Id.run do
  if !m.funcs.any (allocates ·.body) then return m
  let ds := m.funcs.toArray
  let mut extra := #[]
  let mut out := #[]
  for d in ds do
    if allocates d.body then
      let (body,s) := (rewrite ds (Inline.depth d.body + 1) d.body).run
        {next := Inline.ceilingDecl d,extra}
      extra := s.extra
      out := out.push {d with body,nextFreshId := s.next}
    else out := out.push d
  return {m with funcs := (out ++ extra).toList}

/-! Constructed results. Each forwarding component must agree on the
    representation for every shared discriminant. A consuming (non-tail)
    edge uses its callee's own decoder, even in a mutual recursion. -/

private abbrev Products := List (Nat × UInt16 × List AnfAtom)

private def forget (env : Products) (xs : List Nat) : Products :=
  env.filter fun (x,_,fs) => !xs.contains x && !xs.any fun y => fs.any (atomTouchesVar y)

/-- Only open a product when the same constructor and width are proved
    available at every producer. Never infer a shape from a projection. -/
private def expand (tag : UInt16) (index : Nat) (splitSum : Bool) :
    Nat → Products → AnfExp → StateT (Option Nat) Option AnfExp
  | 0,_,_ => failure
  | fuel+1,env,e => do
    let go := expand tag index splitSum fuel
    match e with
    | .letVal x (.returnFields t xs) b rep =>
      if t != tag then return e
      let some (.var v) := xs[index]? | failure
      let some (inner,fs) := env.lookup v | failure
      if splitSum then
        let [a] := fs | failure
        guard (inner ≤ 1)
        set (some 1)
        return .letVal x (.returnFields inner (a::xs.tail)) b .tagged63
      guard (inner == 0)
      guard (fs.length >= 2 && fs.length ≤ ReturnABI.width)
      let width := (← get).getD fs.length
      let some words := (RepIso.ctor 0 width).splice (xs.take index) fs (xs.drop (index+1))
        | failure
      set (some width)
      return .letVal x (.returnFields t words) b rep
    | .letVal x rhs b rep =>
      let next := forget env [x]
      let next := match rhs with
        | .ctorBox t fs =>
          if rep.rawCount == 0 && !fs.any (atomTouchesVar x) then (x,t,fs)::next else next
        | .atom (.var y) =>
          match next.lookup y with | some fs => (x,fs)::next | none => next
        | _ => next
      let body ← go next b
      if let .ctorBox .. := rhs then
        if !expMentionsVar x body then return body
      return .letVal x rhs body rep
    | .ifScalar a l r => return .ifScalar a (← go env l) (← go env r)
    | .jp j ps u b => return .jp j ps (← go (forget env ps) u) (← go env b)
    | .cases x alts fb =>
      let arms ← alts.mapM fun (.mk t sc ps b) => do
        return AnfAlt.mk t sc ps (← go (forget env ps) b)
      return .cases x arms (← fb.mapM (go env))
    | _ => return e

private def widen (s : ResultShape) (step : CprUnbox.Expansion) : Option ResultShape := do
  let arms ← s.arms.mapM fun a => do
    if a.tag != step.tag then return a
    guard (step.index < a.size - a.raw)
    let fields := a.fields.take step.index ++ List.replicate step.width (.scannedPtr 0) ++
      a.fields.drop (step.index+1)
    return {a with fields}
  let width := arms.foldl (fun n a => max n a.size) 0
  let words := if s.tagged then width else width - 1
  guard (words ≤ ReturnABI.width)
  return {s with arms,words}

private structure Family where
  members : List (Nat × AnfFunDecl)
  steps : List CprUnbox.Expansion := []
  splitSum : Bool := false

private def attempt (family : Family) (tag : UInt16) (index : Nat) : Option Family := do
  let visit : StateT (Option Nat) Option (List (Nat × AnfFunDecl)) := family.members.mapM fun (i,d) => do
    let body ← expand tag index false (Inline.depth d.body + 1) [] d.body
    return (i,{d with body})
  let (members,some width) ← visit.run none | none
  let step : CprUnbox.Expansion := ⟨tag,index,width⟩
  let members ← members.mapM fun (i,d) => do
    let s ← d.signature.returns
    let shape ← widen s step
    return (i,{d with signature := {d.signature with returns := some shape}})
  return ⟨members,family.steps ++ [step],false⟩

/-- Distribute a sum in the first field over the state. In particular,
    an EIO failure still carries the current state of a promoted ref.
    All direct and forwarding exits must agree on this convention. -/
private def distribute (family : Family) : Option Family := do
  let members ← family.members.mapM fun (i,d) => do
    let s ← d.signature.returns
    let [a] := s.arms | none
    guard (!s.tagged && a.tag == 0 && a.raw == 0 &&
      2 ≤ a.size && a.size ≤ ReturnABI.width)
    let (body,_) ← (expand 0 0 true (Inline.depth d.body+1) [] d.body).run none
    let shape := {s with arms := [a,{a with tag := 1}],tagged := true,words := a.size}
    return (i,{d with body,signature := {d.signature with returns := some shape,result := .tagged63}})
  return {family with members,splitSum := true}

mutual
private def forwards : AnfExp → List Nat
  | .tailCall g _ => [g]
  | .letVal x (.directCall g _) (.ret (.var y)) _ => if x == y then [g] else []
  | .letVal _ _ b _ => forwards b
  | .jp _ _ a b | .ifScalar _ a b => forwards a ++ forwards b
  | .cases _ as d => armForwards as ++ (match d with | some b => forwards b | none => [])
  | _ => []
private def armForwards : List AnfAlt → List Nat
  | [] => []
  | .mk _ _ _ b :: as => forwards b ++ armForwards as
end

private def conventions (ds : Array AnfFunDecl) : List (List Nat) := Id.run do
  let mut graph : Inline.Graph := Array.replicate ds.size []
  for (d,i) in ds.zipIdx do
    if d.signature.returns.isSome then
      for j in forwards d.body do
        if ds[j]?.any (·.signature.returns.isSome) then
          graph := graph.modify i (j :: ·)
          graph := graph.modify j (i :: ·)
  return (Inline.components graph).filter fun xs => xs.any fun i => ds[i]!.signature.returns.isSome

/-- Open products in either arm of a binary sum, including both ForInStep
    exits. Revisit the same index after a splice, since the first child
    can itself be a product. A failed attempt advances past one leaf.
    Each success consumes at least one more physical return word. -/
private def openProducts (start : Family) (tag : UInt16) : Family := Id.run do
  let mut family := start
  -- The leading field of an ordinary product is often a reusable
  -- container returned alongside a result. Keep its shell unless a
  -- discriminant establishes a sum convention for this family.
  let sum := tag != 0 || start.members.any fun (_,d) =>
    d.signature.returns.any (·.tagged)
  let mut index := if sum then 0 else 1
  for _ in List.range (2 * (ReturnABI.width + 1)) do
    let room := family.members.any fun (_,d) =>
      d.signature.returns.any fun s => s.arms.any fun a =>
        a.tag == tag && index < a.size - a.raw &&
          a.size < ReturnABI.width + (if s.tagged then 0 else 1)
    unless room do break
    match attempt family tag index with
    | some next => family := next
    | none => index := index + 1
  return family

def lowerResults? (m : AnfModule) (isRefWorker : Nat → Bool := fun _ => false) :
    Option AnfModule := do
  if !m.funcs.any (·.signature.returns.isSome) then return m
  let ds := m.funcs.toArray
  let mut out := ds
  let mut decoders := Array.replicate ds.size none
  for ids in conventions ds do
    let members := ids.map fun i => (i,ds[i]!)
    let mut family := openProducts (openProducts {members} 0) 1
    -- A unary constructor inside an arbitrary product does not imply
    -- a monadic action. Distributing it can destroy a reusable shell.
    if members.any (fun (_,d) => d.signature.returns.any fun s => s.boxedEntry.any isRefWorker) then
      family := (distribute family).getD family
    if family.splitSum || !family.steps.isEmpty then
      for (i,d) in family.members do
        let s ← ds[i]!.signature.returns
        decoders := decoders.set! i (some (CprUnbox.Decoder.mk s family.splitSum family.steps))
        out := out.set! i d
  CprUnbox.lowerWith? {m with funcs := out.toList} decoders

/-- A call can grow the incoming stack area once at the wrapper. Inside a
    tail cycle, every edge must fit the slots already supplied by the caller.
    This also checks trips through an unspecialized member of the SCC. -/
def stackFits (m : AnfModule) : Bool :=
  let ds := m.funcs.toArray
  let g := ds.map fun d => forwards d.body
  (Inline.components g).all fun ids =>
    ids.all fun i => g[i]!.all fun j =>
      !ids.contains j || ds[j]!.params.length ≤ max 5 ds[i]!.params.length

/-- A closed call table cannot invoke an input PAP. This is also true
    when it forwards arbitrary input fields to a return or to a join,
    which the general higher-order taint analysis conservatively refuses. -/
private theorem closedIndependent (m : AnfModule) (entry : m.entryFunc < m.funcs.length)
    (safe : SpecConstr.ClosedTable m.funcs) : Specialize.Hybrid.Independent m := by
  intro extra xs
  let ds := m.funcs
  let os := ds ++ extra
  have extend (fw : Bool) (n : Nat) :
      SpecConstr.Originals ds os fw n n ∧ SpecConstr.Kept ds os fw n n := by
    induction n with
    | zero => exact ⟨SpecConstr.original_zero _ _ _ _,SpecConstr.kept_zero _ _ _ _⟩
    | succ n ih =>
      have keep := SpecConstr.kept_succ ih.1 ih.2 (Nat.lt_succ_self _)
      refine ⟨?_,keep⟩
      intro i j lim g lt args
      have hd := List.getElem?_eq_getElem lt
      have ho : os[g]? = some ds[g] := PrivateSlots.prefixLookup hd extra
      rw [TailModMonoid.invoke_some hd,TailModMonoid.invoke_some ho]
      split
      · exact (keep _ _ lim).1 _ [] _ (List.all_eq_true.mp safe _ (List.getElem_mem lt)) (by simp)
      · exact TailModMonoid.same _ _
  funext n
  have fwd (v) : TailModMonoid.invoke ds n m.entryFunc xs = some v →
      TailModMonoid.invoke os n m.entryFunc xs = some v :=
    (extend true n).1 n n ⟨Nat.le_refl _,Nat.le_refl _⟩ _ entry xs v
  have rev (v) : TailModMonoid.invoke os n m.entryFunc xs = some v →
      TailModMonoid.invoke ds n m.entryFunc xs = some v :=
    (extend false n).1 n n ⟨Nat.le_refl _,Nat.le_refl _⟩ _ entry xs v
  change TailModMonoid.invoke ds n m.entryFunc xs = TailModMonoid.invoke os n m.entryFunc xs
  cases h : TailModMonoid.invoke ds n m.entryFunc xs with
  | some v => exact (fwd v h).symm
  | none =>
    cases k : TailModMonoid.invoke os n m.entryFunc xs with
    | none => rfl
    | some v => exact h.symm.trans (rev v k)

/-- Restrict the wider budget to constructor arguments of recursive
    procedures. Hybrid checks its substitution equation at every call and
    closes the entire worker table before linking it. -/
def flattenParameters (m : AnfModule) (isRefWorker : Nat → Bool := fun _ => false) :
    Specialize.Bundle m := Id.run do
  let original : Specialize.Bundle m := ⟨m,[],fun _ _ => Iff.rfl⟩
  let graph := (m.funcs.map fun d => Inline.edges d.body).toArray
  let loops := VarBits.ofList <| (Inline.components graph).flatMap fun
    | [i] => if graph[i]!.contains i then [i] else []
    | ids => ids
  let sites := m.funcs.any fun d => (SpecConstr.scan 0 [] d.body).calls.any fun (g,hs) =>
    loops.contains g && hs.any fun | .box 0 n => n ≥ 2 | _ => false
  if !sites then return original
  -- Do not turn a product edit into another round of PAP or sum
  -- specialization. The ordinary specializer already covers narrow
  -- calls. Revisit those only for a new ref worker or multiple records
  -- (e.g. the reader context and the state) on the same edge.
  let pick := fun (w : Specialize.Key) =>
    let products := w.pattern.countP fun | .box 0 fs => fs.length ≥ 2 | _ => false
    loops.contains w.fn && products > 0 &&
      (w.arity > max 5 w.pattern.length || isRefWorker w.fn || products ≥ 2) &&
      w.pattern.all fun | .box 0 _ | .ref _ | .lit _ => true | _ => false
  let l : Specialize.Limits := {fuseCases := true,depth := 1,onlyRedirects := true}
  let plan := if h : m.entryFunc < m.funcs.length ∧
      m.funcs.all (fun d => TailModMonoid.closed m.funcs.length d.body) = true then
      Specialize.Hybrid.buildUsing? m l pick 8 (closedIndependent m h.1 h.2)
    else Specialize.Hybrid.build? m l pick 8
  let some b := plan | return original
  if b.out.funcs.length > 65535 || !stackFits b.out then return original
  return b

theorem flattenParameters_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (flattenParameters m).out xs = some v) :=
  (flattenParameters m).sound xs v

private def prepare (m : AnfModule) : AnfModule × (Nat → Bool) :=
  let start := m.funcs.length
  let m := if m.funcs.any (allocates ·.body) then
      -- The first sweep opens the loop header. Only then is the product
      -- visible on every jump to an enclosing result continuation.
      let l : Specialize.Limits := {fuseCases := true}
      Specialize.simplify (Specialize.simplify (promoteLocalRefs m) l) l
    else m
  let stop := m.funcs.length
  let isRef := fun i => decide (start ≤ i ∧ i < stop)
  let b := flattenParameters m isRef
  let keys := b.keys.toArray
  let ref := fun i => start < stop && (isRef i || keys[i]?.any (fun w => isRef w.fn))
  ({b.out with funcs := b.out.funcs.map AnfFunDecl.closeSlots},ref)

def run (m : AnfModule) (fuel : Nat := 512) : AnfModule :=
  let (base,ref) := prepare m
  let base := ObservationFoldWorker.run base
  -- Expose the consumers while constructor fields are still available.
  let base := ObservationVirtual.run base
  let workers := CprUnbox.run base fuel
  (lowerResults? workers ref <|> CprUnbox.lower? workers).getD base

end Sinter.Core.MonadUnbox
