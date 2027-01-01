-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Inline
import Sinter.Perceus.AlphaHygiene

/-! Push a unary, raw-word observation into a recursive constructor.
Only adjacent single-use sites in closed ANF can acquire a private worker.
The materializing producer and the original observer remain available.
This is a restricted structural recognizer before ownership elaboration. -/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationFoldWorker

/-- What does the continuation do with this producer's answer? The old
    producer stays available whenever the answer escapes or has other uses. -/
structure Request where
  producer : Nat
  observe : Nat
  deriving Repr, DecidableEq, Inhabited

/-- This experiment allows a pure scalar fold to move through a pure
    construction. The recursive hypothesis is an answer, never the tree. -/
structure Plan where
  request : Request
  worker : AnfFunDecl
  inputSlots : List Nat
  sourceArity : Nat
  deriving Inhabited

private structure Rule where
  key : Request
  slot : Nat
  branches : List AnfAlt
  arity : Nat
  offset : Nat
  stride : Nat
  result : SlotRep

private def arm? (r : Rule) (tag : UInt16) (scalar : Bool) :
    Option (List Nat × AnfExp) := do
  let .mk _ _ ps b ← r.branches.find? (fun (.mk t sc _ _) => t == tag && sc == scalar)
  return (ps,b)

private def leaf? (r : Rule) (n : UInt64) : Option AnfAtom := do
  guard (n ≤ 65535)
  let ([], .ret (.scalar answer)) ← arm? r n.toUInt16 true | none
  return .scalar answer

private def known (xs : List Nat) (a : AnfAtom) := !xs.any fun x => atomTouchesVar x a

private def supply (r : Rule) (seen : List Nat) (fields : List (Nat × AnfAtom))
    (subresults : List Nat) (recursive : Bool) (a : AnfAtom) : Option AnfAtom := do
  match a with
  | .scalar _ => guard (!recursive); return a
  | .var x =>
    if let some arg := fields.lookup x then
      if recursive then
        match arg with
        | .var y => guard (subresults.contains y); return arg
        | .scalar n => return ← leaf? r n
      else
        guard (known subresults arg)
        return arg
    guard (!recursive && seen.contains x)
    return .var (r.offset+x)

/-- Interpret the observer's constructor arm using only supplied answers.
    An attempt to inspect the original subtree as well as its answer fails.
    No residual boxes, unknown calls, effects or partially handled cases. -/
private def answer (r : Rule) (fields : List (Nat × AnfAtom)) (subresults : List Nat) :
    List Nat → AnfExp → Option AnfExp
  | seen, .ret a => return .ret (← supply r seen fields subresults false a)
  | seen, .tailCall g [a] => do
    guard (g == r.key.observe)
    return .ret (← supply r seen fields subresults true a)
  | seen, .letVal x rhs b rep => do
    guard (rep.wide || rep == .tagged63)
    let use := supply r seen fields subresults
    let v ← match rhs with
      | .atom a => do pure (AnfRhs.atom (← use false a))
      | .prim op a b => do pure (.prim op (← use false a) (← use false b))
      | .directCall g [a] => do
        guard (g == r.key.observe && rep == r.result)
        pure (.atom (← use true a))
      | _ => none
    return .letVal (r.offset+x) v (← answer r fields subresults (x::seen) b) rep
  | _,_ => none

/-- Propagate the same question through a recursive knot. Each recursive
    producer call still executes exactly once. Only its result changes. -/
private def push (r : Rule) : List Nat → AnfExp → Option AnfExp
  | _, .ret (.scalar n) => return .ret (← leaf? r n)
  | xs, .letVal x (.ctorBox tag args) (.ret (.var y)) rep => do
    guard (x == y && rep == .scannedPtr 0 && !args.isEmpty)
    guard (args.all fun | .var y => xs.contains y | .scalar _ => true)
    let (ps,body) ← arm? r tag false
    guard (ps.length == args.length)
    answer {r with offset := r.offset + x*r.stride} (ps.zip args) xs [] body
  | xs, .letVal x rhs b rep => do
    guard (!xs.any fun y => rhsTouchesVar y rhs)
    match rhs with
    | .atom .. | .prim .. =>
      let test := match rhs with
        | .prim .eq .. | .prim .lt .. | .prim .le .. => true
        | _ => false
      guard (rep.wide || rep == .tagged63 || test)
      return .letVal x rhs (← push r xs b) rep
    | .directCall g args =>
      guard (g == r.key.producer && args.length == r.arity && rep == .scannedPtr 0)
      return .letVal x (.directCall r.slot args) (← push r (x::xs) b) r.result
    | _ => none
  | xs, .ifScalar a l b => do
    guard (known xs a)
    return .ifScalar a (← push r xs l) (← push r xs b)
  | _,_ => none

/-- Keep the control tests and every recursive call in this phase. A
    parameter needed only for the same parameter of the next activation
    can disappear. Start with no requested arguments, close over all
    exits and tests, and check the fixed point before changing the ABI. -/
def select {α : Type} (keep : List Nat) (xs : List α) : List α :=
  xs.zipIdx.filterMap fun (x,i) => if keep.contains i then some x else none

private def slice (self : Nat) (keep : List Nat) : AnfExp → AnfExp
  | .letVal x rhs k rep =>
    let b := slice self keep k
    match rhs with
    | .directCall g args =>
      .letVal x (.directCall g (if g == self then select keep args else args)) b rep
    | .atom .. | .prim .. => if expMentionsVar x b then .letVal x rhs b rep else b
    | _ => .letVal x rhs b rep
  | .ifScalar a l r => .ifScalar a (slice self keep l) (slice self keep r)
  | e => e

/-- Identical expressions in one straight-line region. This is legal
    only inside the restricted computation produced by push. A call is
    shared after a dominating evaluation has returned, never speculated.
    Equality includes the physical register convention. -/
private def share (self : Nat) (rename : Nat → Nat)
    (seen : List (AnfRhs × SlotRep × Nat)) : AnfExp → AnfExp
  | .letVal x rhs b rep =>
    let r := Inline.renameRhs rename rhs
    let eligible := match r with
      | .prim .. | .atom .. => true
      | .directCall g _ => g == self
      | _ => false
    let prior := if eligible then seen.find? (fun (a,t,_) => a == r && rep == t) else none
    match prior with
    | some (_,_,y) => share self (fun v => if v == x then y else rename v) seen b
    | none => .letVal x r (share self rename ((r,rep,x)::seen) b) rep
  | .ifScalar a l r =>
    .ifScalar (Inline.renameAtom rename a) (share self rename seen l) (share self rename seen r)
  | .ret a => .ret (Inline.renameAtom rename a)
  | e => e

private def minimal (slot : Nat) (d : AnfFunDecl) : List Nat × AnfFunDecl := Id.run do
  let original := (List.range d.params.length,d)
  -- No movement of releases, pointer ownership or implicit conversions.
  if !d.params.all (fun (x,_) => (d.layout.rep x).wide) then return original
  let mut keep := []
  for _ in List.range (d.params.length + 1) do
    let body := slice slot keep d.body
    let live := d.params.zipIdx.filterMap fun ((x,_),i) =>
      if expMentionsVar x body then some i else none
    if live == keep then
      let body := share slot id [] body
      let params := select keep d.params
      let slots := d.signature.slots.filter fun (x,_,_) =>
        !(d.params.map Prod.fst).contains x || (params.map Prod.fst).contains x
      return (keep,{d with params,body,signature := {d.signature with slots}})
    keep := live
  return original

def derive? (ds : Array AnfFunDecl) (q : Request) (slot : Nat) : Option Plan := do
  let p ← ds[q.producer]?
  let c ← ds[q.observe]?
  guard (q.producer != q.observe && slot ≥ ds.size && p.signature.returns.isNone &&
    p.signature.result == .scannedPtr 0 && c.signature.returns.isNone &&
    (c.signature.result == .rawWord 32 || c.signature.result == .rawWord 64))
  guard (p.params.length ≤ 5 && !p.params.isEmpty && p.paramReps.all (·.wide) &&
    (Inline.edges p.body).contains q.producer && (Inline.edges c.body).contains q.observe)
  guard (Inline.ceilingDecl p ≤ 128 && Inline.ceilingDecl c ≤ 128)
  let [(x,_)] := c.params | none
  let .cases y as none := c.body | none
  guard (x == y && c.layout.rep x == .scannedPtr 0 && NoShadowDecl p && NoShadowDecl c)
  let r : Rule := ⟨q,slot,as,p.params.length,Inline.ceilingDecl p + 1, Inline.ceilingDecl c + 1,c.signature.result⟩
  let body ← push r [] p.body
  let d := {p with name := p.name ++ "$observe" ++ toString q.observe,
                   signature := {p.signature with result := c.signature.result},
                   body, origin := p.origin.map (·.child "fold" q.observe), nextFreshId := Inline.ceiling body + 1}
  let (keep,worker) := minimal slot d
  -- Bound case-arm duplication and the numeric offset used to keep
  -- inserted binders distinct. Leave headroom for ownership lowering.
  guard (Inline.depth worker.body ≤ 160 && Inline.ceilingDecl worker ≤ 1024)
  guard (NoShadowDecl worker && !keep.isEmpty)
  return ⟨q,worker,keep,p.params.length⟩

private abbrev M := StateM (Array Plan)

private def site (ds : Array AnfFunDecl) (g h : Nat) (args : List AnfAtom)
    (rep : SlotRep) : M (Option AnfRhs) := do
  let jobs ← get
  let q := Request.mk g h
  let i := jobs.findIdx (·.request == q)
  let slot := ds.size+i
  if slot ≥ 65535 || i ≥ 16 then return none
  let some plan := jobs[i]? <|> derive? ds q slot | return none
  if plan.sourceArity != args.length || plan.worker.signature.result != rep then return none
  if i == jobs.size then set (jobs.push plan)
  return some (.directCall slot (select plan.inputSlots args))

private def visit (ds : Array AnfFunDecl) : Nat → AnfExp → M AnfExp
  | 0,e => pure e
  | n+1,e => do
    let go := visit ds n
    match e with
    | .letVal x r b rep =>
      if let .directCall g args := r then
        if let .letVal y (.directCall h [.var a]) k out := b then
          if rep == .scannedPtr 0 && x == a && x != y && !expMentionsVar x k then
            if let some call ← site ds g h args out then
              return .letVal y call (← go k) out
      return .letVal x r (← go b) rep
    | .jp j ps l b => return .jp j ps (← go l) (← go b)
    | .ifScalar a l b => return .ifScalar a (← go l) (← go b)
    | .cases x as fb =>
      let arms ← as.mapM fun (.mk t sc ps b) => do return AnfAlt.mk t sc ps (← go b)
      return .cases x arms (← fb.mapM go)
    | _ => return e

def run (m : AnfModule) : AnfModule := Id.run do
  let ds := m.funcs.toArray
  if ds.size > 512 || !m.funcs.all (fun d => TailModMonoid.closed ds.size d.body) then return m
  let work : M (List AnfFunDecl) := m.funcs.mapM fun d => do
    if !NoShadowDecl d then return d
    return {d with body := ← visit ds 256 d.body}
  let (roots,jobs) := work.run #[]
  if jobs.isEmpty then return m
  return {m with funcs := roots ++ jobs.toList.map Plan.worker}

end Sinter.Perceus.ObservationFoldWorker
