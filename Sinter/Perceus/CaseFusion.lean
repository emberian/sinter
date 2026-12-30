-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Inline

/-! Fuse a constructor producer with a case continuation before RC insertion.
    Only syntactically known heads permit dispatch. Freshen copied binders
    and use the caller's lexical environment when resuming a continuation. -/
set_option autoImplicit false
namespace Sinter.Perceus.CaseFusion

abbrev Names := List (Nat × Nat)
abbrev Facts := List (Nat × AnfRhs)

/-- A deferred one-parameter case consumes values at the producing edges.
    A normal join retains its lexical identity, including back-edges. -/
inductive Target where
  | normal (id : Nat)
  | consume (x : Nat) (body : AnfExp) (names : Names)
  deriving Inhabited

structure Scope where
  names : Names := []
  joins : List (Nat × Target) := []
  layout : FieldLayout := {}
  deriving Inhabited

structure Frame where
  scope : Scope
  dst : Nat
  rest : AnfExp
  deriving Inhabited

structure Build where
  next : Nat
  layout : FieldLayout
  left : Nat := 1800
  changes : Nat := 0
  flat : Bool := false
  deriving Inhabited

abbrev M := StateT Build Option

private def tick : M Unit := do
  guard ((← get).left > 0)
  modify fun st => {st with left := st.left - 1}

private def changed : M Unit :=
  modify fun st => {st with changes := st.changes + 1}

private def fresh : M Nat := do
  let st ← get
  set {st with next := st.next + 1}
  return st.next

private def binder (s : Scope) (x : Nat) : M Nat := do
  let y ← fresh
  let l := s.layout
  modify fun st =>
    let out := st.layout
    {st with layout := {out with
      rawCounts := match l.rawCounts.lookup x with
        | some n => (y,n)::out.rawCounts
        | none => out.rawCounts
      wide := if l.wide.contains x then y::out.wide else out.wide
      rawReads := if l.rawReads.contains x then y::out.rawReads else out.rawReads
      scalarParams := if l.scalarParams.contains x then y::out.scalarParams else out.scalarParams}}
  return y

private def name (s : Scope) (x : Nat) : M Nat := do
  let some y := s.names.lookup x | failure
  return y

private def atom (s : Scope) : AnfAtom → M AnfAtom
  | .var x => return .var (← name s x)
  | a => pure a

private def rename (s : Scope) : AnfRhs → M AnfRhs
  | .atom a => return .atom (← atom s a)
  | .prim op a b => return .prim op (← atom s a) (← atom s b)
  | .ctorBox t xs => return .ctorBox t (← xs.mapM (atom s))
  | .mkPap f n xs => return .mkPap f n (← xs.mapM (atom s))
  | .applyN a xs => return .applyN (← atom s a) (← xs.mapM (atom s))
  | .directCall f xs => return .directCall f (← xs.mapM (atom s))
  | .projField x i => return .projField (← name s x) i
  | .mkArray xs => return .mkArray (← xs.mapM (atom s))
  | .arrayReserve a => return .arrayReserve (← atom s a)
  | .arrayReplicate a b => return .arrayReplicate (← atom s a) (← atom s b)
  | .arrayLen x => return .arrayLen (← name s x)
  | .arrayGet x a d => return .arrayGet (← name s x) (← atom s a) d
  | .arraySwapCow x i j => return .arraySwapCow (← name s x) (← atom s i) (← atom s j)
  | .arraySetCow x a b => return .arraySetCow (← name s x) (← atom s a) (← atom s b)
  | .arrayPushCow x a => return .arrayPushCow (← name s x) (← atom s a)
  | .runtimeCall op xs => return .runtimeCall op (← xs.mapM (atom s))
  | .reuseCtor .. => failure

private def head? (facts : Facts) : AnfAtom → Option AnfRhs
  | .var x => facts.lookup x
  | .scalar n => some (.atom (.scalar n))

/-- Matching uses tag, scalar/boxed representation and field count, in order. -/
def select (tag : UInt16) (n : Nat) : List AnfAlt → Option (List Nat × AnfExp)
  | [] => none
  | .mk t sc xs e :: rest =>
    if !sc && tag == t && xs.length == n then some (xs,e) else select tag n rest

private def scalarArm (v : UInt64) : List AnfAlt → Option AnfExp
  | [] => none
  | .mk t sc xs e :: rest =>
    if sc && v == t.toUInt64 && xs.isEmpty then some e else scalarArm v rest

/-- Expose saturated PAPs even through a chain of atom aliases. -/
private def simplify (ds : Array AnfFunDecl) (flat : Bool) (fs : Facts) : AnfRhs → AnfRhs
  | r@(.applyN a xs) => Id.run do
    let some (.mkPap f ar caps) := head? fs a | return r
    let some d := ds[f]? | return r
    let args := caps ++ xs
    if ar != d.params.length then return r
    -- A lifted continuation can compute with raw fields internally
    -- while its captures, arguments and result all use the boxed ABI.
    -- Only eliminate a fully saturated closure with that same ABI.
    if !d.layout.isEmpty && (!flat || args.length != ar || d.layout.wideResult ||
        d.params.any (fun p => d.layout.wide.contains p.1)) then return r
    if args.length < ar then return .mkPap f ar args
    return if args.length == ar then .directCall f args else r
  | r@(.projField x i) => Id.run do
    let some (.ctorBox _ vs) := fs.lookup x | return r
    let some v := vs[i]? | return r
    return .atom v
  | r => r

private def resultBox : AnfExp → Bool
  | .letVal x (.ctorBox ..) (.ret (.var y)) => x == y
  | .letVal _ _ b => resultBox b
  | .ifScalar _ l r => resultBox l || resultBox r
  | _ => false

/-- A short-circuiting producer has a single continuing path. When
    consumed by a case, every failure can jump to the same continuation
    and the final constructor can also disappear. -/
private def optionProducer : AnfExp → Bool
  | .letVal x (.ctorBox 1 [_]) (.ret (.var y)) => x == y
  | .letVal _ _ b => optionProducer b
  | .cases _ [.mk 0 true [] (.ret (.scalar 0)), .mk 1 false [_] b] none => optionProducer b
  | _ => false

private def bindsClosure : AnfExp → Bool
  | .letVal _ (.mkPap ..) _ => true
  | .letVal _ _ b => bindsClosure b
  | _ => false

private def consumes (x : Nat) : AnfExp → Bool
  | .cases y .. | .letVal _ (.applyN (.var y) _) _ => x == y
  | _ => false

/-- A small straight-line record producer can feed a flat store directly.
    Retain the layout when freshening its projections and arithmetic. -/
private def recordKernel : Nat → AnfExp → Bool
  | n+1, .letVal x (.ctorBox ..) (.ret (.var y)) => x == y
  | n+1, .letVal _ (.prim ..) b | n+1, .letVal _ (.projField ..) b
  | n+1, .letVal _ (.ctorBox ..) b | n+1, .letVal _ (.atom ..) b => recordKernel n b
  | _, _ => false

/-- Look for a projection of an actual record argument near the entry
    of the callee. This also exposes field reads in consumers that
    branch after examining the row, such as intersection predicates. -/
private def projectsRecord (xs : List Nat) : Nat → AnfExp → Bool
  | n+1, .letVal v r b =>
    (match r with | .projField x _ => xs.contains x | _ => false) ||
      projectsRecord (xs.erase v) n b
  | _, _ => false

private def shouldInline (flat : Bool) (fs : Facts) (args : List AnfAtom) (d : AnfFunDecl)
    (fromPap inCase : Bool) : Bool := Id.run do
  if d.params.length != args.length then return false
  let known := args.map (head? fs)
  if !d.layout.isEmpty then
    if !flat then return false
    let records := (d.params.zip known).filterMap fun
      | ((x,_),some (.ctorBox ..)) => some x
      | _ => none
    return !records.isEmpty && (recordKernel 48 d.body || (fromPap && Inline.depth d.body <= 64) ||
      (projectsRecord records 16 d.body && Inline.depth d.body <= 112))
  if let .cases x .. := d.body then
    let some i := (d.params.map Prod.fst).idxOf? x | return false
    match known[i]?.join with
    | some (.ctorBox ..) | some (.atom (.scalar _)) => return true
    | _ => pure ()
  let depth := Inline.depth d.body
  if inCase && depth ≤ 64 && optionProducer d.body then return true
  let small := depth ≤ 28
  return small && (fromPap || (inCase && bindsClosure d.body) || resultBox d.body ||
    known.any (fun | some (.mkPap ..) => true | _ => false))

private def bind (s : Scope) (x : Nat) (y : Nat) : Scope :=
  {s with names := (x,y)::s.names}

/-- Actual atoms are already evaluated. Keep scalar immediates named when
    substituting for an object operand such as a scrutinee. -/
private def params (s : Scope) (fs : Facts) (xs : List Nat) (args : List AnfAtom)
    (k : Scope → Facts → M AnfExp) : M AnfExp := do
  match xs,args with
  | [],[] => k s fs
  | x::xs, .var y::vs =>
    guard (s.layout.wide.contains x == (← get).layout.wide.contains y)
    params (bind s x y) fs xs vs k
  | x::xs, a@(.scalar _)::vs =>
    let y ← binder s x
    let b ← params (bind s x y) ((y,.atom a)::fs) xs vs k
    return if expMentionsVar y b then .letVal y (.atom a) b else b
  | _,_ => failure

private def keep (x : Nat) (r : AnfRhs) (b : AnfExp) : AnfExp :=
  match r with
  | .ctorBox .. | .mkPap .. | .atom .. =>
    if expMentionsVar x b then .letVal x r b else b
  | _ => .letVal x r b

private def record (fs : Facts) (y : Nat) (r : AnfRhs) : Facts :=
  match r with
  | .ctorBox .. | .mkPap .. | .atom (.scalar _) => (y,r)::fs
  | _ => fs

private def visit (ds : Array AnfFunDecl) :
    Nat → Facts → Scope → AnfExp → List Frame → M AnfExp
  | 0, _, _, _, _ => failure
  | fuel+1, fs, s, e, k => do
    tick
    let go := visit ds fuel
    match e with
    | .ret a =>
      let v ← atom s a
      match k with
      | [] => return .ret v
      | c::ks =>
        params c.scope fs [c.dst] [v] fun s' fs' => go fs' s' c.rest ks
    | .letVal x r b =>
      -- Keep a shared continuation outside an inlined case producer.
      -- The result must be absent from the continuation itself.
      if let .jp j ps jb inner := b then
        if consumes x inner && !expMentionsVar x jb then
          return ← go fs s (.jp j ps jb (.letVal x r inner)) k
      let raw ← rename s r
      -- Over-application first calls the saturated worker. Its result
      -- may itself be a PAP. Avoid materializing either closure.
      if let .applyN c args := r then
        if let some (.mkPap f ar caps) := head? fs (← atom s c) then
          if caps.length < ar && ar < caps.length + args.length &&
              ds[f]?.any (fun d => d.params.length == ar && d.layout.isEmpty) then
            let tmp := max (← fresh) (max (Inline.ceiling b + 1) ((s.names.map Prod.fst).foldr max 0 + 1))
            let n := ar - caps.length
            return ← go fs s (.letVal tmp (.applyN c (args.take n))
              (.letVal x (.applyN (.var tmp) (args.drop n)) b)) k
      let rhs := simplify ds (← get).flat fs raw
      if raw != rhs then changed
      if let .directCall f args := rhs then
        let some d := ds[f]? | failure
        if shouldInline (← get).flat fs args d (match raw with | .applyN .. => true | _ => false) (consumes x b) then
          let k' := match b with
            | .ret (.var y) => if x == y then k else ⟨s,x,b⟩::k
            | _ => ⟨s,x,b⟩::k
          return ← params {layout := d.layout} fs (d.params.map Prod.fst) args
            fun s' fs' => go fs' s' d.body k'
      if let .atom (.var v) := rhs then
        if s.layout.wide.contains x == (← get).layout.wide.contains v then
          return ← go fs (bind s x v) b k
      let y ← binder s x
      let fs' := if (← get).flat || s.layout.rawCount x == 0 then record fs y rhs else fs
      let b' ← go fs' (bind s x y) b k
      return keep y rhs b'
    | .ifScalar a l r =>
      let c ← atom s a
      return .ifScalar c (← go fs s l k) (← go fs s r k)
    | .cases x alts fallback =>
      let y ← name s x
      let miss := fun _ : Unit => do
        let some b := fallback | failure
        go fs s b k
      match fs.lookup y with
      | some (.ctorBox t vs) =>
        changed
        let some (ps,b) := select t vs.length alts | miss ()
        params s fs ps vs fun s' fs' => go fs' s' b k
      | some (.atom (.scalar v)) =>
        changed
        let some b := scalarArm v alts | miss ()
        go fs s b k
      | _ =>
        let arms ← alts.mapM fun (.mk t sc ps b) => do
          let ys ← ps.mapM (binder s)
          let b' ← go fs {s with names := ps.zip ys ++ s.names} b k
          pure (AnfAlt.mk t sc ys b')
        return .cases y arms (← fallback.mapM fun b => go fs s b k)
    | .jp j ps jb b =>
      if let [x] := ps then
        if consumes x jb then
            -- The lexical join environment saved below excludes this
            -- target. A recursive use aborts the edit conservatively.
            let target := Target.consume x jb s.names
            return ← go fs {s with joins := (j,target)::s.joins} b k
      let id ← fresh
      let ys ← ps.mapM (binder s)
      let scope := {s with joins := (j,.normal id)::s.joins}
      return .jp id ys (← go fs {scope with names := ps.zip ys ++ s.names} jb k)
        (← go fs scope b k)
    | .jmp j args =>
      let vs ← args.mapM (atom s)
      let (_, (key,target)::outer) := s.joins.span (fun p => p.1 != j) | failure
      guard (key == j)
      match target with
      | .normal id => return .jmp id vs
      | .consume x body names =>
        guard (!outer.any (·.1 == j))
        params {s with names, joins := outer} fs [x] vs fun s' fs' => go fs' s' body k
    | .tailCall f args =>
      if k.isEmpty then return .tailCall f (← args.mapM (atom s))
      let x ← fresh
      go fs s (.letVal x (.directCall f args) (.ret (.var x))) k
    | _ => failure

mutual
private def hasFlat : AnfExp → Bool
  | .letVal _ (.runtimeCall (.flat ..) _) _ => true
  | .letVal _ _ b => hasFlat b
  | .ifScalar _ a b | .jp _ _ a b => hasFlat a || hasFlat b
  | .cases _ arms none => flatArms arms
  | .cases _ arms (some b) => flatArms arms || hasFlat b
  | _ => false
private def flatArms : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: rest => hasFlat b || flatArms rest
end

mutual
private def nodes : AnfExp → Nat
  | .letVal _ _ b | .drop _ b | .dup _ b | .dropReuse _ b | .reset _ _ _ _ b => 1 + nodes b
  | .jp _ _ l r | .ifScalar _ l r => 1 + nodes l + nodes r
  | .cases _ arms d => 1 + armNodes arms + (match d with | some b => nodes b | none => 0)
  | _ => 1
private def armNodes : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ b :: as => nodes b + armNodes as
end

private def edit (ds : Array AnfFunDecl) (d : AnfFunDecl) : AnfFunDecl := Id.run do
  let names := d.params.map fun p => (p.1,p.1)
  let init : Build := {next := Inline.ceilingDecl d, layout := d.layout, flat := hasFlat d.body}
  let some (body,st) := (visit ds 380 [] {names,layout := d.layout} d.body []).run init
    | return d
  if st.changes == 0 || Inline.depth body > 190 then return d
  -- A shallow case tree can still copy the rest of the caller into
  -- every arm. Count the actual residual code after dead box removal.
  let before := nodes d.body
  -- Allow small pipelines to fuse a chain of short producers.
  if nodes body > max 96 (before + before / 2) then return d
  return {d with body, nextFreshId := st.next, layout := st.layout}

def fuse (m : AnfModule) : AnfModule :=
  let ds := m.funcs.toArray
  {m with funcs := m.funcs.map (edit ds)}

end Sinter.Perceus.CaseFusion
