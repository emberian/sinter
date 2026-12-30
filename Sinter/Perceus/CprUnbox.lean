-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Inline

/-! Constructed result analysis after inlining and before ownership inference.
    Public indices and indirect calls keep the boxed convention. A worker
    consumes its result operands exactly like a constructor, with no shell.
    Each consuming branch binds all live and discarded payload fields so
    ordinary Perceus liveness accounts for every owned reference. -/
set_option autoImplicit false
namespace Sinter.Perceus.CprUnbox

private structure Arm where
  tag : UInt16
  size : Nat
  raw : Nat
  deriving BEq, Inhabited, Repr

private structure Summary where
  arms : List Arm := []
  forwards : List Nat := []
  deriving Inhabited

private def merge (a b : Summary) : Summary :=
  ⟨(a.arms ++ b.arms).eraseDups, (a.forwards ++ b.forwards).eraseDups⟩

private def summarize (l : FieldLayout) : Nat → AnfExp → Option Summary
  | 0, _ => none
  | fuel+1, e => do
    let go := summarize l fuel
    match e with
    | .ret (.scalar n) =>
      guard (n < 65536)
      return {arms := [⟨n.toUInt16,0,0⟩]}
    | .letVal x (.ctorBox t xs) (.ret (.var y)) =>
      guard (x == y && !xs.isEmpty && l.rawCount x ≤ xs.length)
      return {arms := [⟨t,xs.length,l.rawCount x⟩]}
    | .letVal x (.directCall g _) (.ret (.var y)) =>
      guard (x == y)
      return {forwards := [g]}
    | .tailCall g _ => return {forwards := [g]}
    | .letVal _ _ b => go b
    | .jmp .. => return {}
    | .jp _ _ a b | .ifScalar _ a b => return merge (← go a) (← go b)
    | .cases _ alts fb =>
      let init ← match fb with | some b => go b | none => pure {}
      alts.foldlM (fun s (.mk _ _ _ b) => do return merge s (← go b)) init
    | _ => none

private structure Shape where
  arms : List Arm
  tagged : Bool
  words : Nat
  deriving Inhabited

private def Shape.rawFirst (s : Shape) : Bool :=
  !s.tagged && s.arms.head!.raw == s.arms.head!.size

/-- Traverse the entire forwarding cone, including mutually recursive
    workers. A cycle without any constructed exit supplies no evidence. -/
private def infer (rows : Array (Option Summary)) (f : Nat) : Option Shape := do
  let s ← visit (rows.size + 1) [] [f] {}
  let n := s.arms.length
  let width := s.arms.foldl (fun w a => max w a.size) 0
  guard (0 < n && n ≤ 4 && (s.arms.map (·.tag)).eraseDups.length == n)
  let tagged := n != 1 || width == 0
  let words := if tagged then width else width - 1
  guard (words ≤ ReturnABI.width)
  return ⟨s.arms,tagged,words⟩
where
  visit : Nat → List Nat → List Nat → Summary → Option Summary
    | _, _, [], s => some s
    | 0, _, _, _ => none
    | k+1, seen, i::is, s => do
      let some r ← rows[i]? | none
      let seen := i::seen
      let more := r.forwards.filter fun g => !seen.contains g && !is.contains g
      visit k seen (more ++ is) (merge s r)

private structure Plan where
  index : Nat
  shape : Shape
  deriving Inhabited

/-- Declaration indices are dense. Store one optional plan per declaration
    so lookup has the same reduction path in the kernel and in native code. -/
private structure Plans where
  rows : Array (Option Plan)
  size : Nat := 0

private def Plans.get? (p : Plans) (i : Nat) : Option Plan := p.rows[i]?.join

private def Plans.insert (p : Plans) (i : Nat) (v : Plan) : Plans :=
  { rows := p.rows.set! i (some v), size := p.size + 1 }

private structure Build where
  next : Nat
  layout : FieldLayout

private abbrev Edit := StateT Build Option

private def fresh (wide : Bool := false) : Edit Nat := do
  let st ← get
  let l := st.layout
  set {st with next := st.next+1, layout := if wide then {l with wide := st.next :: l.wide} else l}
  return st.next

private def rawCount (x n : Nat) : Edit Unit := do
  if n != 0 then modify fun s =>
    {s with layout := {s.layout with rawCounts := (x,n) :: s.layout.rawCounts}}

private structure Saved where
  primary : Nat
  slots : List Nat
  shape : Shape

private def reserve (s : Shape) : Edit Saved := do
  let p ← fresh s.rawFirst
  let slots ← (List.range s.words).mapM fun _ => fresh false
  if !slots.isEmpty then modify fun st =>
    {st with layout := {st.layout with snapshots := (p,slots) :: st.layout.snapshots}}
  return ⟨p,slots,s⟩

private def payload (a : Arm) : Edit (List Nat) :=
  (List.range a.size).mapM fun i => fresh (i >= a.size - a.raw)

/-- Read a snapshot once on its active path. A product takes field zero
    from the call itself. A sum never gives its primary word RC ownership. -/
private def unpack (r : Saved) (a : Arm) (xs : List Nat) (b : AnfExp) : Edit AnfExp := do
  guard (xs.length == a.size && xs.eraseDups.length == xs.length)
  let mut out := b
  for (x,i) in xs.zipIdx.reverse do
    let raw := i >= a.size - a.raw
    let wide := (← get).layout.wide.contains x
    guard (!wide || raw)
    if !r.shape.tagged && i == 0 then
      out := .letVal x (.atom (.var r.primary)) out
    else
      let some v := r.slots[if r.shape.tagged then i else i-1]? | failure
      let take := if raw then ReturnABI.takeRaw else ReturnABI.takeField
      out := .letVal x (.directCall take [.scalar v.toUInt64]) out
  return out

private def rebox (a : Arm) (x : Nat) (ps : List Nat) (b : AnfExp) : Edit AnfExp := do
  if a.size == 0 then return .letVal x (.atom (.scalar a.tag.toUInt64)) b
  rawCount x a.raw
  return .letVal x (.ctorBox a.tag (ps.map AnfAtom.var)) b

private def dispatch (r : Saved) (k : Arm → Edit AnfExp) : Edit AnfExp := do
  if !r.shape.tagged then return ← k r.shape.arms.head!
  let alts ← r.shape.arms.mapM fun a => do
    return AnfAlt.mk a.tag true [] (← k a)
  return .cases r.primary alts none

private def matchResult (r : Saved) (x : Nat) (alts : List AnfAlt)
    (fb : Option AnfExp) : Edit AnfExp := do
  guard (r.shape.arms.any fun a => alts.any fun (.mk t _ _ _) => t == a.tag)
  dispatch r fun a => do
    let (ps,b) ← match alts.find? (fun (.mk t sc _ _) => t == a.tag && sc == (a.size == 0)) with
      | some (.mk _ _ ps b) => pure (ps,b)
      | none => do
        let some b := fb | failure
        pure (← payload a,b)
    guard (!expMentionsVar x b && !ps.contains x)
    unpack r a ps b

/-- Replace a projection spine. It may include calls, repeated reads
    or dead fields, but the aggregate must not escape into the suffix. -/
private def projections (x : Nat) (ps : List Nat) : AnfExp → Option AnfExp
  | .letVal y rhs b => do
    guard (y != x)
    let rhs ← match rhs with
      | .projField p i =>
        if x == p then do
          let v ← ps[i]?
          pure (AnfRhs.atom (.var v))
        else pure rhs
      | _ => do
        guard (!rhsTouchesVar x rhs)
        pure rhs
    return .letVal y rhs (← projections x ps b)
  | e => if expMentionsVar x e then none else some e

private def consume (r : Saved) (x : Nat) : Nat → AnfExp → Edit AnfExp
  | 0, _ => failure
  | fuel+1, e => do
    match e with
    | .cases y alts fb =>
      guard (x == y)
      matchResult r x alts fb
    | .letVal y rhs b =>
      if let .projField p _ := rhs then
        if p == x && !r.shape.tagged then
          let a := r.shape.arms.head!
          let ps ← payload a
          let some body := projections x ps e | failure
          return ← unpack r a ps body
      guard (y != x && !rhsTouchesVar x rhs)
      return .letVal y rhs (← consume r x fuel b)
    | .jp j ps jb b =>
      guard (!expMentionsVar x jb)
      return .jp j ps jb (← consume r x fuel b)
    | _ => failure

private def tryCall (p : Plan) (x : Nat) (args : List AnfAtom) (fuel : Nat) (b : AnfExp) :
    Edit AnfExp := do
  guard (p.shape.arms.any fun a => a.size != 0)
  let saved ← reserve p.shape
  let rest ← consume saved x fuel b
  return .letVal saved.primary (.directCall p.index args) rest

private def publish (s : Shape) (t : UInt16) (xs : List AnfAtom) (raw : Nat) : Edit AnfExp := do
  let fields : List AnfAtom := if s.tagged then .scalar t.toUInt64 :: xs else xs
  if let [a] := fields then return .ret a
  let v ← fresh s.rawFirst
  rawCount v raw
  return .letVal v (.directCall ReturnABI.publish fields) (.ret (.var v))

private def rewrite (plans : Plans) (worker : Option Shape) : Nat → AnfExp → Edit AnfExp
  | 0, _ => failure
  | fuel+1, e => do
    let go := rewrite plans worker fuel
    if let some s := worker then
      match e with
      | .letVal x (.ctorBox t xs) (.ret (.var _)) =>
        return ← publish s t xs ((← get).layout.rawCount x)
      | .letVal _ (.directCall g xs) (.ret (.var _)) | .tailCall g xs =>
        let some p := plans.get? g | failure
        if s.tagged == p.shape.tagged then return .tailCall p.index xs
        -- A helper can construct only one arm of its caller's sum.
        -- Shift the product's first word into the payload without boxing.
        guard (s.tagged && !p.shape.tagged)
        let a := p.shape.arms.head!
        let saved ← reserve p.shape
        let ps ← payload a
        let b ← publish s a.tag (ps.map AnfAtom.var) a.raw
        return .letVal saved.primary (.directCall p.index xs) (← unpack saved a ps b)
      | _ => pure ()
    match e with
    | .letVal x rhs b =>
      let b ← go b
      if let .directCall g xs := rhs then
        if let some p := plans.get? g then
          if let some (out,st) := (tryCall p x xs fuel b).run (← get) then
            set st
            return out
      return .letVal x rhs b
    | .jp j ps a b => return .jp j ps (← go a) (← go b)
    | .ifScalar c l r => return .ifScalar c (← go l) (← go r)
    | .cases x alts fb =>
      let arms ← alts.mapM fun (.mk t sc ps b) => do return AnfAlt.mk t sc ps (← go b)
      return .cases x arms (← fb.mapM go)
    | _ => return e

private def wrap (d : AnfFunDecl) (p : Plan) : Edit AnfExp := do
  let saved ← reserve p.shape
  let body ← dispatch saved fun a => do
    let ps ← payload a
    let x ← fresh false
    unpack saved a ps (← rebox a x ps (.ret (.var x)))
  return .letVal saved.primary (.directCall p.index (d.params.map fun q => .var q.1)) body

private def build (fuel : Nat) (d : AnfFunDecl) (action : Edit AnfExp) : Option AnfFunDecl := do
  let (body,st) ← action.run ⟨Inline.ceilingDecl d,d.layout⟩
  guard (Inline.depth body < fuel)
  return {d with body, nextFreshId := st.next, layout := st.layout}

/-- Keep only workers reached by successful eliminations or required
    forwarding edges. Do not split ordinary recursive data builders. -/
private def uses (base : Nat) : Nat → AnfExp → List Nat
  | 0, _ => []
  | fuel+1, e =>
    let go := uses base fuel
    match e with
    | .letVal _ (.directCall g _) b =>
      if g >= base && g < ReturnABI.publish then (g-base)::go b else go b
    | .letVal _ _ b => go b
    | .jp _ _ l r | .ifScalar _ l r => go l ++ go r
    | .cases _ alts fb =>
      alts.flatMap (fun (.mk _ _ _ b) => go b) ++ (fb.map go).getD []
    | _ => []

private def attempt (m : AnfModule) (fuel : Nat) : Option AnfModule := do
  let ds := m.funcs.toArray
  let rows := ds.map fun d =>
    if d.layout.wideResult || d.layout.scalarResult then none else summarize d.layout fuel d.body
  let mut candidates : Plans := { rows := Array.replicate ds.size none }
  for i in List.range ds.size do
    if let some s := infer rows i then candidates := candidates.insert i ⟨ds.size+i,s⟩
  guard (candidates.size != 0 && 2 * ds.size < ReturnABI.publish)
  let mut selected : List Nat := []
  for d in m.funcs do
    let some edited := build fuel d (rewrite candidates none fuel d.body) | continue
    selected := uses ds.size fuel edited.body ++ selected
  let mut plans : Plans := { rows := Array.replicate ds.size none }
  let mut todo := selected.eraseDups
  for _ in List.range ds.size do
    let i::rest := todo | break
    let p ← candidates.get? i
    let some row ← rows[i]? | none
    plans := plans.insert i {p with index := ds.size + plans.size}
    todo := rest ++ row.forwards.filter (fun g => (plans.get? g).isNone && !rest.contains g)
  guard (plans.size != 0)
  let mut publicDecls : Array AnfFunDecl := #[]
  let mut workers := Array.replicate plans.size (default : AnfFunDecl)
  for (d,i) in m.funcs.zipIdx do
    if let some p := plans.get? i then
      publicDecls := publicDecls.push (← build fuel d (wrap d p))
      let worker ← build fuel d (rewrite plans (some p.shape) fuel d.body)
      let l := {worker.layout with wideResult := p.shape.rawFirst, scalarResult := p.shape.tagged}
      workers := workers.set! (p.index - ds.size) {worker with name := d.name ++ "$cpr", layout := l}
    else
      publicDecls := publicDecls.push ((build fuel d (rewrite plans none fuel d.body)).getD d)
  return {m with funcs := publicDecls.toList ++ workers.toList}

def run (m : AnfModule) (fuel : Nat := 512) : AnfModule :=
  (attempt m fuel).getD m

end Sinter.Perceus.CprUnbox
