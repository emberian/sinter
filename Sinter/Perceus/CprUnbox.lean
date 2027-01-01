-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.SlotRewrite

/-! Constructed result analysis after inlining and before ownership inference.
    Public indices and indirect calls keep the boxed convention. A worker
    consumes its result operands exactly like a constructor, with no shell.
    Each consuming branch binds all live and discarded payload fields so
    ordinary Perceus liveness accounts for every owned reference. -/
set_option autoImplicit false
namespace Sinter.Perceus.CprUnbox

private abbrev Arm := ResultArm
private abbrev Shape := ResultShape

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
      guard (n ≤ 0xffff)
      return {arms := [⟨n.toUInt16,[]⟩]}
    | .letVal x (.ctorBox t xs) (.ret (.var y)) _ =>
      guard (x == y && !xs.isEmpty && l.rawCount x ≤ xs.length)
      let fields := xs.zipIdx.map fun (a,i) =>
        if i < xs.length - l.rawCount x then SlotRep.scannedPtr 0 else
        match a with
        | .var v => if (l.rep v).wide then l.rep v else .rawWord 64
        | _ => .rawWord 64
      return {arms := [⟨t,fields⟩]}
    | .letVal x (.directCall g _) (.ret (.var y)) _ =>
      guard (x == y)
      return {forwards := [g]}
    | .tailCall g _ => return {forwards := [g]}
    | .letVal _ _ b _ => go b
    | .jmp .. => return {}
    | .jp _ _ a b | .ifScalar _ a b => return merge (← go a) (← go b)
    | .cases _ alts fb =>
      let init ← match fb with | some b => go b | none => pure {}
      alts.foldlM (fun s (.mk _ _ _ b) => do return merge s (← go b)) init
    | _ => none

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
  return ⟨s.arms,tagged,words,some f⟩
where
  visit : Nat → List Nat → List Nat → Summary → Option Summary
    | _, _, [], s => some s
    | 0, _, _, _ => none
    | k+1, seen, i::is, s => do
      let some r ← rows[i]? | none
      let seen := i::seen
      let more := r.forwards.filter fun g => !seen.contains g && !is.contains g
      visit k seen (more ++ is) (merge s r)

private structure Build where
  next : Nat
  base : Nat
  layout : FieldLayout

private abbrev Edit := StateT Build Option

private def fresh : Edit Nat := do
  let st ← get
  set {st with next := st.next+1}
  return st.next

/-- A logical field replaced by consecutive scanned product lanes.
    Offsets are relative to the arm after preceding expansions. -/
structure Expansion where
  tag : UInt16
  index : Nat
  inner : UInt16
  pattern : List (Option UInt64)
  deriving DecidableEq, Inhabited, Repr

def Expansion.width (e : Expansion) := e.pattern.countP Option.isNone

def restore : List (Option UInt64) → List AnfAtom → Option (List AnfAtom)
  | [], [] => some []
  | some n::ps, xs => return .scalar n :: (← restore ps xs)
  | none::ps, x::xs => return x :: (← restore ps xs)
  | _, _ => none

def patternFor (compact : Bool) (fs : List AnfAtom) :=
  fs.map fun | .scalar n => if compact then some n else none | _ => none

def keptFields (compact : Bool) (fs : List AnfAtom) :=
  fs.filter fun | .scalar _ => !compact | _ => true

theorem width_kept (compact : Bool) (fs : List AnfAtom) :
    (patternFor compact fs).countP Option.isNone = (keptFields compact fs).length := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    cases a <;> cases compact <;> simp [patternFor,keptFields] at ih ⊢ <;> omega

private theorem restore_map (compact : Bool) (src dst : PureEnv) (fs actual : List AnfAtom)
    (h : actual.map (evalPureAtom dst) = (keptFields compact fs).map (evalPureAtom src)) :
    ∃ out, restore (patternFor compact fs) actual = some out ∧
      out.map (evalPureAtom dst) = fs.map (evalPureAtom src) := by
  induction fs generalizing actual with
  | nil =>
    simp [keptFields] at h
    subst actual
    exact ⟨[],rfl,rfl⟩
  | cons a fs ih =>
    by_cases live : (match a with | .scalar _ => !compact | _ => true) = true
    · have pat : patternFor compact (a :: fs) = none :: patternFor compact fs := by
        cases a <;> cases compact <;> first | rfl | contradiction
      have kept : keptFields compact (a :: fs) = a :: keptFields compact fs := by
        cases a <;> cases compact <;> first | rfl | contradiction
      rw [kept,List.map_cons] at h
      cases actual with
      | nil => contradiction
      | cons y ys =>
        simp only [List.map_cons,List.cons.injEq] at h
        obtain ⟨out,ho,eq⟩ := ih ys h.2
        exact ⟨y::out,by simp [pat,restore,ho],by simp [eq,h.1]⟩
    · cases a with
      | var => contradiction
      | scalar x =>
        cases compact with
        | false => contradiction
        | true =>
          obtain ⟨out,ho,eq⟩ := ih actual h
          exact ⟨.scalar x::out,by change restore (some x :: patternFor true fs) actual = _; simp [restore,ho],
            by simp [eq,evalPureAtom]⟩

private theorem eval_map (src dst : PureEnv) (xs ys : List AnfAtom)
    (h : ys.map (evalPureAtom dst) = xs.map (evalPureAtom src)) :
    evalPureAtoms dst ys = evalPureAtoms src xs := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [evalPureAtoms,evalPureAtoms,h.1,ih ys h.2]

/-- The actual decoder recovers the original logical fields, even when
    the caller binds every transported value under a fresh name. The
    premise demands exact ordered values, not just matching arity. -/
theorem restore_eval (compact : Bool) (src dst : PureEnv) (fs actual : List AnfAtom)
    (h : actual.map (evalPureAtom dst) = (keptFields compact fs).map (evalPureAtom src)) :
    ∃ out, restore (patternFor compact fs) actual = some out ∧
      evalPureAtoms dst out = evalPureAtoms src fs := by
  obtain ⟨out,ho,eq⟩ := restore_map compact src dst fs actual h
  exact ⟨out,ho,eval_map src dst fs out eq⟩

structure Decoder where
  logical : ResultShape
  splitSum : Bool
  steps : List Expansion := []
  deriving Inhabited

private structure Saved where
  primary : Nat
  shape : Shape
  splitSum : Bool
  steps : List Expansion

private def payload (a : Arm) : Edit (List Nat) :=
  a.fields.mapM fun _ => fresh

/-- Claim all fields, including discarded owned references, exactly once.
    The source identifies the call, so another call cannot invalidate it. -/
private def unpack (r : Saved) (a : Arm) (xs : List Nat) (b : AnfExp) : Edit AnfExp := do
  guard (xs.length == a.size && xs.eraseDups.length == xs.length)
  let mut ids := xs
  let mut fields := a.fields
  let mut out := b
  for step in r.steps do
    if step.tag == a.tag then
      let i := step.index
      let some x := ids[i]? | failure
      guard (i < fields.length - a.raw)
      let vs ← (List.range step.width).mapM fun _ => fresh
      ids := ids.take i ++ vs ++ ids.drop (i+1)
      fields := fields.take i ++ List.replicate step.width (.scannedPtr 0) ++ fields.drop (i+1)
      let some args := restore step.pattern (vs.map AnfAtom.var) | failure
      out := .letVal x (.ctorBox step.inner args) out
  let mut discriminant := none
  if r.splitSum then
    -- A StateRefT worker returns (action result, final state). Distribute
    -- the state across the two result arms, including the exception arm.
    let x::rest := ids | failure
    let v ← fresh
    let tag ← fresh
    discriminant := some tag
    ids := v::rest
    -- Preserve sharing for a long bind chain. Duplicating the entire
    -- continuation at each call would grow the code exponentially.
    let branch := fun (y : Nat) (body : AnfExp) =>
      let alt := fun t => AnfAlt.mk t true [] (.letVal y (.ctorBox t [.var v]) body)
      AnfExp.cases tag [alt 0,alt 1] none
    if Inline.size out ≤ 32 then
      out := branch x out
    else
      let j ← fresh
      let y ← fresh
      out := .jp j [x] out (branch y (.jmp j [.var y]))
  let st ← get
  for (x,i) in ids.zipIdx.reverse do
    let lane := fields[i]!
    let rep := if x >= st.base then lane else st.layout.rep x
    guard (!rep.wide || lane.wide)
    out := .letVal x (.readResult r.primary (some i) lane.wide) out rep
  -- The final payload read releases the logical snapshot. Borrow the
  -- discriminant first, then transfer the fields and branch on the tag.
  if let some tag := discriminant then
    return .letVal tag (.readResult r.primary none false) out .tagged63
  return out

private def dispatch (r : Saved) (k : Arm → Edit AnfExp) : Edit AnfExp := do
  if !r.shape.tagged then return ← k r.shape.arms.head!
  let tag ← fresh
  let alts ← r.shape.arms.mapM fun a => do
    return AnfAlt.mk a.tag true [] (← k a)
  return .letVal tag (.readResult r.primary none false) (.cases tag alts none) .tagged63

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
  | .letVal y rhs b rep => do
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
    return .letVal y rhs (← projections x ps b) rep
  | e => if expMentionsVar x e then none else some e

private def consume (r : Saved) (x : Nat) : Nat → AnfExp → Edit AnfExp
  | 0, _ => failure
  | fuel+1, e => do
    match e with
    | .cases y alts fb =>
      guard (x == y)
      matchResult r x alts fb
    | .letVal y rhs b rep =>
      if let .projField p _ := rhs then
        if p == x && !r.shape.tagged then
          let a := r.shape.arms.head!
          let ps ← payload a
          let some body := projections x ps e | failure
          return ← unpack r a ps body
      guard (y != x && !rhsTouchesVar x rhs)
      return .letVal y rhs (← consume r x fuel b) rep
    | .jp j ps jb b =>
      guard (!expMentionsVar x jb)
      return .jp j ps jb (← consume r x fuel b)
    | _ => failure

private def accepts (l : FieldLayout) (fuel : Nat) (s : Shape) (x : Nat) (b : AnfExp) : Bool :=
  s.arms.any (fun a => a.size != 0) &&
    let base := max (Inline.ceiling b) x + 1
    ((consume ⟨x,s,false,[]⟩ x fuel b).run ⟨base,base,l⟩).isSome

private def uses (test : Nat → Nat → AnfExp → Bool) : Nat → AnfExp → List Nat
  | 0, _ => []
  | fuel+1, e =>
    let go := uses test fuel
    match e with
    | .letVal x (.directCall g _) b _ =>
      if test x g b then g::go b else go b
    | .letVal _ _ b _ => go b
    | .jp _ _ l r | .ifScalar _ l r => go l ++ go r
    | .cases _ alts fb =>
      alts.flatMap (fun (.mk _ _ _ b) => go b) ++ (fb.map go).getD []
    | _ => []

/-- Close the selected workers under tail forwarding. Public indices
    keep their original boxed entry, including through an escaping PAP. -/
private def plan? (m : AnfModule) (fuel : Nat) : Option SlotRewrite.Plan := do
  let ds := m.funcs.toArray
  guard (!ds.any fun d => d.signature.returns.isSome)
  let rows := ds.map fun d =>
    if d.signature.wideResult || d.signature.scalarResult then none else summarize d.layout fuel d.body
  let shapes := (Array.range ds.size).map (infer rows)
  let test := fun (l : FieldLayout) (x g : Nat) (b : AnfExp) =>
    (shapes[g]?.join).any fun s => accepts l fuel s x b
  guard (shapes.any Option.isSome)
  let mut todo := (m.funcs.flatMap fun d => uses (test d.layout) fuel d.body).eraseDups
  let mut selected := []
  for _ in List.range ds.size do
    let i::rest := todo | break
    let some row ← rows[i]? | none
    let some _ ← shapes[i]? | none
    selected := i :: selected
    todo := rest ++ row.forwards.filter (fun g => !selected.contains g && !rest.contains g)
  guard (todo.isEmpty && !selected.isEmpty && ds.size + selected.length ≤ 0xffff)
  return {workers := selected.reverse, rule := fun i copy =>
    {worker := if copy then shapes[i]?.join else none
     consume := test ds[i]!.layout}}

def run (m : AnfModule) (fuel : Nat := 512) : AnfModule :=
  match plan? m fuel with
  | some p => SlotRewrite.run p m
  | none => m

theorem run_sound (m : AnfModule) (fuel n : Nat) (args : List PureVal) (v : PureVal)
    (ok : evalPureModule n m args = some v) : evalPureModule n (run m fuel) args = some v := by
  unfold run
  split
  · exact SlotRewrite.sound _ _ _ _ _ ok
  · exact ok

/-- Legalize the calling convention before computing owned uses. Forwarding
    a product into a sum shifts its primary word to the first saved lane. -/
private def forward (dst : Shape) (g : Nat) (args : List AnfAtom) (src : Shape) : Edit AnfExp := do
  if dst.tagged == src.tagged then return .tailCall g args
  guard (dst.tagged && !src.tagged)
  let a := src.arms.head!
  let primary ← fresh
  let ps ← payload a
  let x ← fresh
  let out := AnfExp.letVal x (.returnFields a.tag (ps.map AnfAtom.var)) (.ret (.var x)) dst.primary
  return .letVal primary (.directCall g args) (← unpack ⟨primary,src,false,[]⟩ a ps out) src.primary

private def savedAt (decoders : Array (Option Decoder)) (g x : Nat) (s : Shape) : Saved :=
  match decoders[g]?.join with
  | some d => ⟨x,d.logical,d.splitSum,d.steps⟩
  | none => ⟨x,s,false,[]⟩

private def lowerExp (ds : Array AnfFunDecl) (decoders : Array (Option Decoder)) (worker : Option Shape) : Nat → AnfExp → Edit AnfExp
  | 0, _ => failure
  | fuel+1, e => do
    let go := lowerExp ds decoders worker fuel
    let shape := fun (g : Nat) => ds[g]?.bind (·.signature.returns)
    match e with
    | .letVal x (.directCall g args) b rep =>
      if let some src := shape g then
        if let some dst := worker then
          if SlotRewrite.returns x b then return ← forward dst g args src
        let rest ← consume (savedAt decoders g x src) x fuel (← go b)
        return .letVal x (.directCall g args) rest src.primary
      return .letVal x (.directCall g args) (← go b) rep
    | .tailCall g args =>
      if let some dst := worker then
        let some src := shape g | failure
        return ← forward dst g args src
      return e
    | .letVal x (.returnFields t xs) b _ =>
      let some dst := worker | failure
      return .letVal x (.returnFields t xs) (← go b) dst.primary
    | .letVal x rhs b rep => return .letVal x rhs (← go b) rep
    | .jp j ps a b => return .jp j ps (← go a) (← go b)
    | .ifScalar c l r => return .ifScalar c (← go l) (← go r)
    | .cases x alts fb =>
      let as ← alts.mapM fun (.mk t sc ps b) => do return AnfAlt.mk t sc ps (← go b)
      return .cases x as (← fb.mapM go)
    | _ => return e

/-- At the ABI boundary the public declaration becomes a small adapter.
    The worker is the only emitted copy of the original computation.
    A nullary arm already has its final immediate representation. -/
private def wrap (decoders : Array (Option Decoder)) (d : AnfFunDecl) (g : Nat) (s : Shape) : Edit AnfExp := do
  let primary ← fresh
  let saved := savedAt decoders g primary s
  let body ← dispatch saved fun a => do
    if a.size == 0 then return .ret (.scalar a.tag.toUInt64)
    let ps ← payload a
    let x ← fresh
    let box := AnfRhs.ctorBox a.tag (ps.map AnfAtom.var)
    unpack saved a ps (.letVal x box (.ret (.var x)) (.scannedPtr a.raw.toUInt8))
  let args := d.params.map fun p => AnfAtom.var p.1
  return .letVal primary (.directCall g args) body s.primary

def lowerWith? (m : AnfModule) (decoders : Array (Option Decoder)) : Option AnfModule := do
  if !m.funcs.any (·.signature.returns.isSome) then return m
  let ds := m.funcs.toArray
  let adapters := m.funcs.zipIdx.filterMap fun (d,g) => do
    let shape ← d.signature.returns
    let i ← shape.boxedEntry
    return (i,g,shape)
  let index := DenseIndex.ofList ds.size adapters
  let funcs ← m.funcs.zipIdx.mapM fun (d,i) => do
    let base := Inline.ceilingDecl d
    let fuel := 8 * Inline.depth d.body + 1
    let edit := match index.lookup i with
      | some (g,s) => wrap decoders d g s
      | none => lowerExp ds decoders d.signature.returns fuel d.body
    let (body,st) ← edit.run ⟨base,base,d.layout⟩
    return {d with body, nextFreshId := st.next}
  return {m with funcs}

def lower? (m : AnfModule) := lowerWith? m #[]

end Sinter.Perceus.CprUnbox
