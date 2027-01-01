/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.AlgebraicAnalysis
import Sinter.Core.NatScalar
import Sinter.Core.NatRange
import Sinter.Perceus.TmcAndLayout

/-! Select a representation at a recursive join, after ownership
    elaboration and before numerical calls split into fast/slow CFGs.
    All backedges must agree. Only the taken arm gets a range fact. -/
set_option autoImplicit false
namespace Sinter.Core.NatLoopUnswitch
open Sinter.Perceus Sinter.Perceus.LowerM Sinter.Ir AlgebraicAnalysis

def limit : Nat := 2^62

/-- The public numeric ABI uses even, aligned offsets for boxed magnitudes.
    Shifting an offset and comparing that payload would be unsound. -/
inductive Encodes : Nat → UInt64 → Prop where
  | small {n : Nat} (h : n < limit) : Encodes n (tagScalar n.toUInt64)
  | big {n : Nat} {p : UInt64} (h : limit ≤ n) (even : isTaggedScalar p = false) : Encodes n p

theorem small_iff {n : Nat} {p : UInt64} (h : Encodes n p) :
    isTaggedScalar p = true ↔ n < limit := by
  cases h with
  | small h => simp [isTaggedScalar_tagScalar,h]
  | big h even => simp [even,Nat.not_lt.mpr h]

private theorem exactWord {n : Nat} (h : n < limit) : n.toUInt64.toNat = n := by
  unfold limit at h
  rw [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

theorem decode {n : Nat} {p : UInt64} (h : Encodes n p) (ok : isTaggedScalar p = true) :
    (untagScalar p).toNat = n := by
  cases h with
  | big _ even => simp [even] at ok
  | small h =>
    rw [untagScalar_tagScalar,exactWord h]
    rw [exactWord h]; unfold limit at h; omega

/-- Arithmetic used by the emitter, with the actual numeric interpreter
    as the reference for an addition on the small path. -/
theorem add_exact {x y : UInt64} (room : x.toNat + y.toNat < limit) :
    NumOp.add.evalSmall [x,y] = some (evalAnfPrim .add x y) ∧
    (evalAnfPrim .add x y).toNat = x.toNat + y.toNat := by
  unfold limit at room
  constructor
  · simp [NumOp.evalSmall,NumOp.arity,room,evalAnfPrim,Nat.toUInt64,UInt64.ofNat_add,guard]
  · rw [evalAnfPrim,UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]

/-- The load contract includes the default and trapping cases. At
    i = size neither can be erased. -/
theorem read_exact (fuel : Nat) (ds : List AnfFunDecl) (env : PureEnv)
    (a : AnfVar) (idx : AnfAtom) (fallback : Option UInt64)
    {xs : List PureVal} {i : UInt64} {stop : Nat}
    (arr : env.lookup? a = some (.array xs)) (index : evalPureAtom env idx = some (.scalar i))
    (taken : i.toNat < stop) (bound : stop ≤ xs.length) :
    evalPureRhs (fuel+1) ds env (.arrayGet a idx fallback) =
      some (xs.get ⟨i.toNat,Nat.lt_of_lt_of_le taken bound⟩) := by
  simp [evalPureRhs,arr,index,Nat.lt_of_lt_of_le taken bound]

theorem set_length {α : Type} (xs : List α) (v : α) (i : Nat) :
    (if i < xs.length then xs.set i v else xs).length = xs.length := by
  split <;> simp

/- State σ is arbitrary and can include the array, other accumulators
    and effects. The second result of the body is the next state. -/
variable {σ : Type}

def natLoop (body : Nat → σ → Nat × σ) (stop step : Nat) :
    Nat → Nat → Nat → σ → Nat × Nat × σ
  | 0,i,a,s => (i,a,s)
  | k+1,i,a,s =>
    if i < stop then
      let p := body i s
      natLoop body stop step k (i+step) (a+p.1) p.2
    else (i,a,s)

def wordLoop (body : Nat → σ → Nat × σ) (stop step : UInt64) :
    Nat → UInt64 → UInt64 → σ → Nat × Nat × σ
  | 0,i,a,s => (i.toNat,a.toNat,s)
  | k+1,i,a,s =>
    if i < stop then
      let p := body i.toNat s
      wordLoop body stop step k (i+step) (a+p.1.toUInt64) p.2
    else (i.toNat,a.toNat,s)

/-- Simulate every prefix, including exhaustion and zero trips. The
    budget is charged only on taken edges. No assumption that an
    arbitrary accumulator is bounded by the induction variable. -/
theorem wordLoop_eq (body : Nat → σ → Nat × σ) (stop step rate : Nat)
    (pos : 0 < step) (room : stop + (step-1) < limit)
    (cost : ∀ i s, i < stop → (body i s).1 ≤ rate)
    (k i a : Nat) (s : σ) (small : i < limit)
    (budget : a + (stop-i)*rate < limit) :
    wordLoop body stop.toUInt64 step.toUInt64 k i.toUInt64 a.toUInt64 s =
      natLoop body stop step k i a s := by
  induction k generalizing i a s with
  | zero => simp [wordLoop,natLoop,exactWord small,exactWord (show a < limit by omega)]
  | succ k ih =>
    simp only [wordLoop,natLoop,UInt64.lt_iff_toNat_lt,exactWord small,
      exactWord (show stop < limit by omega)]
    split
    · rename_i h
      have dec := Nat.mul_le_mul_right rate (show (stop-(i+step))+1 ≤ stop-i by omega)
      rw [Nat.succ_mul] at dec
      have := cost i s h
      simp only [Nat.toUInt64,← UInt64.ofNat_add]
      exact ih _ _ _ (by omega) (by omega)
    · rw [exactWord (show a < limit by omega)]

/-- The exact cold loop is selected on any failed precondition. In
    particular a boxed start just below a boxed stop can execute a small
    number of iterations without either value being truncated. -/
def version (body : Nat → σ → Nat × σ) (step stop i a k : Nat) (s : σ)
    (startWord stopWord accWord : UInt64) (extra : Bool) :=
  if isTaggedScalar startWord && isTaggedScalar stopWord && isTaggedScalar accWord && extra then
    wordLoop body (untagScalar stopWord) step.toUInt64 k (untagScalar startWord) (untagScalar accWord) s
  else natLoop body stop step k i a s

theorem version_correct (body : Nat → σ → Nat × σ) (step stop i a k rate : Nat)
    (s : σ) (startWord stopWord accWord : UInt64) (extra : Bool)
    (hi : Encodes i startWord) (hn : Encodes stop stopWord) (ha : Encodes a accWord)
    (pos : 0 < step) (growth : ∀ j t, j < stop → (body j t).1 ≤ rate)
    (guarded : extra → stop + (step-1) < limit ∧ a + (stop-i)*rate < limit) :
    version body step stop i a k s startWord stopWord accWord extra = natLoop body stop step k i a s := by
  unfold version
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨x,y⟩,z⟩,e⟩ := ok
    have untag {u w} (h : Encodes u w) (b : isTaggedScalar w = true) :
        untagScalar w = u.toUInt64 :=
      UInt64.toNat_inj.mp ((decode h b).trans (exactWord ((small_iff h).mp b)).symm)
    rw [untag hi x,untag hn y,untag ha z]
    exact wordLoop_eq body _ _ rate pos (guarded e).1 growth _ _ _ _ ((small_iff hi).mp x) (guarded e).2
  · rfl

theorem quadratic_budget {a i stop : Nat} (init : a ≤ 2^60) (bound : stop ≤ 2^30) :
    a + (stop-i)*2^30 < limit := by
  unfold limit
  omega

/-- A join body has a lexical definition table and a set of returning
    edges. A non-returning arm contributes no constraint to the star. -/
structure Paths where
  defs : List (AnfVar × AnfRhs) := []
  backs : List (List AnfAtom) := []

private def collect (j : Nat) : AnfExp → Option Paths
  | .letVal x r b _ => do
    let p ← collect j b
    return {p with defs := (x,r)::p.defs}
  | .dup _ b | .drop _ b | .dropReuse _ b => collect j b
  | .ifScalar _ a b => do
    let p ← collect j a
    let q ← collect j b
    return ⟨p.defs ++ q.defs,p.backs ++ q.backs⟩
  | .jmp k xs => some {backs := if k == j then [xs] else []}
  | .ret _ | .tailCall .. => some {}
  | _ => none

private def plus? (x : AnfVar) : AnfRhs → Option AnfAtom
  | .runtimeCall (.numeric .add) [a,b] | .prim .add a b =>
    if a == .var x then some b else if b == .var x then some a else none
  | _ => none

def Paths.increment (p : Paths) (x : Nat) : AnfAtom → Delta
  | .var y =>
    if y == x then .shift 0 else
    match (p.defs.lookup y).bind (plus? x) with
    | some (.scalar n) => .shift n.toNat
    | _ => .unknown
  | _ => .unknown

def Paths.delta (p : Paths) (x pos : Nat) : Delta :=
  p.backs.foldr (fun xs d => (p.increment x (xs[pos]?.getD (.scalar 0))).alt d) .empty

private theorem agree {a b : Delta} {c : Nat} (h : a.alt b = .shift c) :
    (a = .empty ∨ a = .shift c) ∧ (b = .empty ∨ b = .shift c) := by
  cases a <;> cases b <;> simp [Delta.alt] at * <;> grind

private theorem no_empty (p : Paths) (x : Nat) (a : AnfAtom) :
    p.increment x a ≠ .empty := by
  cases a <;> simp only [Paths.increment]
  · split
    · simp
    · split <;> simp
  · simp

private theorem nonempty_alt {a b : Delta} (h : a ≠ .empty) : a.alt b ≠ .empty := by
  cases a <;> cases b <;> simp_all [Delta.alt] <;> split <;> simp

/-- A translation selected by the matcher holds on every backedge,
    including those reached through a different arm of the conditional. -/
theorem delta_all {p : Paths} {x pos c : Nat} (h : p.delta x pos = .shift c)
    {xs : List AnfAtom} (edge : xs ∈ p.backs) :
    p.increment x (xs[pos]?.getD (.scalar 0)) = .shift c := by
  unfold Paths.delta at h
  generalize p.backs = bs at h edge
  induction bs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.foldr_cons] at h
    have g := agree h
    rcases List.mem_cons.mp edge with rfl | edge
    · exact g.1.resolve_left (no_empty _ _ _)
    · apply ih _ edge
      apply g.2.resolve_left
      cases ys with
      | nil => contradiction
      | cons z zs => exact nonempty_alt (no_empty _ _ _)

private def preserves (a : Nat) : AnfRhs → Bool
  | .arraySetCow b .. | .arraySwapCow b .. => a == b
  | .runtimeCall (.flat _ .set) (.var b :: _)
  | .runtimeCall (.flat _ .swap) (.var b :: _)
  | .runtimeCall (.bytes .set) (.var b :: _) => a == b
  | _ => false

/-- A copied slab can move. Only the length fact survives a set. -/
def Paths.stable (p : Paths) (ps : List Nat) (a : Nat) (lengthOnly := false) : Bool :=
  !ps.contains a || p.backs.all fun xs =>
    match xs[ps.idxOf a]? with
    | some (.var b) => a == b || (lengthOnly && (p.defs.lookup b).any (preserves a))
    | _ => false

private def initial (ps : List Nat) (args : List AnfAtom) : AnfAtom → AnfAtom
  | .var v => ((ps.zip args).lookup v).getD (.var v)
  | x => x

private def enterArgs (j : Nat) : AnfExp → Option (List AnfAtom)
  | .dup _ b | .drop _ b => enterArgs j b
  | .jmp k xs => if j == k then some xs else none
  | _ => none

private def peel : AnfExp → List Nat × AnfExp
  | .dup v b => let (vs,r) := peel b; (v::vs,r)
  | e => ([],e)

structure Header where
  len : Option (Nat × Nat)
  index : Nat
  stop : AnfAtom
  test : Nat
  equality : Bool
  taken : AnfExp
  done : AnfExp

/-- Equality exit is useful for structural recursive workers. It needs
    a unit stride and start ≤ stop in addition to a stable bound. -/
private def header? (e : AnfExp) : Option Header := do
  let (len,body) := match e with
    | .letVal n (.arrayLen a) b _ => (some (n,a),b)
    | _ => (none,e)
  let (dups,rest) := peel body
  let .letVal t r (.ifScalar (.var c) yes no) _ := rest | none
  guard (t == c && !expMentionsVar t yes && !expMentionsVar t no)
  let (eq,i,stop) ← match r with
    | .prim .lt (.var i) n | .runtimeCall (.numeric .lt) [.var i,n] => some (false,i,n)
    | .prim .eq (.var i) n | .runtimeCall (.numeric .eq) [.var i,n] =>
      if len.any (fun p => p.1 == i) then
        match n with
        | .var v => some (true,v,.var i)
        | _ => none
      else some (true,i,n)
    | _ => none
  guard (dups.all fun x => x == i || stop == .var x)
  guard (len.all fun p => stop == .var p.1)
  return ⟨len,i,stop,t,eq,if eq then no else yes,if eq then yes else no⟩

structure Accumulator where
  x : Nat
  seed : AnfAtom
  sums : List Nat
  extra : Bool

structure Plan where
  h : Header
  ps : List Nat
  args : List AnfAtom
  start : AnfAtom
  bound : AnfAtom
  stride : Nat
  steps : List Nat
  acc : Option Accumulator
  paths : Paths
  uniform : paths.delta h.index (ps.idxOf h.index) = .shift stride
  positive : 0 < stride

/-- For a unit increment from zero the index budget also bounds the
    accumulator. Larger seed/increment combinations use the two extra
    preheader comparisons. State outside the selected pair is arbitrary. -/
def Plan.budgetGuard (p : Plan) (start stop seed : Nat) : Bool :=
  (p.stride == 1 || decide (stop < limit - (p.stride-1))) &&
  (!p.h.equality || decide (start ≤ stop)) &&
  (!(p.acc.any (·.extra)) || (decide (stop ≤ 2^30) && decide (seed ≤ 2^60)))

def Plan.rate (p : Plan) : Nat := if p.acc.any (·.extra) then 2^30 else 1

/-- Semantic version selection for a recognized loop. In the absence of
    a promoted accumulator the ghost seed and all increments are zero.
    An unbounded accumulation can still run in σ using ordinary Nat. -/
theorem Plan.correct (p : Plan) (body : Nat → σ → Nat × σ) (i stop a k : Nat) (s : σ)
    (startWord stopWord accWord : UInt64)
    (hi : Encodes i startWord) (hn : Encodes stop stopWord) (ha : Encodes a accWord)
    (seed : p.acc.any (·.extra) = false → a = 0)
    (growth : ∀ j t, j < stop → (body j t).1 ≤ p.rate) :
    version body p.stride stop i a k s startWord stopWord accWord (p.budgetGuard i stop a) =
      natLoop body stop p.stride k i a s := by
  by_cases h : stop < limit
  · apply version_correct _ _ _ _ _ _ _ _ _ _ _ _ hi hn ha p.positive growth
    intro ok
    simp only [budgetGuard,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    constructor
    · rcases ok.1.1 with h | h <;> omega
    · unfold rate
      split
      · rename_i extra
        have e := ok.2
        simp [extra] at e
        exact quadratic_budget e.2 e.1
      · rename_i basic
        rw [seed (by simpa using basic),Nat.mul_one]
        omega
  · have bad : isTaggedScalar stopWord = false := by
      simp [← Bool.not_eq_true,small_iff hn,h]
    simp [version,bad]

private def stride? (d : Delta) : Option {c : Nat // d = .shift c ∧ 0 < c} :=
  match d with
  | .shift c => if pos : 0 < c then some ⟨c,rfl,pos⟩ else none
  | _ => none

theorem Plan.everyEdge (p : Plan) {xs} (edge : xs ∈ p.paths.backs) :
    p.paths.increment p.h.index (xs[p.ps.idxOf p.h.index]?.getD (.scalar 0)) = .shift p.stride :=
  delta_all p.uniform edge

/-- Each transition names an actual returning edge. Non-returning arms
    contribute neither an increment nor a premise to the recurrence. -/
inductive Visits (p : Plan) (start : Nat) : Nat → Nat → Prop where
  | entry : Visits p start 0 start
  | again {k i c xs} : Visits p start k i → xs ∈ p.paths.backs →
      p.paths.increment p.h.index (xs[p.ps.idxOf p.h.index]?.getD (.scalar 0)) = .shift c →
      Visits p start (k+1) (i+c)

theorem Plan.closed {p : Plan} {start k i : Nat} (v : Visits p start k i) :
    i = value start p.stride k := by
  apply (advance_iff ..).mp
  induction v with
  | entry => exact .initial
  | again _ edge eqn ih =>
    rw [p.everyEdge edge] at eqn
    cases eqn
    exact .next ih

theorem Plan.inBounds {p : Plan} {start k i stop len : Nat}
    (v : Visits p start k i) (inside : k < trips start p.stride stop) (fits : stop ≤ len) :
    start ≤ i ∧ i < stop ∧ i < len := by
  have eq := Plan.closed v
  have h := (before_stop p.positive ((advance_iff ..).mpr eq)).mpr inside
  unfold value at eq
  omega

/-- A successful machine comparison supplies the very same strict
    premise for every indexed load on the taken edge. This statement
    is independent of the load width and of the failure convention. -/
theorem dominated {i stop len : UInt64}
    (take : evalCmp .ult false i stop ≠ 0) (le : stop ≤ len)
    {α : Type} (load miss : α) :
    (if evalCmp .ult false i len != 0 then load else miss) = load := by
  have lt : i < stop := by
    apply Classical.byContradiction; intro h
    simp [evalCmp,h] at take
  have inside : i < len := by
    rw [UInt64.lt_iff_toNat_lt] at lt ⊢
    exact Nat.lt_of_lt_of_le lt le
  simp [evalCmp,inside]

/-- The extra comparison for an equality exit is made once at entry.
    With unit stride every later header stays at or below the limit. -/
theorem equality_guard {i stop : Nat} (h : i ≤ stop) :
    (i ≠ stop ↔ i < stop) ∧ (i < stop → i+1 ≤ stop) := by omega

/-- Relate the recognized edge to the raw machine ALU, including the
    last increment from stop - 1. -/
theorem Plan.raw_step (p : Plan) {xs} (edge : xs ∈ p.paths.backs)
    {i stop : UInt64} (take : i < stop)
    (room : stop.toNat + (p.stride-1) < limit) :
    p.paths.increment p.h.index (xs[p.ps.idxOf p.h.index]?.getD (.scalar 0)) = .shift p.stride ∧
    evalAlu .add64 i p.stride.toUInt64 = NumOp.add.evalSmall [i,p.stride.toUInt64] ∧
    (i + p.stride.toUInt64).toNat = i.toNat + p.stride := by
  rw [UInt64.lt_iff_toNat_lt] at take
  have hs := exactWord (show p.stride < limit by omega)
  have eqn := add_exact (x := i) (y := p.stride.toUInt64) (by omega)
  exact ⟨p.everyEdge edge,eqn.1.symm,eqn.2.trans (by rw [hs])⟩

private def smallArg (layout : LayoutIndex) : AnfAtom → Bool
  | .scalar n => n.toNat < limit
  | .var x => !layout.wide.contains x

private def dests (p : Paths) (pos : Nat) : List Nat :=
  p.backs.filterMap fun (xs : List AnfAtom) => match xs[pos]? with
    | some (.var y) => some y
    | _ => none

private def accumulator? (layout : LayoutIndex) (h : Header) (p : Paths)
    (ps : List Nat) (args : List AnfAtom) (x : Nat) : Option Accumulator := do
  guard (x != h.index && !layout.wide.contains x)
  let pos := ps.idxOf x
  let seed ← args[pos]?
  guard (smallArg layout seed)
  let ys := dests p pos
  guard (ys.length == p.backs.length)
  let increments ← ys.mapM fun y => do
    guard (!layout.wide.contains y)
    let .runtimeCall (.numeric .add) [a,b] ← p.defs.lookup y | none
    plus? x (.runtimeCall (.numeric .add) [a,b])
  guard (increments.all fun
    | .scalar n => n ≤ 2^30
    | .var v => v == h.index)
  let extra := seed != .scalar 0 || !(increments.all (· == .scalar 1))
  return ⟨x,seed,ys,extra⟩

/-- Reject rebinding, unrecognized control flow and non-invariant bounds.
    Globally distinct local binders let a definition identify one site
    even across disjoint arms. -/
def analyze? (layout : LayoutIndex) (j : Nat) (ps : List Nat) (body entry : AnfExp) :
    Option Plan := do
  let args ← enterArgs j entry
  guard (args.length == ps.length)
  let h ← header? body
  guard (ps.contains h.index && !layout.wide.contains h.index)
  let p ← collect j h.taken
  let exits ← collect j h.done
  guard (exits.backs.isEmpty && !p.backs.isEmpty && p.backs.all (·.length == ps.length))
  let names := (p.defs ++ exits.defs).map Prod.fst
  guard (names.length ≤ 96 && (h.test :: h.len.toList.map Prod.fst ++ ps ++ names).Nodup)
  -- Do not let the new representation of a local capture an outer
  -- binding with the same name on the other arm.
  guard (!names.any fun x => expMentionsVar x body)
  if let some (_,a) := h.len then
    guard (!names.contains a && a != h.test && h.stop != .var a && a != h.index && p.stable ps a true)
  else if let .var v := h.stop then
    guard (!names.contains v && v != h.test && v != h.index && p.stable ps v)
  let pos := ps.idxOf h.index
  let ⟨stride,uniform,posStep⟩ ← stride? (p.delta h.index pos)
  guard (stride < 2^30 && (!h.equality || stride == 1))
  let start := args[pos]!
  let bound := initial ps args h.stop
  guard (smallArg layout start && smallArg layout bound && smallArg layout h.stop)
  let steps := dests p pos
  guard (steps.all fun y => !layout.wide.contains y)
  let acc := ps.findSome? (accumulator? layout h p ps args)
  let raw := h.index :: steps ++ acc.toList.flatMap (fun a => a.x::a.sums)
  guard (raw.all fun x => !expMentionsVar x entry || (ps.contains x && initial ps args (.var x) == .var x))
  guard ((ps.zip args).all fun (x,a) => match a with
    | .var v => !raw.contains v || x == v
    | _ => true)
  return ⟨h,ps,args,start,bound,stride,steps,acc,p,uniform,posStep⟩

private def Plan.raw (p : Plan) :=
  p.h.index :: p.steps ++ p.acc.toList.flatMap (fun a => a.x::a.sums)

private def Plan.seed (p : Plan) := initial p.ps p.args

private def Plan.lowIndex (p : Plan) : AnfAtom → Bool
  | .var v => v == p.h.index || (p.paths.defs.lookup v).any fun
    | .runtimeCall (.numeric .low) [.var i] => i == p.h.index
    | _ => false
  | _ => false

/-- USize.ofNat can have a width-coercion add after the low-word
    projection. This identity holds for the whole unsigned word. -/
private def Plan.indexed (p : Plan) (a : AnfAtom) : Bool :=
  p.lowIndex a || match a with
  | .var v => (p.paths.defs.lookup v).any fun
    | .prim .add b (.scalar 0) => p.lowIndex b
    | _ => false
  | _ => false

/-- Original SSA register, before binding the loop parameters. -/
private def Plan.owner (p : Plan) (s : LowerSt) (a : Nat) : Option VReg := do
  guard (!(p.paths.defs.lookup a).isSome && p.paths.stable p.ps a true)
  let .var v := p.seed (.var a) | none
  s.bindings.lookup v

private def Plan.length? (p : Plan) (s : LowerSt) : LowerM (Option (VReg × VReg)) := do
  if let some (_,a) := p.h.len then
    let some r := p.owner s a | return none
    return some (r,← emitHeapLoad r ArrayLayout.sizeOff)
  if let .var x := p.bound then
    if let some r := s.bindings.lookup x then return s.arrayLengths.lookup r
  return none

private def Plan.arrayOf (p : Plan) (r : AnfRhs) : Option Nat := do
  let (a,idx) ← match r with
    | .arrayGet a i _ | .arraySetCow a i _ => some (a,i)
    | .runtimeCall (.bytes .get) [.var a,i]
    | .runtimeCall (.flat _ (.read ..)) [.var a,i] => some (a,i)
    | _ => none
  guard (p.indexed idx)
  return a

/-- A separate invariant stop (for example [:n] with a[i]!) can use
    the same specialization after one unsigned stop ≤ size comparison.
    Select only a live incoming owner, never a body-local allocation. -/
private def Plan.guardedOwner (p : Plan) (s : LowerSt) : Option VReg :=
  p.paths.defs.findSome? fun (_,rhs) => (p.arrayOf rhs).bind (p.owner s)

/-- A displacement of 24 is part of the load on both targets. Keep the
    invariant base register live. A set may have produced a new base. -/
private def access (p : Plan) (s : LowerSt) (owner : VReg) (x : Nat) (r : AnfRhs) :
    Option (LowerM VReg) := do
  let a ← p.arrayOf r
  guard (p.owner s a == some owner)
  let base := if p.paths.stable p.ps a then pure owner else resolveAtom (.var a)
  let index := resolveWord true (.var p.h.index)
  match r with
  | .arrayGet .. => return do emitHeapLoad (← flatSlot (← base) (← index) 1) ArrayLayout.dataOff
  | .arraySetCow _ _ v => return do setInBounds (← base) (← index) (← resolveAtom v)
  | .runtimeCall (.bytes .get) _ => return do
    let addr ← emitRawPrim .add (← base) (← index)
    let byte ← freshVReg
    emitSlot (.sliceLoad .w8 true byte 0 addr (← get).liveTok ArrayLayout.dataOff)
    if s.layout.wide.contains x then return byte else emitTag byte
  | .runtimeCall (.flat w (.read col _)) _ => do
    guard (col < w && w ≤ 8)
    return do
      let u ← emitHeapLoad (← flatSlot (← base) (← index) w) (ArrayLayout.dataOff + (8*col).toUInt32)
      if s.layout.wide.contains x then return u else emitTag u
  | _ => none

/-- Special instructions in the hot copy. Restrict unchecked access to
    definitions in the taken arm, excluding the very last header visit. -/
private def special (p : Plan) (s : LowerSt) (owner : Option VReg) (x : Nat) (r : AnfRhs) :
    Option (LowerM VReg) := do
  guard ((p.paths.defs.lookup x).isSome)
  if p.steps.contains x then
    return do aluImm .add64 (← resolveWord true (.var p.h.index)) p.stride.toUInt32
  if let some a := p.acc then
    if a.sums.contains x then
      let arg ← plus? a.x r
      return do emitRawPrim .add (← resolveWord true (.var a.x)) (← resolveWord true arg)
  if s.layout.wide.contains x && p.indexed (.var x) then
    return resolveWord true (.var p.h.index)
  access p s (← owner) x r

private def hotPrefix (p : Plan) (s : LowerSt) (stop : VReg) (owner : Option VReg) : PrefixLowering
  | .dup v b => do
    if p.raw.contains v then hotPrefix p s stop owner b else return (.dup v b,none)
  | .drop v b => do
    if p.raw.contains v then hotPrefix p s stop owner b else return (.drop v b,none)
  | e@(.letVal x r b _) => do
    if x == p.h.test then
      let cond ← emitRawPrim .lt (← resolveWord true (.var p.h.index)) stop
      return (b,some cond)
    if let some emit := special p s owner x r then
      let v ← emit
      let scalar := match r with
        | .arrayGet .. | .arraySetCow .. => false
        | _ => true
      bindAnfVar x v scalar
      hotPrefix p s stop owner b
    else comparePrefix true e
  | e => pure (e,none)

def Plan.hotLayout (p : Plan) (l : LayoutIndex) : LayoutIndex :=
  {l with wide := l.wide.add p.raw}

/-- Changing a loop's register representation must leave the generic
closure ABI unchanged, including genuinely wide values and literals. -/
theorem Plan.hotLayout_papBoxed (p : Plan) (l : LayoutIndex) (a : AnfAtom) :
    papBoxed (p.hotLayout l) a = papBoxed l a := by
  cases a <;> rfl

private theorem get_run {α : Type} (k : LowerSt → LowerM α) (s : LowerSt) :
    ((get : LowerM LowerSt) >>= k).run s = (k s).run s := by rfl

private theorem papWord_tagged (s : LowerSt) (x : AnfVar) (r : VReg)
    (source : (s.layout.rep x).wide = false) (raw : s.layout.wide.contains x = true)
    (binding : s.bindings.lookup x = some r) (ty : s.regs[r.toNat]? = some .i64) :
    (papWord (.var x)).run s = (emitTag r).run s := by
  simp only [papWord,get_run,papBoxed,source,Bool.false_eq_true,↓reduceIte,
    resolveAtom,resolveWord,binding,ty,raw,beq_iff_eq,Bool.not_false,Option.some.injEq,reduceCtorEq]

private theorem rd_wr (a : Array UInt64) (r : VReg) (v : UInt64) (hr : r.toNat < a.size) :
    rdReg (wrReg a r v) r = v := by
  simp [rdReg,wrReg,hr,Array.set!_eq_setIfInBounds,Array.setIfInBounds]

/-- When a small Nat occupies a raw register, both closure creation and
application use this conversion. Execute its emitted instructions in any
enclosing SSA block. They restore the tagged value without touching the
heap, even when the word is passed to a polymorphic callback. -/
theorem papWord_steps (s : LowerSt) (x : AnfVar) (r : VReg)
    (source : (s.layout.rep x).wide = false) (raw : s.layout.wide.contains x = true)
    (binding : s.bindings.lookup x = some r) (ty : s.regs[r.toNat]? = some .i64) :
    let out := (papWord (.var x)).run s
    let tmp := s.regs.size.toUInt16
    out.2.ops.rev = .aluImm .or64 out.1 tmp 1 :: .aluImm .shl64 tmp r 1 :: s.ops.rev ∧
    ∀ (m : SinterModule) (st : ExecState) (hf : st.funcId.toNat < m.funcs.size),
      st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size →
      m.funcs[st.funcId.toNat].getSlot? st.pc.toNat = out.2.ops.rev[1]? →
      m.funcs[st.funcId.toNat].getSlot? (st.pc+1).toNat = out.2.ops.rev[0]? →
      tmp.toNat < st.regs.size → out.1.toNat < st.regs.size →
      (rdReg st.regs r).toNat < limit →
      ∃ a b, stepState m st = some (.next a) ∧ stepState m a = some (.next b) ∧
        b.pc = st.pc + 1 + 1 ∧ b.arenas = st.arenas ∧
        rdReg b.regs out.1 = tagScalar (rdReg st.regs r) ∧
        untagScalar (rdReg b.regs out.1) = rdReg st.regs r := by
  intro out tmp
  have code : out.2.ops.rev = .aluImm .or64 out.1 tmp 1 :: .aluImm .shl64 tmp r 1 :: s.ops.rev := by
    unfold out
    rw [papWord_tagged s x r source raw binding ty]
    rfl
  refine ⟨code, ?_⟩
  intro m st hf hb inst1 inst2 ht hd hs
  rw [code] at inst1 inst2
  let val := rdReg st.regs r
  let a := {st with pc := st.pc + 1, regs := wrReg st.regs tmp (val <<< 1)}
  let b := {a with pc := a.pc + 1, regs := wrReg a.regs out.1 (tagScalar val)}
  have read : rdReg a.regs tmp = val <<< 1 := rd_wr _ _ _ ht
  have write : rdReg b.regs out.1 = tagScalar val :=
    rd_wr _ _ _ (by simp only [a, wrReg_size, hd])
  refine ⟨a,b,?_,?_,rfl,rfl,write,?_⟩
  · unfold stepState stepWith
    rw [dite_eq_left hf, dite_eq_left hb, inst1]
    rfl
  · unfold stepState stepWith
    rw [dite_eq_left hf, dite_eq_left hb, inst2]
    change some (StepOutcome.next {a with pc := a.pc+1, regs := wrReg a.regs out.1 (rdReg a.regs tmp ||| 1)}) = _
    rw [read]
    rfl
  · rw [write, untagScalar_tagScalar]
    unfold limit at hs
    exact Nat.lt_trans hs (by decide)

private def hot (p : Plan) (j : Nat) (entry : AnfExp) (s : LowerSt)
    (stop : VReg) (owner : Option VReg) : LowerM Unit := do
  -- A recursive worker's incoming formal can share the join's name.
  -- Convert it while the original ABI is still in scope.
  for x in p.h.index :: p.acc.toList.map (·.x) do
    if p.seed (.var x) == .var x then bindAnfVar x (← resolveWord true (.var x)) true
  if let some (n,_) := p.h.len then
    if expMentionsVar n p.h.taken || expMentionsVar n p.h.done then bindAnfVar n (← emitTag stop) true
  if let .var v := p.h.stop then
    modify fun st => {st with bindings := st.bindings.noteScalar v}
  let layout := p.hotLayout s.layout
  modify fun st => {st with layout}
  let h := p.h
  let test := AnfRhs.prim .lt (.var h.index) h.stop
  let b := AnfExp.letVal h.test test (.ifScalar (.var h.test) h.taken h.done)
  lowerExpInBlock true (.jp j p.ps b entry) (hotPrefix p s stop owner)

private def addGuard (g : Option VReg) (r : VReg) : LowerM (Option VReg) := do
  if let some prev := g then return some (← emitRawPrim .bitAnd prev r)
  return some r

/-- These are representation tests on the actual ABI words. In
    particular, a pointer numerically below 2^62 never passes. -/
private def small (g : Option VReg) (a : AnfAtom) : LowerM (Option VReg) := do
  if let .scalar _ := a then return g
  addGuard g (← aluImm .and64 (← resolveAtom a) 1)

def lowerJoin : JoinLowering := fun j ps body entry => do
  let s ← get
  if s.baseFuncs ≤ ByteOp.prepare.toNat || s.tmc.isSome then return false
  let some p := analyze? s.layout j ps body entry | return false
  let len ← p.length? s
  if p.h.len.isSome && len.isNone then return false
  let stop ← match len with
    | some (_,n) => pure n
    | none => resolveWord true p.bound
  let mut ok ← small none p.start
  let mut owner := len.map Prod.fst
  if len.isNone then
    ok ← small ok p.bound
    if let some a := p.guardedOwner s then
      let n ← emitHeapLoad a ArrayLayout.sizeOff
      ok ← addGuard ok (← emitRawPrim .le stop n)
      owner := some a
  if p.stride > 1 then
    ok ← addGuard ok (← emitRawPrim .lt stop (← emitConst (limit - (p.stride-1)).toUInt64))
  if p.h.equality && p.start != .scalar 0 then
    ok ← addGuard ok (← emitRawPrim .le (← resolveWord true p.start) stop)
  if let some a := p.acc then
    if a.extra then
      ok ← small ok a.seed
      ok ← addGuard ok (← emitRawPrim .le stop (← emitConst (2^30)))
      ok ← addGuard ok (← emitRawPrim .le (← resolveWord true a.seed) (← emitConst (2^60)))
  let fast := hot p j entry s stop owner
  let cold := lowerExpInBlock true (.jp j ps body entry)
    (if s.layout.wide.isEmpty then Scalar.fuse else comparePrefix true)
  match ok with
  | some g => versions g fast cold
  | none => do
    fast
    modify fun st => {st with layout := s.layout}
  return true

/-- Expose a top-level self-tail worker to the same join lowering.
    Restrict this conversion to trees without existing join labels. -/
private def redirect (f : Nat) : AnfExp → Option AnfExp
  | .tailCall g as => some (if f == g then .jmp 0 as else .tailCall g as)
  | .letVal x r b w => return .letVal x r (← redirect f b) w
  | .ifScalar c t e => return .ifScalar c (← redirect f t) (← redirect f e)
  | .dup x b => return .dup x (← redirect f b)
  | .drop x b => return .drop x (← redirect f b)
  | .ret a => some (.ret a)
  | _ => none

/-- Supercompilation can peel one iteration in front of a recursive
    join. Move the join down to its unique entry, keeping the peeled
    operations (including their RC actions) in their original order. -/
private def sink (layout : LayoutIndex) (j : Nat) (ps : List Nat) (body : AnfExp) :
    AnfExp → Option AnfExp
  | .letVal x r b w => do
    guard (!expMentionsVar x body)
    return .letVal x r (← sink layout j ps body b) w
  | .dup x b => return .dup x (← sink layout j ps body b)
  | .drop x b => return .drop x (← sink layout j ps body b)
  | .ifScalar c t f => do
    if (← collect j f).backs.isEmpty then
      return .ifScalar c (← sink layout j ps body t) f
    guard (← collect j t).backs.isEmpty
    return .ifScalar c t (← sink layout j ps body f)
  | e@(.jmp ..) => do
    guard (analyze? layout j ps body e).isSome
    return .jp j ps body e
  | _ => none

def prepare (self : Nat) (d : AnfFunDecl) : AnfFunDecl := Id.run do
  if let .jp j ps b e := d.body then
    if (enterArgs j e).isNone && (header? b).isSome then
      if let some body := sink d.layout.index j ps b e then return {d with body}
    return d
  if !hasSelfTail self d.body || Tmc.eligible self d then return d
  let some body := redirect self d.body | return d
  let ps := d.params.map Prod.fst
  let entry := AnfExp.jmp 0 (ps.map .var)
  if (analyze? d.layout.index 0 ps body entry).isNone then return d
  return {d with body := .jp 0 ps body entry}

/-- Keep long straight-line initializers inside the observation budget.
Leave half a block for the next expansion. A token-only edge preserves
all dominating register definitions, including the literal pool. The
ordinary checker still rejects an oversized single expansion. -/
def boundedFuse : PrefixLowering := fun e => do
  let s ← get
  if s.ops.size - s.curStart ≥ 1024 then
    let (id,rs,tok,off,count) ← allocBlockHeader []
    sealAllocatedBlock (.br id 0 0 s.liveTok)
    startAllocatedBlock id [] rs tok off count
    emitObs
  -- Seed the literal pool before the first split, so pooled registers
  -- dominate both continuations even for a comparison at function entry.
  let (e,cond) ← Scalar.fuse e
  if cond.isSome then return (e,cond)
  let rest ← match ← NatScalar.digits? e with
    | some tail => pure (some tail)
    | none => NatScalar.residue? e
  let tail := rest.getD e
  if let some split ← NatScalar.countdown? tail then return split
  if let some split ← NatScalar.comparison? tail then return split
  if rest.isSome then return ← Scalar.fuse tail
  return (tail,none)

def lowerForHeap (profileHeap : Bool) (a : CallTable) (c : LowerContext) (d : AnfFunDecl) :
    LoopOrigins × SinterFunc × ClosedTable :=
  lowerOneWithOrigins boundedFuse Tmc.eligible a c
    (if c.runtimeSize > ByteOp.prepare.toNat then prepare c.self d else d) (fun j ps b e => do
      if ← NatRange.lower boundedFuse j ps b e then return true
      lowerJoin j ps b e) profileHeap

def lowerWithOrigins := lowerForHeap false

def lower (a : CallTable) (c : LowerContext) (d : AnfFunDecl) : SinterFunc × ClosedTable :=
  (lowerWithOrigins a c d).2

end Sinter.Core.NatLoopUnswitch
