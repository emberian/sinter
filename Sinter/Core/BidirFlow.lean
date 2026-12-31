-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ArenaAnf
import Sinter.Core.RepIso

set_option autoImplicit false
namespace Sinter.Core
open Arena Perceus Perceus.CallArity

inductive FwdFact where
  | KnownCtor (tag : UInt16) (fields : SliceId)
  | KnownScalarRange (lo hi nonTagMask : UInt64)
  | KnownPap (fn : UInt32) (arity : UInt8) (caps : SliceId)
  | Top
  deriving DecidableEq, Repr, Inhabited

inductive BwdDemand where
  | Dead
  | UsedAsTagOnly
  | FieldsDemanded (fieldMask : UInt64) (callArity : UInt8)
  | EscapesWhole
  deriving DecidableEq, Repr, Inhabited

abbrev BorrowEligibility := Bool

namespace Bidir
open FwdFact BwdDemand GaloisFixpoint

/-- Absence of a reaching definition is bottom. Two different defining
slices are distinct even if their constructor tags agree. -/
abbrev Reach := Option FwdFact
def merge (x y : Reach) :=
  if x = none then y else if y = none ∨ x = y then x else some Top

def agreement : Domain Reach FwdFact where
  bot := none
  join := merge
  le x y := x = none ∨ y = some Top ∨ x = y
  refl _ := .inr (.inr rfl)
  trans := by grind
  least _ := .inl rfl
  lub := by unfold merge; grind
  rank := fun x => if x = none then 0 else if x = some Top then 2 else 1
  height := 2
  bound := by intro; split <;> first | decide | split <;> decide
  strict := by intros; grind
  γ x v := x = some v ∨ x = some Top
  sound := by grind

/-- Demand activates forward propagation. A dead definition supplies no
information to a back edge. Once activated, disagreement is permanent. -/
def reach (d : BwdDemand) (old incoming : Reach) :=
  let input := if d = Dead then old else merge old incoming
  solve agreement (merge input) none

theorem reach_least (d : BwdDemand) (old incoming : Reach) :
    let x := if d = Dead then old else merge old incoming
    merge x (reach d old incoming) = reach d old incoming ∧
    ∀ y, agreement.le (merge x y) y → agreement.le (reach d old incoming) y := by
  unfold reach
  obtain ⟨_,rfl,h,k⟩ := solve_least agreement Eq (merge (if d = Dead then old else merge old incoming))
    _ none rfl (by intro a b eq; rw [eq]) (by simp only [agreement,merge]; grind)
  exact ⟨h,k⟩

def demandJoin : BwdDemand → BwdDemand → BwdDemand
  | Dead, d | d, Dead => d
  | UsedAsTagOnly, d | d, UsedAsTagOnly => d
  | FieldsDemanded m k, FieldsDemanded n l =>
    if k = l then FieldsDemanded (m ||| n) k else EscapesWhole
  | _, _ => EscapesWhole

def Below (d e : BwdDemand) := demandJoin d e = e

theorem demand_grows (d e : BwdDemand) : Below d (demandJoin d e) := by
  cases d <;> cases e <;> simp [Below,demandJoin]
  rename_i m k n l
  by_cases h : k = l <;> simp [h,demandJoin,← UInt64.or_assoc]

theorem demand_comm (a b : BwdDemand) : demandJoin a b = demandJoin b a := by
  cases a <;> cases b <;> simp [demandJoin]
  split <;> rename_i h <;> simp [h,Ne.symm,UInt64.or_comm]

theorem demand_assoc (a b c : BwdDemand) :
    demandJoin (demandJoin a b) c = demandJoin a (demandJoin b c) := by
  cases a <;> cases b <;> cases c <;> simp [demandJoin]
  case FieldsDemanded.FieldsDemanded.FieldsDemanded m k n l p r =>
    by_cases h : k = l <;> by_cases q : l = r <;> simp_all [UInt64.or_assoc]
  all_goals
    rename_i m k n l
    by_cases h : k = l <;> simp [h]

theorem Below.trans {a b c} (ab : Below a b) (bc : Below b c) : Below a c := by
  unfold Below at *
  rw [← bc,← demand_assoc,ab]

theorem Below.mono {a b} (h : Below a b) (c : BwdDemand) :
    Below (demandJoin a c) (demandJoin b c) := by
  unfold Below at *
  rw [demand_assoc,← demand_comm (demandJoin b c) c,← demand_assoc,← demand_assoc a,
    h,demand_assoc]
  have idem : demandJoin c c = c := by cases c <;> simp [demandJoin]
  rw [idem]

theorem reach_eq (d : BwdDemand) (x y : Reach) :
    reach d x y = if d = Dead then x else merge x y := by
  unfold reach solve
  generalize (if d = Dead then x else merge x y) = i
  change merge i (merge i none) = i
  simp [merge]; exact Eq.symm

structure Cell where
  fact : Reach := none
  demand : BwdDemand := Dead
  consumes : Bool := false
  deriving DecidableEq, Repr, Inhabited

def Cell.borrow (c : Cell) : BorrowEligibility :=
  !c.consumes && match c.demand with
    | UsedAsTagOnly | FieldsDemanded _ 0 => true
    | _ => false

def Cell.le (a b : Cell) : Prop := agreement.le a.fact b.fact ∧ Below a.demand b.demand ∧
    (a.consumes = true → b.consumes = true)

@[inline] def Cell.accumulate (c : Cell) (d : BwdDemand) (consumes : Bool) (f : Reach) : Cell :=
  let u := demandJoin c.demand d
  let g := if f.isSome then reach u c.fact f else c.fact
  ⟨g,u,c.consumes || consumes⟩

theorem Cell.grows (c : Cell) (d : BwdDemand) (consumes : Bool) (f : Reach) :
    c.le (c.accumulate d consumes f) := by
  refine ⟨?_,demand_grows ..,fun h => by simp [accumulate,h]⟩
  simp only [accumulate,reach_eq,agreement,merge]
  grind

/-- A fixed contribution is monotone in the old coupled cell. This
includes activation of a previously dead reaching definition. -/
theorem Cell.monotone {a b : Cell} (h : a.le b) (d : BwdDemand) (u : Bool) (f : Reach) :
    (a.accumulate d u f).le (b.accumulate d u f) := by
  obtain ⟨h1,h2,h3⟩ := h
  have m := h2.mono d
  refine ⟨?_,m,?_⟩
  · have active (x y : BwdDemand) (le : Below x y) : y = Dead → x = Dead := by
      rintro rfl; cases x <;> simp_all [Below,demandJoin]
    have hh := active _ _ m
    simp only [accumulate,reach_eq,agreement,merge] at h1 ⊢
    grind
  · simp only [accumulate,Bool.or_eq_true]
    exact Or.imp_left h3

/-- Fresh worker IDs are module-global. Bound dense storage by the size
of this body, and retain facts for sparse binders in a separate map. -/
structure Flow where
  vars : Array Cell
  distant : Std.TreeMap Nat Cell := {}
  joins : Std.TreeMap Nat NodeId := {}
  changed : Bool := false
  rounds : Nat := 0
  deriving Inhabited

@[inline] def Flow.atVar (s : Flow) (x : Nat) : Cell :=
  if h : x < s.vars.size then s.vars[x] else s.distant.getD x {}

@[inline] def Flow.write (s : Flow) (x : Nat) (c : Cell) : Flow :=
  if h : x < s.vars.size then {s with vars := s.vars.set x c}
  else {s with distant := s.distant.insert x c}

@[inline] def Flow.note (s : Flow) (x : Nat) (d : BwdDemand) (consumes := false)
    (f : Reach := none) : Flow :=
  let c := s.atVar x
  let b := c.accumulate d consumes f
  if b = c then s else {s.write x b with changed := true}

@[inline] def Flow.use (s : Flow) (a : AnfAtom) (d : BwdDemand := EscapesWhole)
    (consumes := true) :=
  match a with
  | .var x => s.note x d consumes
  | _ => s

def Flow.useAll (s : Flow) (n : Row) (start := 0) : Flow := Id.run do
  let mut s := s
  for i in [start:n.count] do s := s.use (n.arg i)
  return s

def literal (w : UInt64) := KnownScalarRange w w (~~~w)
def atomFact (s : Flow) (a : AnfAtom) : Reach :=
  match a with
  | .scalar v => some (literal v)
  | .var x => (s.atVar x).fact

def infer (a : AnfArena) (s : Flow) (i : Nat) (n : Row) : Reach :=
  match n.op with
  | .ctor => some (KnownCtor n.tag i.toUInt32)
  | .pap =>
    match n.arg 0 with
    | .var ar => if ar ≤ 255 then some (KnownPap n.y.toUInt32 ar.toUInt8 i.toUInt32) else some Top
    | _ => some Top
  | .atom => atomFact s (n.arg 0)
  | .prim =>
    match n.aux, atomFact s (n.arg 0), atomFact s (n.arg 1) with
    | .prim op, some (.KnownScalarRange x u _), some (.KnownScalarRange y v _) =>
      if x = u ∧ y = v then some (literal (evalAnfPrim op x y)) else some Top
    | _, none, _ | _, _, none => none
    | _, _, _ => some Top
  | .proj =>
    match atomFact s (n.arg 0) with
    | some (KnownCtor _ k) =>
      match a.argAt k n.y with
      | some u => atomFact s u
      | none => some Top
    | none => none
    | _ => some Top
  | _ => some Top

-- Read only the discriminator and low lane. Keep an exact path for
-- abstract pools larger than the address space of a machine word.
private def wideVar (pool : Pool) (start k : Nat) : Option Nat :=
  let j := start + 3*k
  if pool[j]?.getD 0 = 0 then some (pool[j+1]?.getD 0).toNat else none

@[inline] private def poolVar (pool : Pool) (start k : Nat) : Option Nat :=
  if pool.size < 2^64 then
    let j := start.toUInt64 + 3*k.toUInt64
    if pool[j.toNat]?.getD 0 = 0 then some (pool[(j+1).toNat]?.getD 0).toNat else none
  else wideVar pool start k

-- Complete triples only. Even the last low lane fits without wrapping.
private theorem poolVar_eq (pool : Pool) (start stop k : Nat)
    (bound : stop ≤ pool.size) (hk : k < (stop - start) / 3) :
    poolVar pool start k = wideVar pool start k := by
  unfold poolVar
  split
  · rename_i small
    have j : (start.toUInt64 + 3*k.toUInt64).toNat = start + 3*k := by
      simp only [UInt64.toNat_add,UInt64.toNat_mul,Nat.toUInt64_eq,UInt64.toNat_ofNat',
        show (3:UInt64).toNat = 3 by rfl]
      omega
    have next : (start.toUInt64 + 3*k.toUInt64 + 1).toNat = start + 3*k+1 := by
      rw [UInt64.toNat_add,j,show (1:UInt64).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
    simp only [next,j,wideVar]
  · rfl

private def bindVars (pool : Pool) (start skip : Nat) : Nat → Flow → Flow
  | 0, s => s
  | k+1, s =>
    if k < skip then s else
    let s := match poolVar pool start k with
      | some x => s.write x {fact := some Top}
      | none => s
    bindVars pool start skip k s

-- Every binder writes the same barrier and duplicate joins are ambiguous
-- in either order. Descend through the column indices without materializing
-- a Row (or copying the operand slice) for every instruction.
private def indexRows (a : AnfArena) : Nat → Flow → Flow
  | 0, s => s
  | i+1, s => Id.run do
    let op := a.ops[i]?.getD .nil
    unless op == .jp || op == .arm || op == .reset do return indexRows a i s
    let mut s := s
    if op == .jp then
      let x := (AnfArena.low (a.data[i]?.getD 0)).toNat
      let dest := if s.joins.contains x then 0xffffffff else i.toUInt32
      s := {s with joins := s.joins.insert x dest}
    let start := a.start i
    let count := (a.ends[i]?.getD 0 - start) / 3
    return indexRows a i (bindVars a.pool start (if op == .reset then 1 else 0) count s)

/-- Rebinding barriers include arm and loop parameters, even when the
incoming path is as yet unreachable. Duplicate join IDs are ambiguous. -/
def index (a : AnfArena) : Flow :=
  let cap := a.size * 2 + a.pool.size / 3
  indexRows a a.size {vars := Array.replicate cap {}}

@[inline] def edge (a : AnfArena) (s : Flow) (n : Row) : Flow := Id.run do
  let some j := s.joins.get? n.x | return s.useAll n
  if j == 0xffffffff then return s.useAll n
  if n.count != a.countAt j then return s.useAll n
  let mut s := s
  for k in [:n.count] do
    if let some (.var p) := a.argAt j k then
      let c := s.atVar p
      s := s.use (n.arg k) c.demand c.consumes
  return s

def projectUse (s : Flow) (n : Row) (obj : AnfAtom) (i : Nat) : Flow :=
  let c := s.atVar n.x
  if i ≥ 64 then s.use obj
  else s.use obj (FieldsDemanded (1 <<< i.toUInt64) 0)
    (c.consumes || c.demand == EscapesWhole)

-- The inner reduction is commutative. A live field beyond the mask
-- or a malformed binder makes the whole scrutinee escape.
private def armFields (pool : Pool) (s : Flow) (start : Nat) :
    Nat → UInt64 → Bool → Option (UInt64 × Bool)
  | 0, mask, used => some (mask,used)
  | j+1, mask, used => do
    let p ← poolVar pool start j
    let c := s.atVar p
    if c.demand == Dead then return ← armFields pool s start j mask used
    guard (j < 64)
    armFields pool s start j (mask ||| (1 <<< j.toUInt64))
      (used || c.consumes || c.demand == EscapesWhole)

private def caseFields (a : AnfArena) (s : Flow) :
    Nat → NodeId → UInt64 → Bool → Option (UInt64 × Bool)
  | 0, _, _, _ => none
  | k+1, i, mask, used => do
    if a.ops[i.toNat]? != some .arm then return (mask,used)
    let (m,u) ← armFields a.pool s (a.start i.toNat) (a.countAt i) mask used
    caseFields a s k (a.children i).2 m u

/-- A match borrows just the tag if all bound fields are dead. A
consuming use of a field disqualifies the scrutinee for borrowing. -/
def caseUse (a : AnfArena) (s : Flow) (x fuel : Nat) (i : NodeId) (mask : UInt64)
    (used : Bool) : Flow :=
  match caseFields a s fuel i mask used with
  | none => s.note x EscapesWhole true
  | some (m,u) => s.note x (if m == 0 then UsedAsTagOnly else FieldsDemanded m 0) u

def transfer (a : AnfArena) (i : Nat) (s : Flow) : Flow := Id.run do
  let n := a.row i
  match n.op with
  | .jmp => return edge a s n
  | .cases => return caseUse a s n.x a.size n.l 0 false
  | .ret | .tail => return s.useAll n
  | .cond => return s.use (n.arg 0) UsedAsTagOnly false
  | .jp | .arm | .nil | .otherwise => return s
  | .dup | .drop | .dropReuse => return s.note n.x EscapesWhole true
  | .reset => return s.note n.y EscapesWhole true
  | _ =>
    let s := s.note n.x Dead false (infer a s i n)
    let c := s.atVar n.x
    match n.op with
    | .atom => return s.use (n.arg 0) c.demand c.consumes
    | .proj => return projectUse s n (n.arg 0) n.y
    | .result =>
      match n.aux with
      | .result none _ => return s.note n.y UsedAsTagOnly
      | .result (some k) _ => return projectUse s n (.var n.y) k
      | _ => return s.note n.y EscapesWhole true
    | .apply =>
      let d := if n.count > 256 then EscapesWhole else FieldsDemanded 0 (n.count-1).toUInt8
      return (s.use (n.arg 0) d true).useAll n 1
    | .ctor =>
      match c.fact,c.demand with
      | some (KnownCtor _ _), FieldsDemanded mask 0 =>
        let mut s := s
        for k in [:n.count] do
          if k ≥ 64 || (mask &&& (1 <<< k.toUInt64)) != 0 then s := s.use (n.arg k)
        return s
      | some (KnownCtor _ _), UsedAsTagOnly | _, Dead => return s
      | _, _ => return s.useAll n
    | .pap => return if c.demand = Dead then s else s.useAll n 1
    | .get | .len => return (s.note n.y (FieldsDemanded 1 0)).useAll n
    | .set | .push | .swap | .reuse => return (s.note n.y EscapesWhole true).useAll n
    | _ => return s.useAll n

def settle (a : AnfArena) : Nat → Flow → Flow
  | 0, s => s
  | k+1, s => Id.run do
    let mut s := {s with changed := false, rounds := s.rounds+1}
    for i in [:a.size] do s := transfer a i s
    for i in [:a.size] do s := transfer a (a.size-1-i) s
    return if s.changed then settle a k s else s

/-- At most two strict reaching transitions, one consumption bit, and
a chain of at most 67 demand transitions per register. -/
def analyze (a : AnfArena) :=
  let s := index a
  settle a (s.vars.size * 70 + 1) s

def Sim (e f : AnfExp) := ∀ ds ρ js, Same (E ds ρ js e) (E ds ρ js f)

structure Equiv (t u : Term) : Prop where
  exp : Sim t.expr u.expr
  arms : ∀ ds ρ js v, Same (branches ds ρ js v t.alts t.other)
    (branches ds ρ js v u.alts u.other)
  shape : t = .exp t.expr → u = .exp u.expr

theorem Equiv.refl (t : Term) : Equiv t t := by
  refine ⟨fun _ _ _ => Pass.refl _ _ _ _,?_,id⟩
  intro ds ρ js v
  unfold branches
  split
  · exact Pass.refl _ _ _ _
  · intro n; exact Rel.option _ (fun _ => (self ds n).1 _ _ _)

theorem Equiv.trans {s t u} (h : Equiv s t) (k : Equiv t u) : Equiv s u :=
  ⟨fun d e j => (h.exp d e j).trans (k.exp d e j),
    fun d e j v => (h.arms d e j v).trans (k.arms d e j v),k.shape ∘ h.shape⟩

theorem eqExp {e f : AnfExp} (h : Sim e f) : Equiv (.exp e) (.exp f) :=
  ⟨h,fun _ _ _ _ n => Rel.const n none,fun _ => rfl⟩

theorem liftLet {e f : AnfExp} (h : Sim e f) (x : Nat) (r : AnfRhs) (rep : SlotRep) :
    Equiv (.exp (.letVal x r e rep)) (.exp (.letVal x r f rep)) :=
  eqExp fun _ _ _ => Pass.letCongr rfl fun _ _ _ => h _ _ _

theorem liftArm {l l' r r'} (hl : Equiv l l') (hr : Equiv r r') (t : UInt16) (sc : Bool) (ps : Vars) :
    Equiv (.arms (.mk t sc ps l.expr :: r.alts) r.other)
      (.arms (.mk t sc ps l'.expr :: r'.alts) r'.other) := by
  refine ⟨fun _ _ _ => Pass.refl _ _ _ _,?_,by simp [Term.expr]⟩
  intro ds ρ js v
  have rest := hr.arms ds ρ js v
  unfold branches at rest ⊢
  cases sc <;> cases v <;> simp only [Term.alts,Term.other,findMatchingPureAlt] <;> try exact rest
  · rename_i tg vs
    by_cases he : (tg == t && ps.length == vs.length) = true <;>
      simp only [he,↓reduceIte] <;> first | exact hl.exp _ _ _ | exact rest
  · rename_i w
    by_cases he : (w == t.toUInt64 && ps.isEmpty) = true <;>
      simp only [he,↓reduceIte] <;> first | exact hl.exp _ _ _ | exact rest

set_option maxHeartbeats 800000 in
theorem liftRow (n : Row) {l l' r r'} (hl : Equiv l l') (hr : Equiv r r') :
    Equiv (n.build l r) (n.build l' r') := by
  rcases n with ⟨op,x,y,t,d,p,a,i,j⟩
  cases op <;> first | exact Equiv.refl _ | exact liftLet hl.exp _ _ _ | exact liftArm hl hr _ _ _ | skip
  case jp => exact eqExp fun _ _ _ => Pass.jpCongr (fun _ _ _ => hl.exp _ _ _) (fun _ => hr.exp _ _ _)
  case cond => exact eqExp fun _ _ _ k => (Rel.test rfl (hl.exp _ _ _ k) (hr.exp _ _ _ k)).weaken (Nat.le_succ _)
  case cases =>
    apply eqExp
    intro ds ρ js k
    simp only [Row.build,Row.assemble,eCases]
    exact (Rel.option _ (fun v => hl.arms ds ρ js v k)).both
  case otherwise =>
    exact ⟨fun _ _ _ => Pass.refl _ _ _ _,fun _ _ _ _ => hl.exp _ _ _,by simp [Row.build,Row.assemble,Term.expr]⟩
  case reset =>
    apply eqExp
    intro ds ρ js k
    rw [peelE,peelE]
    apply Rel.both
    simp only [Row.build,Row.assemble,evalPureExp.eq_def (_+1)]
    simp only [Row.atoms]
    cases ρ.lookup? y with
    | none => exact Rel.const _ none
    | some v =>
      cases v <;> try exact Rel.const _ none
      rename_i tag fs
      by_cases ht : (fs.length == (names (decode a.toList)).headD 0 && (names (decode a.toList).tail).length == (names (decode a.toList)).headD 0) = true
      · simp only [ht,ite_true]; exact hl.exp _ _ _ k
      · simp only [ht,ite_false]; exact Rel.const _ none
  all_goals
    apply eqExp
    intro ds ρ js k
    rw [peelE,peelE]
    exact (hl.exp _ _ _ k).both

open AnfArena

theorem read_prefix (a : AnfArena) (i : NodeId) {j k : Nat} (lt : i.toNat < j) (le : j ≤ k) :
    read (a.scan k) i = read (a.scan j) i := by
  induction k with
  | zero => obtain rfl : j = 0 := (by omega); rfl
  | succ k ih =>
    by_cases h : j ≤ k
    · rw [scan,← ih h]
      unfold AnfArena.read
      rw [prior (by simp; omega)]
    · obtain rfl : j = k+1 := (by omega); rfl

def before (a : AnfArena) (i : Nat) (j : NodeId) :=
  if j.toNat < i then a.view j else Term.bad

theorem before_eq (a : AnfArena) {i : Nat} (hi : i ≤ a.size) (j : NodeId) :
    read (a.scan i) j = before a i j := by
  unfold before
  split
  next h => exact (read_prefix a j h hi).symm
  next h => simp [AnfArena.read,Array.getElem?_eq_none (by simp; omega : (a.scan i).size ≤ j.toNat)]

theorem unfoldView (a : AnfArena) (i : NodeId) (hi : i.toNat < a.size) :
    let n := a.row i.toNat
    a.view i = n.build (before a i.toNat n.l) (before a i.toNat n.r) := by
  unfold view
  rw [read_prefix a i (Nat.lt_succ_self _) hi,scan]
  simp only [AnfArena.read,Array.getElem?_push,size_scan,Nat.lt_irrefl,↓reduceIte,Option.getD_some]
  rw [step,before_eq a (Nat.le_of_lt hi),before_eq a (Nat.le_of_lt hi)]

/-- Only direct, preceding edges can be opened by a local rewrite. -/
structure Peek (a : AnfArena) (i : NodeId) where
  row : Row
  eq : a.view i = row.build (a.view row.l) (a.view row.r)

def peek (a : AnfArena) (i : NodeId) : Option (Peek a i) :=
  let n := a.row i.toNat
  if h : i.toNat < a.size ∧
      (n.op = .ret ∨ n.op = .jmp ∨ n.l.toNat < i.toNat ∧ n.r.toNat < i.toNat) then
    some ⟨n,by
      rw [unfoldView a i h.1]
      change n.build _ _ = _
      rcases h.2 with h|h|⟨l,r⟩
      · simp [Row.build,Row.assemble,h]
      · simp [Row.build,Row.assemble,h]
      · simp [before,l,r,n] at *⟩
  else none

structure Result (a : AnfArena) (t : Term) where
  id : NodeId
  out : AnfArena
  ext : a.Extends out
  lt : id.toNat < out.size
  ok : Equiv t (out.view id)

def localTerm (a : AnfArena) (n : Row) := n.build (a.view n.l) (a.view n.r)

def keep (a : AnfArena) (n : Row) : Option (Result a (localTerm a n)) :=
  if h : a.size < 2^32 ∧ fits n then
    some ⟨a.size.toUInt32,a.push n,extends_push a n,by simp [Nat.mod_eq_of_lt h.1],
      by rw [view_push _ _ h.2 h.1]; exact Equiv.refl _⟩
  else none

/-- Separate matching from emission so failure does not retain a shared
reference to the output buffers on the successful allocation path. -/
abbrev Patch (t : Term) := (out : AnfArena) → Option (Result out t)

def replaceWith {t u : Term} (p : Writer u) (h : Equiv t u) : Patch t := fun a => do
  let b ← p a
  return ⟨b.id,b.arena,b.ext,b.lt,by rw [b.ok]; exact h⟩

theorem atoms1 (n : Row) (h : n.args.size = 3) : n.atoms = [n.arg 0] := by
  simp only [Row.atoms,Row.arg,operand,← Array.getElem?_toList]
  rw [← Array.length_toList] at h
  generalize n.args.toList = xs at *
  match xs with
  | [a,b,c] =>
    by_cases ha : a = 0
    · subst a; rfl
    · simp [decode,ha]
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at h

theorem atoms2 (n : Row) (h : n.args.size = 6) : n.atoms = [n.arg 0,n.arg 1] := by
  simp only [Row.atoms,Row.arg,operand,← Array.getElem?_toList]
  rw [← Array.length_toList] at h
  generalize n.args.toList = xs at *
  match xs with
  | [a,b,c,d,e,f] =>
    by_cases ha : a = 0 <;> by_cases hd : d = 0 <;> simp [decode,ha,hd]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h

def retArg (a : AnfArena) (i : NodeId) :
    Option {u : AnfAtom // a.view i = .exp (.ret u)} := do
  let p ← peek a i
  if h : p.row.op = .ret ∧ p.row.args.size = 3 then
    return ⟨p.row.arg 0,by rw [p.eq]; simp [Row.build,Row.assemble,h.1,atoms1 _ h.2]⟩
  else none

structure Projection (a : AnfArena) (i : NodeId) where
  x : Nat
  y : Nat
  k : Nat
  rep : SlotRep
  ok : a.view i = .exp (.letVal y (.projField x k) (.ret (.var y)) rep)

def projection (a : AnfArena) (i : NodeId) : Option (Projection a i) := do
  let p ← peek a i
  let r ← retArg a p.row.l
  if h : p.row.op = .proj ∧ p.row.args.size = 3 ∧ r.val = .var p.row.x then
    match he : p.row.arg 0 with
    | .var x => return ⟨x,p.row.x,p.row.y,p.row.rep,by
        rw [p.eq,r.property,h.2.2]
        simp [Row.build,Row.assemble,Row.mkRhs,h.1,atoms1 _ h.2.1,he,names,Term.expr]⟩
    | _ => none
  else none

/-- Strict bindings can be discarded only when evaluation is total. -/
def Total (r : AnfRhs) := ∀ (ds : Table) (ρ : PureEnv), ∃ v, ∀ k, evalPureRhs (k+1) ds ρ r = some v

def rawLeaf (n : Row) {t : Term} (eq : ∀ l r, n.build l r = t) : Writer t := fun a =>
  if h : a.size < 2^32 ∧ fits n then
    some ⟨a.size.toUInt32,a.push n,extends_push a n,by simp [Nat.mod_eq_of_lt h.1],
      by rw [view_push _ _ h.2 h.1]; exact eq _ _⟩
  else none

def returned (u : AnfAtom) : Writer (.exp (.ret u)) :=
  match u with
  | .scalar v => rawLeaf {op := .ret,args := #[1,v.toUInt32,(v >>> 32).toUInt32]}
      (by intros; simp [Row.build,Row.assemble,Row.atoms,decode])
  | .var x =>
    if h : x < 2^32 then
      rawLeaf {op := .ret,args := #[0,UInt32.ofNatLT x h,0]}
        (by intros; simp [Row.build,Row.assemble,Row.atoms,decode])
    else fun _ => none

def pairWorker (j x y dst : Nat) (p : Pool) (u v : AnfAtom) (h : decode p.toList = [u,v]) :
    Writer (.exp (.jp j [x,y] (.ret (.var dst)) (.jmp j [u,v]))) := fun a => do
  if hxy : x < 2^32 ∧ y < 2^32 then
    let l ← returned (.var dst) a
    let jump : Writer (.exp (.jmp j [u,v])) := rawLeaf {op := .jmp,x := j,args := p}
      (by intros; simp [Row.build,Row.assemble,Row.atoms,h])
    let r ← jump l.arena
    let n : Row := {op := .jp,x := j,args :=
      #[0,UInt32.ofNatLT x hxy.1,0,0,UInt32.ofNatLT y hxy.2,0],l := l.id,r := r.id}
    if bound : r.arena.size < 2^32 ∧ fits n then
      return ⟨r.arena.size.toUInt32,r.arena.push n,
        (l.ext.trans r.ext).trans (extends_push r.arena n),by simp [Nat.mod_eq_of_lt bound.1],by
          rw [view_push _ _ bound.2 bound.1]
          simp only [n,r.ext.2 _ l.lt,l.ok,r.ok]
          simp [Row.build,Row.assemble,Row.atoms,Term.expr,decode,names]⟩
    else none
  else none

theorem failLet {ds : Table} {ρ : PureEnv} {js : Stack} {e : AnfExp}
    {x : Nat} {rep : SlotRep} {r : AnfRhs} (h : ∀ i, evalPureRhs (i+1) ds ρ r = none) :
    E ds ρ js (.letVal x r e rep) = now none := by
  rw [eLet]
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => simp [later,seqR,R,h,now]

theorem projectRet {x y i : Nat} {tag : UInt16} {p q : SlotRep}
    {xs : List AnfAtom} {u : AnfAtom}
    (get : xs[i]? = some u) (deps : ∀ z ∈ fv xs, z ∈ av u) :
    Sim (.letVal x (.ctorBox tag xs) (.letVal y (.projField x i) (.ret (.var y)) q) p) (.ret u) := by
  intro ds ρ js k
  cases hu : evalPureAtom ρ u with
  | none =>
    have empty : evalPureAtoms ρ xs = none := by
      cases he : evalPureAtoms ρ xs with
      | none => rfl
      | some vs =>
        have lt : i < vs.length := by
          rw [← evalLength he]
          apply Nat.lt_of_not_ge
          intro le
          rw [List.getElem?_eq_none le] at get
          contradiction
        have h := Pass.project he get
        rw [hu,List.getElem?_eq_getElem lt] at h
        contradiction
    rw [failLet (by intro; simp [evalPureRhs,empty]),eRet,hu]
    exact (Rel.const _ none).right
  | some v =>
    have bound : Bound (av u) ρ := by
      intro z hz
      cases u with
      | scalar => contradiction
      | var w => simp [av] at hz; subst z; exact ⟨v,hu⟩
    obtain ⟨vs,hv,_⟩ := available bound deps
    rw [constantLet (v := .ctor tag vs) (by intro; simp [evalPureRhs,hv]),
      constantLet (v := v) (by intro; simp [evalPureRhs,lookup,Pass.project hv get,hu]),eRet,eRet,hu]
    simp only [evalPureAtom,lookup,ite_true]
    exact (Rel.const _ _).both.left.left

/-- Check literal lanes directly in the flat pool. The logical list is
used only by the proof. -/
def constants (p : Pool) : Nat → Bool
  | 0 => true
  | k+1 => p[k*3]?.getD 0 != 0 && constants p k

theorem constants_ok (p : Pool) (k : Nat) (hs : p.size = 3*k) (h : constants p k = true)
    (ρ : PureEnv) : ∃ vs, evalPureAtoms ρ (decode p.toList) = some vs := by
  have each (i : Nat) (hi : i < k) : p[i*3]?.getD 0 ≠ 0 := by
    clear hs
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [constants,Bool.and_eq_true,bne_iff_ne] at h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact ih h.2 lt
      · exact h.1
  simp only [← Array.getElem?_toList] at each
  rw [← Array.length_toList] at hs
  clear h
  generalize p.toList = xs at *
  induction k generalizing xs with
  | zero => simp at hs; subst xs; exact ⟨[],rfl⟩
  | succ k ih =>
    match xs with
    | [] | [_] | [_,_] => simp at hs <;> omega
    | a::b::c::xs =>
      have ha : a ≠ 0 := each 0 (Nat.zero_lt_succ _)
      obtain ⟨vs,hv⟩ := ih xs (by simp at hs; omega) (fun i hi => by
        specialize each (i+1) (by omega)
        rwa [Nat.succ_mul,List.getElem?_cons_succ,List.getElem?_cons_succ,
          List.getElem?_cons_succ] at each)
      exact ⟨.scalar (join32 b c) :: vs,by simp [decode,ha,evalPureAtoms,evalPureAtom,hv]⟩

theorem get_operand (p : Pool) (i : Nat) (h : 3*i+3 ≤ p.size) :
    (decode p.toList)[i]? = some (operand p i) := by
  simp only [operand,← Array.getElem?_toList]
  rw [← Array.length_toList] at h
  generalize p.toList = xs at *
  induction i generalizing xs with
  | zero =>
    match xs with
    | [] | [_] | [_,_] => simp at h
    | a::b::c::xs => by_cases ha : a = 0 <;> simp [decode,ha]
  | succ i ih =>
    match xs with
    | [] | [_] | [_,_] => simp at h <;> omega
    | a::b::c::xs =>
      have he := ih xs (by simp at h; omega)
      by_cases ha : a = 0 <;> simp [decode,ha,he,Nat.mul_succ,
        show 3*i+3+1 = 3*i+1+3 by omega, show 3*i+3+2 = 3*i+2+3 by omega]

theorem length_decode (xs : List UInt32) : (decode xs).length = xs.length / 3 := by
  match xs with
  | [] | [_] | [_,_] => simp [decode]
  | a::b::c::rest =>
    by_cases h : a = 0 <;> simp [decode,h,length_decode rest] <;> omega

theorem count_ok (n : Row) : n.atoms.length = n.count := by
  unfold Row.atoms Row.count
  rw [← Array.length_toList]
  exact length_decode _

/-- Preserve strict failure when projecting a variable. Every discarded
operand must be a literal or another occurrence of the selected name. -/
def onlyNeeds (n : Row) (u : AnfAtom) : Nat → Bool
  | 0 => true
  | k+1 => match n.arg k with
    | .scalar _ => onlyNeeds n u k
    | .var y => u == .var y && onlyNeeds n u k

theorem onlyNeeds_ok {n : Row} {u : AnfAtom} (h : onlyNeeds n u n.count = true) :
    ∀ z ∈ fv n.atoms, z ∈ av u := by
  intro z hz
  obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,lt,eq⟩ := List.getElem_of_mem ha
  have e : n.arg i = a := by
    have ht := lt
    rw [count_ok,Row.count] at ht
    exact Option.some.inj ((get_operand n.args i (by omega)).symm.trans
      ((List.getElem?_eq_getElem lt).trans (congrArg some eq)))
  rw [count_ok] at lt
  suffices ∀ k, i < k → onlyNeeds n u k = true → z ∈ av u from this _ lt h
  intro k
  induction k with
  | zero => intro; omega
  | succ k ih =>
    intro l t
    rw [onlyNeeds] at t
    split at t
    next y hy =>
      apply ih _ t
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with ll|rfl
      · exact ll
      · rw [← e,hy] at hz; contradiction
    next y hy =>
      obtain ⟨rfl,t⟩ := Bool.and_eq_true_iff.mp t |>.imp_left eq_of_beq
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with ll|rfl
      · exact ih ll t
      · rw [← hy,e]; exact hz

def foldProject (a : AnfArena) (n : Row) : Option (Patch (localTerm a n)) := do
  let p ← projection a n.l
  if h : n.op = .ctor ∧ p.x = n.x ∧ 3*p.k+3 ≤ n.args.size ∧
      onlyNeeds n (n.arg p.k) n.count = true then
    return replaceWith (returned (n.arg p.k)) (by
      simp only [localTerm,Row.build,Row.assemble,Row.mkRhs,h.1,p.ok,h.2.1,Term.expr]
      apply eqExp
      exact projectRet (get_operand _ _ h.2.2.1) (onlyNeeds_ok h.2.2.2))
  else none

/-- Reuse the former projection destination for the second worker lane.
Both operands are evaluated in parallel by the jump. -/
theorem worker {j x y z i : Nat} {p q : SlotRep} {tag : UInt16} {u v : AnfAtom}
    (ne : x ≠ y) (hi : i = 0 ∨ i = 1) :
    Sim (.jp j [x] (.letVal y (.projField x i) (.ret (.var y)) p)
        (.letVal z (.ctorBox tag [u,v]) (.jmp j [.var z]) q))
      (.jp j [x,y] (.ret (.var (if i = 0 then x else y))) (.jmp j [u,v])) := by
  intro ds ρ js
  apply (RepIso.ctor tag 2).factorJoin rfl
  · intro k ls rs _ fields
    rcases fields with ⟨fs,h⟩
    match fs with
    | [a,b] =>
      have val (m : Nat) :
          evalPureRhs (m+1) ds (ρ.bind x (.ctor tag [a,b])) (.projField x i) =
            some (if i = 0 then a else b) := by
        rcases hi with rfl|rfl <;> simp [evalPureRhs,lookup]
      simp only [RepIso.ctor]
      rw [constantLet val,eRet,eRet]
      change Rel _ (later (later (now (evalPureAtom _ _))))
        (later (now (evalPureAtom ((ρ.bind x a).bind y b) _)))
      rcases hi with rfl|rfl <;> simp [evalPureAtom,lookup,Ne.symm ne] <;>
        exact (Rel.const _ _).both.left
    | [] | [_] | _::_::_::_ => simp at h
  · intro ls rs hp k
    rw [eJmp]
    cases hv : evalPureAtoms ρ [u,v] with
    | none =>
      rw [failLet (by intro; simp [evalPureRhs,hv])]
      exact (Rel.const _ none).right
    | some vs =>
      have hl : vs.length = 2 := (evalLength hv).symm
      rw [constantLet (v := .ctor tag vs) (by intro; simp [evalPureRhs,hv]),eJmp]
      simp only [evalPureAtoms,evalPureAtom,lookup,ite_true,Option.elim]
      exact (hp ⟨vs,hl⟩ k).both.left

def splitJoin (s : Flow) (a : AnfArena) (n : Row) : Option (Patch (localTerm a n)) := do
  let w ← projection a n.l
  let b ← peek a n.r
  let e ← peek a b.row.l
  let .FieldsDemanded _ 0 := (s.atVar w.x).demand | none
  let .some (.KnownCtor _ _) := (s.atVar b.row.x).fact | none
  if h : n.op = .jp ∧ n.args.size = 3 ∧ n.arg 0 = .var w.x ∧
      b.row.op = .ctor ∧ b.row.args.size = 6 ∧
      e.row.op = .jmp ∧ e.row.x = n.x ∧ e.row.args.size = 3 ∧ e.row.arg 0 = .var b.row.x ∧
      w.x ≠ w.y ∧ (w.k = 0 ∨ w.k = 1) then
    let u := b.row.arg 0
    let v := b.row.arg 1
    let dst := if w.k = 0 then w.x else w.y
    let out := pairWorker n.x w.x w.y dst b.row.args u v (atoms2 _ h.2.2.2.2.1)
    return replaceWith out (by
      obtain ⟨op,size,arg,box,bs,jmp,j,es,ea,ne,hi⟩ := h
      simp only [localTerm,w.ok,b.eq,e.eq,Row.build,Row.assemble,Row.mkRhs,op,box,jmp,
        atoms1 _ size,arg,atoms2 _ bs,atoms1 _ es,ea,j,Term.expr]
      exact eqExp (worker ne hi))
  else none

theorem retLet (ds : Table) (ρ : PureEnv) (js : Stack) (x : Nat) (r : AnfRhs) (rep : SlotRep) :
    E ds ρ js (.letVal x r (.ret (.var x)) rep) = later (R ds ρ r) := by
  rw [eLet]
  funext k
  match k with
  | 0 | 1 => rfl
  | i+2 =>
    simp only [later,seqR,eRet,evalPureAtom,lookup,ite_true,now]
    cases R ds ρ r (i+1) <;> rfl

theorem evalAppendEq (ρ : PureEnv) (as bs : List AnfAtom) :
    evalPureAtoms ρ (as ++ bs) = (evalPureAtoms ρ as).bind
      fun vs => (evalPureAtoms ρ bs).map (vs ++ ·) := by
  induction as with
  | nil => simp [evalPureAtoms]
  | cons a as ih =>
    simp only [List.cons_append,evalPureAtoms,ih]
    cases evalPureAtom ρ a <;> cases evalPureAtoms ρ as <;> cases evalPureAtoms ρ bs <;> rfl

theorem saturate {x y f ar : Nat} {cs vs : List AnfAtom} {p q : SlotRep}
    (arity : cs.length + vs.length = ar) (ne : AnfAtom.var x ∉ vs) :
    Sim (.letVal x (.mkPap f ar cs) (.letVal y (.applyN (.var x) vs) (.ret (.var y)) p) q)
      (.tailCall f (cs ++ vs)) := by
  intro ds ρ js k
  rw [eTail,evalAppendEq]
  cases hu : evalPureAtoms ρ cs with
  | none =>
    rw [failLet (by intro; simp [evalPureRhs,hu])]
    exact (Rel.const _ none).right
  | some as =>
    rw [constantLet (v := .pap f ar as) (by intro; simp [evalPureRhs,hu]),retLet,rApply]
    have hv : Agree (fv vs) (ρ.bind x (.pap f ar as)) ρ := by
      intro z hz
      have h : x ≠ z := by
        rintro rfl
        obtain ⟨a,ha,e⟩ := List.mem_flatMap.mp hz
        cases a <;> simp [av] at e
        subst_vars; contradiction
      rw [lookup,ite_eq_right h]
    rw [hv.atoms]
    simp only [evalPureAtom,lookup,ite_true,Option.bind_some]
    cases he : evalPureAtoms ρ vs with
    | none => exact (Rel.const _ none).both.left.left
    | some bs =>
      have h : (as ++ bs).length = ar := by rw [List.length_append,← evalLength hu,← evalLength he,arity]
      simp only [exactCall ds f ar as bs h,Option.map_some,Option.elim]
      exact ((self ds k).2.1 _ _).both.left.left.left

theorem decode_append (xs ys : List UInt32) (len : xs.length % 3 = 0) :
    decode (xs ++ ys) = decode xs ++ decode ys := by
  match xs with
  | [] => rfl
  | [_] | [_,_] => simp at len
  | a::b::c::rest =>
    have h : rest.length % 3 = 0 := by simp at len; omega
    by_cases ha : a = 0 <;> simp [decode,ha,decode_append rest ys h]

def tailPool (n : Row) := n.args.extract 3 n.args.size

theorem atoms_cons (n : Row) (h : 3 ≤ n.args.size) :
    n.atoms = n.arg 0 :: decode (tailPool n).toList := by
  simp only [Row.atoms,Row.arg,operand,tailPool,← Array.getElem?_toList,Array.toList_extract]
  rw [← Array.length_toList] at h ⊢
  generalize n.args.toList = xs at *
  match xs with
  | [] | [_] | [_,_] => simp at h
  | a::b::c::xs => by_cases ha : a = 0 <;> simp [decode,ha,List.extract]

def avoids (p : Pool) (x : Nat) : Nat → Bool
  | 0 => true
  | k+1 => operand p k != .var x && avoids p x k

theorem avoids_ok {p : Pool} {x : Nat} (h : avoids p x (p.size/3) = true) :
    AnfAtom.var x ∉ decode p.toList := by
  intro hx
  obtain ⟨i,lt,get⟩ := List.getElem_of_mem hx
  rw [length_decode,Array.length_toList] at lt
  have go (k : Nat) (a : avoids p x k = true) (l : i < k) : operand p i ≠ .var x := by
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [avoids,Bool.and_eq_true,bne_iff_ne] at a
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with ll|rfl
      · exact ih a.2 ll
      · exact a.1
  apply go _ h lt
  exact Option.some.inj ((get_operand p i (by omega)).symm.trans ((List.getElem?_eq_getElem
    (by rw [length_decode,Array.length_toList]; exact lt)).trans (congrArg some get)))

def foldPap (arity call : UInt8) (a : AnfArena) (n : Row) : Option (Patch (localTerm a n)) := do
  let p ← peek a n.l
  let r ← retArg a p.row.l
  let caps := tailPool n
  let args := tailPool p.row
  if h : n.op = .pap ∧ 3 ≤ n.args.size ∧ n.arg 0 = .var arity.toNat ∧
      p.row.op = .apply ∧ 3 ≤ p.row.args.size ∧ p.row.arg 0 = .var n.x ∧
      caps.size % 3 = 0 ∧ caps.size / 3 + call.toNat = arity.toNat ∧
      args.size / 3 = call.toNat ∧ avoids args n.x (args.size/3) = true ∧ r.val = .var p.row.x then
    let t : Writer (.exp (.tailCall n.y (decode caps.toList ++ decode args.toList))) :=
      rawLeaf {op := .tail,x := n.y,args := caps ++ args} (by
        intro l r
        simp [Row.build,Row.assemble,Row.atoms,decode_append _ _ (by simpa using h.2.2.2.2.2.2.1 :
          caps.toList.length % 3 = 0)])
    return replaceWith t (by
      obtain ⟨op,size,ar,app,ps,clos,_,len,argc,ne,dst⟩ := h
      simp only [localTerm,Row.build,Row.assemble,Row.mkRhs,op,app,p.eq,r.property,dst,
        atoms_cons _ size,atoms_cons _ ps,ar,clos,Term.expr]
      exact eqExp (saturate (cs := decode caps.toList) (vs := decode args.toList) (ar := arity.toNat)
        (by rw [length_decode,length_decode,Array.length_toList,Array.length_toList,argc,len]) (avoids_ok ne)))
  else none

/-- Follow the first matching alternative, including arity. A scalar
answer does not depend on the field binders or the discarded shell. -/
def Selected (a : AnfArena) (i : NodeId) (tag : UInt16) (width : Nat) (w : UInt64) :=
  ∀ ds ρ js (vs : List PureVal), vs.length = width →
    branches ds ρ js (.ctor tag vs) (a.view i).alts (a.view i).other =
      E ds ρ js (.ret (.scalar w))

def select (a : AnfArena) (tag : UInt16) (width : Nat) :
    Nat → (i : NodeId) → Option {w : UInt64 // Selected a i tag width w}
  | 0, _ => none
  | fuel+1, i => do
    let p ← peek a i
    if op : p.row.op = .arm then
      if hit : p.row.x = 0 ∧ tag = p.row.tag ∧ p.row.count = width then
        let u ← retArg a p.row.l
        match hw : u.val with
        | .scalar w => return ⟨w,by
          intro ds ρ js vs hv
          simp [p.eq,op,Row.build,Row.assemble,Term.alts,Term.other,u.property,hw,Term.expr,
            branches,findMatchingPureAlt,hit.1,hit.2.1,names,count_ok,hit.2.2,hv,eRet,evalPureAtom]⟩
        | _ => none
      else
        let w ← select a tag width fuel p.row.r
        return ⟨w.val,by
          intro ds ρ js vs hv
          rw [p.eq,← w.property ds ρ js vs hv]
          by_cases z : p.row.x = 0
          · have no : (tag == p.row.tag && p.row.count == width) = false := by
              simp [z] at hit
              simpa [Bool.eq_false_iff] using hit
            simp only [Row.build,Row.assemble,op,Term.alts,Term.other,branches,z,bne_self_eq_false,
              findMatchingPureAlt,names,List.length_map,count_ok,hv,no,Bool.false_eq_true,ite_false]
          · simp [Row.build,Row.assemble,op,Term.alts,Term.other,branches,z,findMatchingPureAlt]⟩
    else if op : p.row.op = .otherwise then
      let u ← retArg a p.row.l
      match hw : u.val with
      | .scalar w => return ⟨w,by
          intro ds ρ js vs hv
          simp [p.eq,op,Row.build,Row.assemble,Term.alts,Term.other,u.property,hw,Term.expr,
            branches,findMatchingPureAlt,Option.elim]⟩
      | _ => none
    else none

def foldCases (a : AnfArena) (n : Row) : Option (Patch (localTerm a n)) := do
  let c ← peek a n.l
  if h : n.op = .ctor ∧ c.row.op = .cases ∧ c.row.x = n.x ∧
      n.args.size = 3*n.count ∧ constants n.args n.count = true then
    let w ← select a n.tag n.count a.size c.row.l
    return replaceWith (returned (.scalar w.val)) (by
      obtain ⟨op,co,cx,len,closed⟩ := h
      simp only [localTerm,c.eq,Row.build,Row.assemble,Row.mkRhs,op,co,cx,Term.expr]
      apply eqExp
      intro ds ρ js k
      obtain ⟨vs,hv⟩ := constants_ok _ _ len closed ρ
      change evalPureAtoms ρ n.atoms = some vs at hv
      have hl : vs.length = n.count := (evalLength hv).symm.trans (count_ok n)
      rw [constantLet (v := .ctor n.tag vs) (by intro; simp [evalPureRhs,hv]),eCases]
      simp only [lookup,ite_true,Option.elim,w.property ds _ js vs hl,eRet,evalPureAtom]
      exact (Rel.const _ _).both.left.left)
  else none

/-- A one-word overapproximation of reads in a continuation. Collisions
only prevent an edit. This is computed alongside relocation, independently
of the precision of the solver, and never inspects a decoded tree. -/
def bit (x : Nat) := (1 : UInt64) <<< x.toUInt64
def Clear (w : UInt64) (x : Nat) := w &&& bit x = 0
instance (w : UInt64) (x : Nat) : Decidable (Clear w x) := inferInstanceAs (Decidable (_ = _))

theorem Clear.both {m n : UInt64} {x} (h : Clear (m ||| n) x) : Clear m x ∧ Clear n x := by
  unfold Clear at *
  rw [← UInt64.toNat_inj,UInt64.toNat_and,UInt64.toNat_or,Nat.and_or_distrib_right] at h
  simpa [← UInt64.toNat_inj,UInt64.toNat_and] using h

theorem bit_ne (x : Nat) : bit x ≠ 0 := by
  intro e
  have h := congrArg UInt64.toNat e
  rw [bit,UInt64.toNat_shiftLeft,show (1:UInt64).toNat = 1 by rfl,
    Nat.one_shiftLeft,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))] at h
  exact (Nat.ne_of_gt (Nat.two_pow_pos _)) h

theorem blocked (x : Nat) : ¬ Clear 0xffffffffffffffff x := by
  change ¬ (~~~(0 : UInt64)) &&& bit x = 0
  simpa using bit_ne x

def atomBits : AnfAtom → UInt64
  | .var x => bit x
  | _ => 0

def poolBits (p : Pool) : Nat → UInt64 → UInt64
  | 0, m => m
  | i+1, m => poolBits p i (m ||| atomBits (operand p i))

theorem pool_clear (p : Pool) {i x} (hi : i < p.size/3)
    (h : Clear (poolBits p (p.size/3) 0) x) : operand p i ≠ .var x := by
  suffices ∀ k m, i < k → Clear (poolBits p k m) x → operand p i ≠ .var x from this _ _ hi h
  have mono (k m) (a : Clear (poolBits p k m) x) : Clear m x := by
    induction k generalizing m with
    | zero => exact a
    | succ k ih => exact (ih _ a).both.1
  intro k
  induction k with
  | zero => intro _ lt; omega
  | succ k ih =>
    intro m lt a
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with le|rfl
    · exact ih _ le a
    · have t := (mono i (m ||| atomBits (operand p i)) a).both.2
      intro e
      simp [Clear,e,atomBits,bit_ne] at t

def Stable (e : AnfExp) (x : Nat) :=
  ∀ ds (ρ σ : PureEnv) js, (∀ y, x ≠ y → ρ.lookup? y = σ.lookup? y) →
    Same (E ds ρ js e) (E ds σ js e)

def Covers (t : Term) (m : UInt64) :=
  ∀ x, Clear m x → t = .exp t.expr ∧ Stable t.expr x

theorem Covers.move {t u m} (c : Covers t m) (h : Equiv t u) : Covers u m := by
  intro x miss
  obtain ⟨eq,st⟩ := c x miss
  exact ⟨h.shape eq,fun d ρ σ j e => (Same.trans (fun k => (h.exp d ρ j k).symm)
    (st d ρ σ j e)).trans (h.exp d σ j)⟩

def summary (n : Row) (l r : UInt64) : UInt64 :=
  let m := poolBits n.args n.count 0
  match n.op with
  | .ret | .jmp | .tail => m
  | .atom | .prim | .ctor | .fields | .array | .direct | .runtime => m ||| l
  | .jp | .cond => m ||| l ||| r
  | _ => 0xffffffffffffffff

theorem atomsAgreement {n : Row} {x : Nat} {ρ σ : PureEnv}
    (miss : Clear (poolBits n.args n.count 0) x)
    (eq : ∀ y, x ≠ y → ρ.lookup? y = σ.lookup? y) : Agree (fv n.atoms) ρ σ := by
  intro y hy
  apply eq
  rintro rfl
  obtain ⟨a,ha,e⟩ := List.mem_flatMap.mp hy
  cases a with
  | scalar => contradiction
  | var z =>
    simp only [av,List.mem_singleton] at e
    subst z
    obtain ⟨i,lt,h⟩ := List.getElem_of_mem ha
    rw [count_ok] at lt
    unfold Row.count at lt
    apply pool_clear n.args lt miss
    exact Option.some.inj ((get_operand n.args i (by omega)).symm.trans
      ((List.getElem?_eq_getElem _).trans (congrArg some h)))

theorem headAgree {as : List AnfAtom} {ρ σ} (a : Agree (fv as) ρ σ) :
    Agree (av (as.headD (.scalar 0))) ρ σ := by
  cases as with
  | nil => simp [Agree,av]
  | cons => exact a.l

theorem pairAgree {as : List AnfAtom} {ρ σ} (a : Agree (fv as) ρ σ) :
    Agree (av (as.headD (.scalar 0)) ++ av (as[1]?.getD (.scalar 0))) ρ σ := by
  match as with
  | [] => simp [Agree,av]
  | [_] => simpa [fv,av] using a
  | x::y::zs =>
    intro z hz
    exact List.mem_append.mp hz |>.elim (a.l z) (a.r.l z)

theorem stableLet {e : AnfExp} {x y : Nat} {p r} (st : Stable e x)
    (hr : ∀ ρ σ : PureEnv, (∀ z, x ≠ z → ρ.lookup? z = σ.lookup? z) → Agree (reads r) ρ σ) :
    Stable (.letVal y r e p) x := by
  intro ds ρ σ js eq
  apply Pass.letCongr ((hr ρ σ eq).rhs ds)
  intro _ v _
  apply st
  intro z ne
  rw [lookup,lookup,eq _ ne]

set_option maxHeartbeats 600000 in
theorem coverRow (n : Row) {l r : Term} {m k : UInt64} (hl : Covers l m) (hr : Covers r k) :
    Covers (n.build l r) (summary n m k) := by
  intro x miss
  have ag := @atomsAgreement n x
  rcases n with ⟨op,y,z,t,d,p,a,i,j⟩
  cases op <;> simp only [summary] at miss <;> try exact (blocked _ miss).elim
  all_goals refine ⟨rfl,?_⟩
  case ret =>
    intro ds ρ σ js eq u
    simp only [Row.build,Row.assemble,Term.expr,eRet,(headAgree (ag miss eq)).atom]
    exact (Rel.const _ _).both
  case jmp =>
    intro ds ρ σ js eq u
    simp only [Row.build,Row.assemble,Term.expr,eJmp,(ag miss eq).atoms]
    exact (Rel.option _ (fun _ => by
      unfold J
      split
      · split <;> first | exact (self ds u).1 _ _ _ | exact Rel.const u none
      · exact Rel.const u none)).both
  case tail =>
    intro ds ρ σ js eq u
    simp only [Row.build,Row.assemble,Term.expr,eTail,(ag miss eq).atoms]
    exact (Rel.option _ ((self ds u).2.1 y)).both
  case cond =>
    intro ds ρ σ js eq u
    exact (Rel.test (headAgree (ag miss.both.1.both.1 eq)).atom
      ((hl x miss.both.1.both.2).2 ds ρ σ js eq u)
      ((hr x miss.both.2).2 ds ρ σ js eq u)).weaken (Nat.le_succ _)
  case jp =>
    intro ds ρ σ js eq
    apply Pass.jpCongr
    · intro vs len ls
      apply (hl x miss.both.1.both.2).2
      intro z ne
      by_cases h : z ∈ names (decode a.toList)
      · obtain ⟨_,a,b⟩ := inside ρ σ len z h
        exact a.trans b.symm
      · simp only [Row.atoms]
        rw [outside _ _ _ _ h,outside _ _ _ _ h]; exact eq z ne
    · exact fun _ => (hr x miss.both.2).2 _ _ _ _ eq
  all_goals
    apply stableLet (hl x miss.both.2).2
    intro ρ σ eq
    have h := ag miss.both.1 eq
    first | exact h | exact headAgree h | exact pairAgree h

theorem eraseLet {e : AnfExp} {r : AnfRhs} {x : Nat} {rep : SlotRep}
    (ok : Total r) (safe : Stable e x) : Sim (.letVal x r e rep) e := by
  intro ds ρ js k
  obtain ⟨v,hv⟩ := ok ds ρ
  rw [constantLet hv]
  exact (safe ds _ _ js (fun y ne => by rw [lookup,ite_eq_right ne]) k).left

/-- A proved-total producer can redirect straight to the existing
continuation. No replacement row is allocated. -/
def discardable (a : AnfArena) (n : Row) (mask : UInt64) (cover : Covers (a.view n.l) mask) :
    Option (PLift (Equiv (localTerm a n) (a.view n.l))) := do
  if clear : Clear mask n.x then
    have safe := cover n.x clear
    if h : n.op = .atom ∧ n.args.size = 3 then
      match he : n.arg 0 with
      | .scalar v =>
        return ⟨by
          simp only [localTerm,Row.build,Row.assemble,h.1,Row.mkRhs,atoms1 _ h.2,he,List.headD_cons]
          exact (eqExp (eraseLet (fun _ _ => ⟨.scalar v,fun _ => rfl⟩) safe.2)).trans
            (safe.1 ▸ Equiv.refl _)⟩
      | _ => none
    else if h : n.op = .prim ∧ n.args.size = 6 then
      match h₁ : n.arg 0, h₂ : n.arg 1 with
      | .scalar v,.scalar w =>
        return ⟨by
          simp [localTerm,Row.build,Row.assemble,h.1,Row.mkRhs,atoms2 _ h.2,h₁,h₂]
          refine Equiv.trans (eqExp (eraseLet ?_ safe.2)) ?_
          · exact fun _ _ => ⟨.scalar (evalAnfPrim _ v w),fun _ => rfl⟩
          · exact Eq.mpr (congrArg (fun t => Equiv t _) safe.1.symm) (Equiv.refl _)⟩
      | _,_ => none
    else if h : n.op = .ctor ∧ n.args.size = 3*n.count ∧ constants n.args n.count = true then
      return ⟨by
        simp only [localTerm,Row.build,Row.assemble,h.1,Row.mkRhs]
        refine Equiv.trans (eqExp (eraseLet ?_ safe.2)) ?_
        · intro ds ρ
          obtain ⟨vs,hv⟩ := constants_ok _ _ h.2.1 h.2.2 ρ
          exact ⟨.ctor n.tag vs,fun _ => by simp [evalPureRhs,Row.atoms,hv]⟩
        · exact Eq.mpr (congrArg (fun t => Equiv t _) safe.1.symm) (Equiv.refl _)⟩
    else none
  else none

def rewrite (s : Flow) (a : AnfArena) (n : Row) (mask : UInt64)
    (cover : Covers (a.view n.l) mask) : Option (Result a (localTerm a n)) := do
  let c := s.atVar n.x
  if c.demand == .Dead then
    if ht : n.l.toNat < a.size then
      if let some ok := discardable a n mask cover then
        return ⟨n.l,a,⟨Nat.le_refl _,fun _ _ => rfl⟩,ht,ok.down⟩
  let edit := match n.op,c.fact,c.demand with
    | .jp,_,_ => splitJoin s a n
    | .ctor,some (.KnownCtor _ _),.UsedAsTagOnly => foldCases a n
    | .ctor,some (.KnownCtor _ _),.FieldsDemanded .. => foldProject a n
    | .pap,some (.KnownPap _ ar _),.FieldsDemanded _ k => foldPap ar k a n
    | _,_,_ => none
  match edit with
  | some write => return ← write a
  | none => return ← keep a n

/-- The relocation array only holds 32-bit node IDs. The invariant relates
every source prefix to a single append-only output buffer. -/
structure Image (a : AnfArena) (k : Nat) where
  out : AnfArena
  ids : Array NodeId
  masks : Array UInt64
  width : masks.size = k
  size : ids.size = k
  valid : ∀ i : NodeId, i.toNat < k → (ids[i.toNat]?.getD 0).toNat < out.size ∧
    Equiv (AnfArena.read (a.scan k) i) (out.view (ids[i.toNat]?.getD 0)) ∧
    Covers (AnfArena.read (a.scan k) i) (masks[i.toNat]?.getD 0xffffffffffffffff)

variable {a : AnfArena} {k : Nat}

@[inline] def Image.link (m : Image a k) (i : NodeId) :=
  if i.toNat < k then m.ids[i.toNat]?.getD 0 else m.out.size.toUInt32

theorem Image.link_ok (m : Image a k) (bound : m.out.size < 2^32) (i : NodeId) :
    Equiv (AnfArena.read (a.scan k) i) (m.out.view (m.link i)) := by
  unfold link
  split
  next lt => exact (m.valid i lt).2.1
  next ge =>
    have h : m.out.size.toUInt32.toNat = m.out.size := Nat.mod_eq_of_lt bound
    simp only [view, AnfArena.read,h,
      Array.getElem?_eq_none (by simp; omega : (a.scan k).size ≤ i.toNat),
      Array.getElem?_eq_none (by simp : (m.out.scan m.out.size).size ≤ m.out.size)]
    exact Equiv.refl _

@[inline] def Image.mask (m : Image a k) (i : NodeId) := m.masks[i.toNat]?.getD 0xffffffffffffffff

theorem Image.cover (m : Image a k) (i : NodeId) :
    Covers (AnfArena.read (a.scan k) i) (m.mask i) := by
  by_cases lt : i.toNat < k
  · exact (m.valid i lt).2.2
  · simp only [mask, Array.getElem?_eq_none (by rw [m.width]; omega : m.masks.size ≤ i.toNat)]
    exact fun x h => (blocked x h).elim

def advance (s : Flow) (m : Image a k) : Option (Image a (k+1)) := do
  if bound : m.out.size < 2^32 then
    let n := a.row k
    let bits := summary n (m.mask n.l) (m.mask n.r)
    let r ← rewrite s m.out {n with l := m.link n.l, r := m.link n.r}
      (m.mask n.l) ((m.cover n.l).move (m.link_ok bound n.l))
    return ⟨r.out,m.ids.push r.id,m.masks.push bits,
      by simp [m.width],by simp [m.size],by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
      · rw [prior (show i.toNat < m.ids.size by rw [m.size]; exact lt),
            prior (show i.toNat < m.masks.size by rw [m.width]; exact lt),
            read_prefix a i lt (Nat.le_succ _)]
        obtain ⟨l,h⟩ := m.valid i lt
        rw [r.ext.2 _ l]
        exact ⟨Nat.lt_of_lt_of_le l r.ext.1,h⟩
      · rw [scan]
        simp only [AnfArena.read,Array.getElem?_push,m.size,m.width,size_scan,eq,Nat.lt_irrefl,
          ↓reduceIte,Option.getD_some]
        exact ⟨r.lt,(liftRow n (m.link_ok bound n.l) (m.link_ok bound n.r)).trans r.ok,
          coverRow n (m.cover n.l) (m.cover n.r)⟩⟩
  else none

def sweep (a : AnfArena) (s : Flow) (size : Nat) :
    (fuel i : Nat) → i + fuel = size → Image a i → Option (Image a size)
  | 0, i, h, m => some (show Image a size from (Nat.add_zero i ▸ h : i = size) ▸ m)
  | fuel+1, i, h, m => do
    let next ← advance s m
    sweep a s size fuel (i+1) (by omega) next

def materialize (a : AnfArena) (s : Flow) (i : Nat) : Option (Image a i) :=
  sweep a s i i 0 (Nat.zero_add _) ⟨{},#[],#[],rfl,rfl,by simp⟩

end Bidir
open Bidir

def bidirOptimize (a : AnfArena) (i : NodeId) : Option (NodeId × AnfArena) := do
  let m ← materialize a (analyze a) a.size
  let j ← m.ids[i.toNat]?
  let roots := a.roots.map fun r => m.ids[r.toNat]?.getD 0
  return (j,m.out.withDecls roots a.summaries)

theorem bidirOptimize_sound {a b : AnfArena} {i j : NodeId} {e : AnfExp}
    (input : DenotesExp a i e) (run : bidirOptimize a i = some (j,b)) :
    ∃ f, DenotesExp b j f ∧ ∀ ds ρ js, Same (E ds ρ js e) (E ds ρ js f) := by
  obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  have lt : i.toNat < a.size := by
    apply Nat.lt_of_not_ge
    intro hn
    rw [Array.getElem?_eq_none (by rw [m.size]; omega)] at hv
    contradiction
  have ok := (m.valid i lt).2.1
  unfold DenotesExp AnfArena.view at input
  rw [input,hv] at ok
  unfold DenotesExp
  simp only [AnfArena.view_withDecls]
  exact ⟨_,ok.shape rfl,ok.exp⟩


/-- Each declaration has its own lexical join namespace. The arena is
discarded after decoding the relocated root. A representation overflow
leaves the original declaration intact. -/
def bidirBody? (e : AnfExp) : Option AnfExp := do
  let (i,a) ← (packExp e).run {}
  let (j,b) ← bidirOptimize a i
  unpackExp b j

theorem bidirBody_sound (e : AnfExp) : Sim e ((bidirBody? e).getD e) := by
  cases h : bidirBody? e with
  | none => exact fun _ _ _ => Pass.refl _ _ _ _
  | some f =>
    obtain ⟨⟨i,a⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j,b⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g,hg,ok⟩ := bidirOptimize_sound (pack_denotes ha) hb
    change unpackExp b j = some f at h
    simp only [unpackExp,show b.view j = .exp g from hg,Option.some.injEq] at h
    subst f
    exact ok

/-- The worker and PAP rewrites use the ordinary tagged calling
convention. Keep raw field and result layouts intact. -/
def bidirPass : VerifiedAnfPass where
  edit d :=
    let l := d.layout
    if l.wide.isEmpty && !l.wideResult then (bidirBody? d.body).getD d.body else d.body
  ok := by
    intro d vs _ ds
    dsimp only
    split
    · exact bidirBody_sound _ _ _ _
    · exact Pass.refl _ _ _ _

end Sinter.Core
