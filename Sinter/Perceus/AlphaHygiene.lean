/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf
import Std.Data.HashMap.Lemmas

set_option autoImplicit false
namespace Sinter.Perceus

/-! Hygiene for raw ANF, before Perceus assigns ownership to numeric names.
The checker threads one set across siblings too. A join label is a control
target, distinct from its value parameters. A reset token gets a fresh
number but has its own lookup environment, just as in RcEnv. -/

/-- Sparse 64-bit pages. A large input name does not allocate all lower bits. -/
structure BitSet where
  words : Std.HashMap Nat Nat

namespace BitSet

instance : EmptyCollection BitSet := ⟨⟨{}⟩⟩

def word (b : BitSet) (i : Nat) := b.words[i]?.getD 0

def contains (b : BitSet) (x : Nat) := (b.word (x / 64)).testBit (x % 64)

def insert (b : BitSet) (x : Nat) : BitSet :=
  ⟨b.words.insert (x / 64) (b.word (x / 64) ||| 2 ^ (x % 64))⟩

theorem contains_empty (x : Nat) : ({} : BitSet).contains x = false := by
  change ((({} : Std.HashMap Nat Nat)[x / 64]?).getD 0).testBit (x % 64) = false
  simp

theorem contains_insert (b : BitSet) (x y : Nat) :
    (b.insert x).contains y = (x == y || b.contains y) := by
  simp only [contains, insert, word, Std.HashMap.getElem?_insert, beq_iff_eq]
  split
  · rename_i h
    rw [h]
    simp only [Option.getD_some, Nat.testBit_or, Nat.testBit_two_pow]
    have he : (x % 64 = y % 64) ↔ x = y := by omega
    by_cases hxy : x = y <;> simp [he, hxy]
  · have h : x ≠ y := by omega
    simp [h]

end BitSet

namespace AlphaHygiene

def mark (x : Nat) (b : BitSet) : Option BitSet :=
  if b.contains x then none else some (b.insert x)

def markAll : List Nat → BitSet → Option BitSet
  | [], b => some b
  | x :: xs, b => (mark x b).bind (markAll xs)

mutual
def scan : AnfExp → BitSet → Option BitSet
  | .ret _ | .jmp .. | .tailCall .. => some
  | .dup _ e | .drop _ e | .dropReuse _ e => scan e
  | .letVal x _ e _ => fun b => (mark x b).bind (scan e)
  | .reset t _ _ xs e => fun b => (markAll (t :: xs) b).bind (scan e)
  | .ifScalar _ e f => fun b => (scan e b).bind (scan f)
  | .jp _ xs e f => fun b => ((markAll xs b).bind (scan e)).bind (scan f)
  | .cases _ as d => fun b => (scanArms as b).bind (scanDefault d)

def scanArms : List AnfAlt → BitSet → Option BitSet
  | [] => some
  | .mk _ _ xs e :: as => fun b => ((markAll xs b).bind (scan e)).bind (scanArms as)

def scanDefault : Option AnfExp → BitSet → Option BitSet
  | none => some
  | some e => scan e
end

end AlphaHygiene

open AlphaHygiene in
/-- No binder may reuse a name in `bound` or another binder anywhere in
the expression, including the untaken branch of a conditional. -/
def NoShadowExp (bound : BitSet) (e : AnfExp) : Bool := (scan e bound).isSome

open AlphaHygiene in
/-- Start the same check with the declaration's own parameter binders. -/
def NoShadowDecl (d : AnfFunDecl) : Bool :=
  ((markAll (d.params.map Prod.fst) {}).bind (scan d.body)).isSome

namespace AlphaHygiene

/-- Even numbers are allocated in traversal order. Unbound reads in raw
input stay unbound, including when nextFreshId is stale. -/
def fresh (n : Nat) := 2 * n
def external (x : Nat) := 2 * x + 1

/-- Grow the flat remap by at most a small gap per binder. Outlying
source IDs use a side table until the dense prefix catches up. -/
structure Names where
  dense : Array Nat := #[]
  far : Std.HashMap Nat Nat := {}

namespace Names

@[inline] def read (t : Names) (x : Nat) : Nat :=
  match t.dense[x]? with
  | some y => y
  | none => t.far[x]?.getD (external x)

def grow : Nat → Names → Names
  | 0, t => t
  | k+1, t => grow k { t with dense := t.dense.push (t.read t.dense.size) }

def write (t : Names) (x y : Nat) : Names :=
  if x < t.dense.size + 32 then
    let u := grow (x+1 - t.dense.size) t
    { u with dense := u.dense.setIfInBounds x y }
  else { t with far := t.far.insert x y }

theorem grow_size (k : Nat) (t : Names) : (grow k t).dense.size = t.dense.size + k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [grow, ih, Array.size_push]; omega

theorem grow_read (k : Nat) (t : Names) (x : Nat) : (grow k t).read x = t.read x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [grow, ih]
    simp only [read, Array.getElem?_push]
    by_cases h : x = t.dense.size <;> simp only [h, ↓reduceIte]

theorem read_write (t : Names) (x y z : Nat) :
    (t.write x y).read z = if x = z then y else t.read z := by
  unfold write
  split
  · let u := grow (x+1 - t.dense.size) t
    have h : x < u.dense.size := by unfold u; rw [grow_size]; omega
    change ({ u with dense := u.dense.setIfInBounds x y } : Names).read z = _
    rw [← grow_read (x+1 - t.dense.size) t z]
    simp only [read, Array.getElem?_setIfInBounds, h, ↓reduceIte, u]
    by_cases he : x = z <;> simp only [he, ↓reduceIte]
  · by_cases h : x = z
    · subst z
      simp [read, Array.getElem?_eq_none (by omega : t.dense.size ≤ x)]
    · simp [read, Std.HashMap.getElem?_insert, h]

end Names

abbrev LayoutIndex := Nat → Option (SlotRep × Bool)

/-- Both lookups take the first occurrence. A bounded linear scan also
keeps reduction of small compiler witnesses independent of hashing. -/
private def indexLayout (xs : List (Nat × SlotRep × Bool)) : LayoutIndex :=
  if xs.length ≤ 16 then fun x => (xs.find? (·.1 == x)).map Prod.snd
  else
    let index := xs.foldr (fun p m => m.insert p.1 p.2) ({} : Std.HashMap Nat (SlotRep × Bool))
    fun x => index[x]?

structure State where
  next : Nat := 0
  vars : Names := {}
  tokens : Names := {}
  layout : LayoutIndex := fun _ => none
  slots : List (Nat × SlotRep × Bool) := []

namespace State

def start (d : AnfFunDecl) : State :=
  { layout := indexLayout d.signature.slots }

def bind (s : State) (x : Nat) : State :=
  let y := fresh s.next
  let slots := match s.layout x with
    | none => s.slots
    | some slot => (y,slot) :: s.slots
  {s with next := s.next+1, vars := s.vars.write x y, slots}

def token (s : State) (x : Nat) : State :=
  {s with next := s.next+1, tokens := s.tokens.write x (fresh s.next)}

def restore (s : State) (x old : Nat) : State :=
  {s with vars := s.vars.write x old}

def restoreToken (s : State) (x old : Nat) : State :=
  {s with tokens := s.tokens.write x old}

end State

/-- Save just the overwritten entries. Returning the same arrays up the
tree lets each successive branch reuse their storage. -/
structure Bindings where
  ids : List Nat
  undo : List (Nat × Nat)
  state : State

def enter : List Nat → State → Bindings
  | [], s => ⟨[], [], s⟩
  | x :: xs, s =>
    let old := s.vars.read x
    let y := fresh s.next
    let rest := enter xs (s.bind x)
    ⟨y :: rest.ids, (x,old) :: rest.undo, rest.state⟩

/-- Restore in LIFO order. The accumulator must be consumed on each
step. Recursing first and updating on return lets Lean borrow the
original state throughout the call, copying the array once per arm. -/
def leave (us : List (Nat × Nat)) (s : State) : State :=
  us.reverse.foldl (fun t p => t.restore p.1 p.2) s

theorem leave_cons (x v : Nat) (us : List (Nat × Nat)) (s : State) :
    leave ((x,v) :: us) s = (leave us s).restore x v := by
  simp [leave]

def atom (t : Names) : AnfAtom → AnfAtom
  | .scalar x => .scalar x
  | .var x => .var (t.read x)

def rhs (s : State) : AnfRhs → AnfRhs
  | .atom a => .atom (atom s.vars a)
  | .prim op a b => .prim op (atom s.vars a) (atom s.vars b)
  | .ctorBox t as => .ctorBox t (as.map (atom s.vars))
  | .reuseCtor r t as => .reuseCtor (s.tokens.read r) t (as.map (atom s.vars))
  | .projField x i => .projField (s.vars.read x) i
  | .directCall f as => .directCall f (as.map (atom s.vars))
  | .returnFields t as => .returnFields t (as.map (atom s.vars))
  | .readResult x i r => .readResult (s.vars.read x) i r
  | .papData l ts n as => .papData l ts n (as.map (atom s.vars))
  | .dispatch ts c as => .dispatch ts (atom s.vars c) (as.map (atom s.vars))
  | .mkPap f n as => .mkPap f n (as.map (atom s.vars))
  | .applyN c as => .applyN (atom s.vars c) (as.map (atom s.vars))
  | .mkArray as => .mkArray (as.map (atom s.vars))
  | .arrayReserve a => .arrayReserve (atom s.vars a)
  | .arrayReplicate n v => .arrayReplicate (atom s.vars n) (atom s.vars v)
  | .arraySwapCow x i j => .arraySwapCow (s.vars.read x) (atom s.vars i) (atom s.vars j)
  | .arrayLen x => .arrayLen (s.vars.read x)
  | .arrayGet x i d => .arrayGet (s.vars.read x) (atom s.vars i) d
  | .arraySetCow x i v => .arraySetCow (s.vars.read x) (atom s.vars i) (atom s.vars v)
  | .arrayPushCow x v => .arrayPushCow (s.vars.read x) (atom s.vars v)
  | .runtimeCall op as => .runtimeCall op (as.map (atom s.vars))

/-- Force the condition read before visiting either branch. Otherwise
the compiler can sink it past both recursive calls, retaining the old
array across every write in the children. -/
@[noinline] def readCond (s : State) (c : AnfAtom) : AnfAtom × State :=
  (atom s.vars c,s)

mutual
def visit : AnfExp → State → AnfExp × State
  | .ret a, s => (.ret (atom s.vars a), s)
  | .jmp j as, s => (.jmp j (as.map (atom s.vars)), s)
  | .tailCall f as, s => (.tailCall f (as.map (atom s.vars)), s)
  | .letVal x r e rep, s =>
    let r' := rhs s r
    let old := s.vars.read x
    let y := fresh s.next
    let out := visit e (s.bind x)
    (.letVal y r' out.1 rep, out.2.restore x old)
  | .dup x e, s =>
    let y := s.vars.read x
    let out := visit e s
    (.dup y out.1, out.2)
  | .drop x e, s =>
    let y := s.vars.read x
    let out := visit e s
    (.drop y out.1, out.2)
  | .dropReuse x e, s =>
    let y := s.tokens.read x
    let out := visit e s
    (.dropReuse y out.1, out.2)
  | .reset t x n xs e, s =>
    let y := s.vars.read x
    let old := s.tokens.read t
    let u := fresh s.next
    let bs := enter xs (s.token t)
    let out := visit e bs.state
    (.reset u y n bs.ids out.1, (leave bs.undo out.2).restoreToken t old)
  | .ifScalar c e f, s =>
    let cond := readCond s c
    let a := visit e cond.2
    let b := visit f a.2
    (.ifScalar cond.1 a.1 b.1, b.2)
  | .jp j xs e f, s =>
    let bs := enter xs s
    let a := visit e bs.state
    let b := visit f (leave bs.undo a.2)
    (.jp j bs.ids a.1 b.1, b.2)
  | .cases x as d, s =>
    let y := s.vars.read x
    let a := visitArms as s
    let b := visitDefault d a.2
    (.cases y a.1 b.1, b.2)

def visitArms : List AnfAlt → State → List AnfAlt × State
  | [], s => ([],s)
  | .mk tag sc xs e :: as, s =>
    let bs := enter xs s
    let a := visit e bs.state
    let b := visitArms as (leave bs.undo a.2)
    (.mk tag sc bs.ids a.1 :: b.1, b.2)

def visitDefault : Option AnfExp → State → Option AnfExp × State
  | none, s => (none,s)
  | some e, s =>
    let a := visit e s
    (some a.1, a.2)
end

def formals (d : AnfFunDecl) := enter (d.params.map Prod.fst) (State.start d)

end AlphaHygiene

open AlphaHygiene in
/-- Preserve declaration order, calling convention, slot flags and the
result ABI. Input slot annotations follow each occurrence of their binder. -/
def freshenDecl (d : AnfFunDecl) : AnfFunDecl :=
  let bs := formals d
  let ps := bs.ids.zip (d.params.map Prod.snd)
  let out := visit d.body bs.state
  { d with params := ps, body := out.1, nextFreshId := max d.nextFreshId (fresh out.2.next),
           signature := {d.signature with slots := out.2.slots.reverse} }

/-- Run on raw ANF immediately before `perceusCompileModule`. The
elaborator itself may intentionally repeat field names in a reset. -/
def freshenModule (m : AnfModule) : AnfModule :=
  { m with funcs := m.funcs.map freshenDecl }

namespace AlphaHygiene

/-! The scan consumes fresh numbers monotonically. At a branch boundary
we also recover the original lookup functions, including on sparse keys. -/

def Clear (n : Nat) (b : BitSet) := ∀ k, n ≤ k → b.contains (fresh k) = false

structure Trace (n m : Nat) (run : BitSet → Option BitSet) : Prop where
  le : n ≤ m
  ok : ∀ b, Clear n b → ∃ c, run b = some c ∧ Clear m c

variable {n m k : Nat} {a b : BitSet → Option BitSet} {s t u : State}

theorem Trace.empty (n : Nat) : Trace n n some :=
  ⟨Nat.le_refl _, fun b hb => ⟨b,rfl,hb⟩⟩

theorem Trace.one (n : Nat) : Trace n (n+1) (mark (fresh n)) := by
  refine ⟨by omega, fun b h => ⟨b.insert (fresh n), by simp [mark,h n (by omega)], ?_⟩⟩
  intro k hk
  have ne : fresh n ≠ fresh k := by unfold fresh; omega
  simp [BitSet.contains_insert, ne, h k (by omega)]

theorem Trace.thenDo (ha : Trace n m a) (hb : Trace m k b) :
    Trace n k (fun q => (a q).bind b) := by
  refine ⟨Nat.le_trans ha.le hb.le, ?_⟩
  intro q hq
  obtain ⟨r,hr,h⟩ := ha.ok q hq
  obtain ⟨w,hw,hw'⟩ := hb.ok r h
  exact ⟨w,by simp [hr,hw],hw'⟩

theorem enter_trace (xs : List Nat) (s : State) :
    Trace s.next (enter xs s).state.next (markAll (enter xs s).ids) := by
  induction xs generalizing s with
  | nil => exact Trace.empty _
  | cons x xs ih => exact (Trace.one s.next).thenDo (ih (s.bind x))

theorem enter_length (xs : List Nat) (s : State) : (enter xs s).ids.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [enter,ih]

structure Done (s t : State) (run : BitSet → Option BitSet) : Prop where
  trace : Trace s.next t.next run
  vars : ∀ x, t.vars.read x = s.vars.read x
  tokens : ∀ x, t.tokens.read x = s.tokens.read x

theorem Done.empty (s : State) : Done s s some :=
  ⟨Trace.empty _, fun _ => rfl, fun _ => rfl⟩

theorem Done.thenDo (ha : Done s t a) (hb : Done t u b) :
    Done s u (fun q => (a q).bind b) :=
  ⟨ha.trace.thenDo hb.trace, fun x => (hb.vars x).trans (ha.vars x),
    fun x => (hb.tokens x).trans (ha.tokens x)⟩

theorem Done.unbind (x : Nat) (ha : Done (s.bind x) t a) :
    Done s (t.restore x (s.vars.read x)) (fun q => (mark (fresh s.next) q).bind a) := by
  refine ⟨(Trace.one s.next).thenDo ha.trace, ?_, ha.tokens⟩
  intro z
  simp only [State.restore, Names.read_write, ha.vars, State.bind]
  split <;> simp_all

theorem Done.scope (xs : List Nat) (ha : Done (enter xs s).state t a) :
    Done s (leave (enter xs s).undo t) (fun q => (markAll (enter xs s).ids q).bind a) := by
  induction xs generalizing s with
  | nil => exact ha
  | cons x xs ih =>
    have h := Done.unbind (s := s) x (ih (s := s.bind x) ha)
    simpa only [enter, leave_cons, markAll, Option.bind_assoc] using h

theorem Done.untoken (x : Nat) (ha : Done (s.token x) t a) :
    Done s (t.restoreToken x (s.tokens.read x)) (fun q => (mark (fresh s.next) q).bind a) := by
  refine ⟨(Trace.one s.next).thenDo ha.trace, ha.vars, ?_⟩
  intro z
  simp only [State.restoreToken, Names.read_write, ha.tokens, State.token]
  split <;> simp_all

mutual
theorem visit_done (e : AnfExp) (s : State) :
    Done s (visit e s).2 (scan (visit e s).1) := by
  cases e with
  | ret | jmp | tailCall => exact Done.empty _
  | letVal x r e rep => exact Done.unbind x (visit_done e _)
  | dup _ e | drop _ e | dropReuse _ e => exact visit_done e s
  | reset t x n xs e =>
    have h := Done.untoken (s := s) t (Done.scope xs (visit_done e _))
    simpa only [visit, scan, markAll, Option.bind_assoc] using h
  | ifScalar c e f => exact (visit_done e s).thenDo (visit_done f _)
  | jp j xs e f => exact (Done.scope xs (visit_done e _)).thenDo (visit_done f _)
  | cases x as d => exact (arms_done as s).thenDo (default_done d _)

theorem arms_done (as : List AnfAlt) (s : State) :
    Done s (visitArms as s).2 (scanArms (visitArms as s).1) := by
  match as with
  | [] => exact Done.empty _
  | .mk t sc xs e :: as =>
    simp only [visitArms,scanArms]
    exact (Done.scope xs (visit_done e _)).thenDo (arms_done as _)

theorem default_done (d : Option AnfExp) (s : State) :
    Done s (visitDefault d s).2 (scanDefault (visitDefault d s).1) := by
  cases d with
  | none => exact Done.empty _
  | some e => exact visit_done e s
end

theorem formal_names (d : AnfFunDecl) : (freshenDecl d).params.map Prod.fst = (formals d).ids := by
  apply List.map_fst_zip
  simp [formals,enter_length]

end AlphaHygiene
open AlphaHygiene

theorem freshenDecl_modes (d : AnfFunDecl) :
    (freshenDecl d).params.map Prod.snd = d.params.map Prod.snd := by
  apply List.map_snd_zip
  simp [formals,enter_length]

theorem freshenDecl_arity (d : AnfFunDecl) : (freshenDecl d).params.length = d.params.length := by
  simpa using congrArg List.length (freshenDecl_modes d)

theorem freshenDecl_noShadow (d : AnfFunDecl) : NoShadowDecl (freshenDecl d) = true := by
  rw [NoShadowDecl,formal_names]
  have h := (enter_trace (d.params.map Prod.fst) (State.start d)).thenDo
    (visit_done d.body (formals d).state).trace
  obtain ⟨b,hb,_⟩ := h.ok {} (fun k _ => BitSet.contains_empty (fresh k))
  exact Option.isSome_iff_exists.mpr ⟨b,hb⟩

namespace AlphaHygiene

/-! Pointwise agreement includes failed lookups. No closedness or uniqueness
hypothesis is used for the source. Binding a list follows bindMany's left
fold, so the *last* duplicate wins. -/

structure Agree (s : State) (ρ σ : PureEnv) : Prop where
  lookup : ∀ x, σ.lookup? (s.vars.read x) = ρ.lookup? x
  unused : ∀ x i, s.next ≤ i → s.vars.read x ≠ fresh i

variable {s t : State} {a : BitSet → Option BitSet}
variable {ρ σ : PureEnv} {xs : List Nat} {vs : List PureVal}

theorem Agree.start (d : AnfFunDecl) : Agree (State.start d) [] [] := by
  refine ⟨fun _ => rfl, ?_⟩
  intro x i _
  simp [State.start, Names.read, external, fresh]
  omega

theorem Agree.after (h : Agree s ρ σ) (ha : Done s t a) : Agree t ρ σ := by
  constructor
  · intro x; rw [ha.vars, h.lookup]
  · intro x i hi; rw [ha.vars]; exact h.unused x i (Nat.le_trans ha.trace.le hi)

theorem Agree.token (h : Agree s ρ σ) (x : Nat) : Agree (s.token x) ρ σ :=
  ⟨h.lookup,fun y i hi => h.unused y i (Nat.le_of_succ_le hi)⟩

theorem lookup_bind (ρ : PureEnv) (x : Nat) (v : PureVal) (y : Nat) :
    (ρ.bind x v).lookup? y = if x = y then some v else ρ.lookup? y := by
  by_cases e : x = y <;> simp [PureEnv.lookup?, PureEnv.bind, List.find?, e]

theorem Agree.bind (h : Agree s ρ σ) (x : Nat) (v : PureVal) :
    Agree (s.bind x) (ρ.bind x v) (σ.bind (fresh s.next) v) := by
  constructor
  · intro y
    by_cases e : x = y
    · simp [State.bind,Names.read_write,lookup_bind,e]
    · simp [State.bind,Names.read_write,lookup_bind,e,h.lookup,
        Ne.symm (h.unused y s.next (Nat.le_refl _))]
  · intro y i hi
    change s.next + 1 ≤ i at hi
    simp only [State.bind,Names.read_write]
    split
    · unfold fresh; omega
    · exact h.unused y i (by omega)

theorem Agree.enter (h : Agree s ρ σ) (len : xs.length = vs.length) :
    Agree (AlphaHygiene.enter xs s).state (ρ.bindMany xs vs)
      (σ.bindMany (AlphaHygiene.enter xs s).ids vs) := by
  induction xs generalizing s ρ σ vs with
  | nil => exact h
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact ih (h.bind x v) (Nat.succ.inj len)

theorem Agree.atom_eq (h : Agree s ρ σ) (a : AnfAtom) :
    evalPureAtom σ (atom s.vars a) = evalPureAtom ρ a := by
  cases a <;> simp [atom,evalPureAtom,h.lookup]

theorem Agree.atoms_eq (h : Agree s ρ σ) (as : List AnfAtom) :
    evalPureAtoms σ (as.map (atom s.vars)) = evalPureAtoms ρ as := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.map_cons,evalPureAtoms,evalPureAtoms,h.atom_eq,ih]

theorem Agree.rhs_eq (h : Agree s ρ σ) (ds : List AnfFunDecl) (i : Nat) (r : AnfRhs) :
    evalPureRhs i ds σ (rhs s r) = evalPureRhs i ds ρ r := by
  cases i with
  | zero => rfl
  | succ i =>
    cases r <;> simp only [rhs,evalPureRhs,h.lookup,h.atom_eq,h.atoms_eq,List.length_map]

/-- The search on each side finds closures whose captured environments
agree at the point of declaration. A jump uses the current stack, so this
relation also handles recursion, nested joins and repeated labels. -/
inductive Target : Option PureJp → Option PureJp → Prop where
  | missing : Target none none
  | found {s : State} {ρ σ : PureEnv} (j : Nat) (xs : List Nat) (e : AnfExp) (h : Agree s ρ σ) :
      Target (some ⟨j,xs,ρ,e⟩)
        (some ⟨j,(enter xs s).ids,σ,(visit e (enter xs s).state).1⟩)

def Linked (js ks : List PureJp) :=
  ∀ j, Target (js.find? (fun p => p.jpId == j)) (ks.find? (fun p => p.jpId == j))

variable {js ks : List PureJp}

theorem Linked.push (link : Linked js ks) (h : Agree s ρ σ) (j : Nat)
    (xs : List Nat) (e : AnfExp) :
    Linked (⟨j,xs,ρ,e⟩ :: js)
      (⟨j,(enter xs s).ids,σ,(visit e (enter xs s).state).1⟩ :: ks) := by
  intro i
  simp only [List.find?_cons]
  split
  · exact Target.found j xs e h
  · exact link i

abbrev Match := List Nat × List PureVal × AnfExp

inductive Selected (ρ σ : PureEnv) : Option Match → Option Match → Prop where
  | missing : Selected ρ σ none none
  | found {s : State} (xs : List Nat) (vs : List PureVal) (e : AnfExp) (h : Agree s ρ σ)
      (len : xs.length = vs.length) :
      Selected ρ σ (some (xs,vs,e)) (some ((enter xs s).ids,vs,(visit e (enter xs s).state).1))

theorem select (v : PureVal) (as : List AnfAlt) (h : Agree s ρ σ) :
    Selected ρ σ (findMatchingPureAlt v as) (findMatchingPureAlt v (visitArms as s).1) := by
  induction as generalizing s with
  | nil => exact .missing
  | cons a as ih =>
    obtain ⟨t,sc,xs,e⟩ := a
    have tail := ih (h.after (Done.scope xs (visit_done e _)))
    have empEq : (enter xs s).ids.isEmpty = xs.isEmpty := by cases xs <;> rfl
    cases sc <;> cases v <;>
      simp only [visitArms,findMatchingPureAlt,enter_length,empEq]
      <;> try exact tail
    · split
      · next ht => exact .found _ _ _ h (eq_of_beq (Bool.and_eq_true_iff.mp ht).2)
      · exact tail
    · split
      · next ht =>
        have emp : xs = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ht).2
        subst xs
        exact .found [] [] _ h rfl
      · exact tail

/-- Fuel induction follows actual jumps, including backward edges. Calls
into the common declaration table need no induction on the call graph. -/
theorem eval_visit (ds : List AnfFunDecl) (fuel : Nat) (e : AnfExp)
    (h : Agree s ρ σ) (link : Linked js ks) :
    evalPureExp fuel ds σ ks (visit e s).1 = evalPureExp fuel ds ρ js e := by
  induction fuel generalizing e s ρ σ js ks with
  | zero => rfl
  | succ i ih =>
    cases e with
    | ret a => exact h.atom_eq a
    | tailCall f as =>
      simp only [visit,evalPureExp.eq_def (i+1),h.atoms_eq]
    | dup _ e | drop _ e | dropReuse _ e => exact ih e h link
    | letVal x r e rep =>
      simp only [visit,evalPureExp.eq_def (i+1),h.rhs_eq]
      cases evalPureRhs i ds ρ r with
      | none => rfl
      | some v => exact ih e (h.bind x v) link
    | reset t x n xs e =>
      simp only [visit,evalPureExp.eq_def (i+1),h.lookup,enter_length]
      cases ρ.lookup? x with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i tag fs
        simp only
        split
        · next ok =>
          obtain ⟨hf,hx⟩ := Bool.and_eq_true_iff.mp ok
          exact ih e ((h.token t).enter ((eq_of_beq hx).trans (eq_of_beq hf).symm)) link
        · rfl
    | ifScalar c e f =>
      simp only [visit,readCond,evalPureExp.eq_def (i+1),h.atom_eq]
      cases evalPureAtom ρ c with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        simp only
        split
        · exact ih e h link
        · exact ih f (h.after (visit_done e s)) link
    | jp j xs e f =>
      exact ih f (h.after (Done.scope xs (visit_done e _))) (link.push h j xs e)
    | jmp j as =>
      simp only [visit,evalPureExp.eq_def (i+1),h.atoms_eq]
      have ht := link j
      generalize js.find? (fun p => p.jpId == j) = p at ht ⊢
      generalize ks.find? (fun p => p.jpId == j) = q at ht ⊢
      cases ht with
      | missing => rfl
      | found j xs e h' =>
        cases evalPureAtoms ρ as with
        | none => rfl
        | some vs =>
          simp only [enter_length]
          split
          · next len => exact ih e (h'.enter (eq_of_beq len)) link
          · rfl
    | cases x as d =>
      simp only [visit,evalPureExp.eq_def (i+1),h.lookup]
      cases ρ.lookup? x with
      | none => rfl
      | some v =>
        simp only
        have hit := select v as h
        generalize findMatchingPureAlt v as = p at hit ⊢
        generalize findMatchingPureAlt v (visitArms as s).1 = q at hit ⊢
        cases hit with
        | found xs vs e h' len => exact ih e (h'.enter len) link
        | missing =>
          cases d with
          | none => rfl
          | some e => exact ih e (h.after (arms_done as s)) link

/-- The current names of distinct source variables stay distinct, even
if several entries in one parameter list bind the same source variable. -/
def Distinct (s : State) : Prop :=
  ∀ x y, s.vars.read x = s.vars.read y ↔ x = y

theorem enter_distinct (xs : List Nat) (h : Agree s [] []) (inj : Distinct s) :
    Agree (enter xs s).state [] [] ∧ Distinct (enter xs s).state := by
  induction xs generalizing s with
  | nil => exact ⟨h,inj⟩
  | cons x xs ih =>
    apply ih (s := s.bind x) ⟨fun _ => rfl, (h.bind x (.scalar 0)).unused⟩
    intro y z
    simp only [State.bind, Names.read_write]
    have hy := h.unused y s.next (Nat.le_refl _)
    have hz := h.unused z s.next (Nat.le_refl _)
    have he := inj y z
    split <;> split <;> grind

theorem agree_map (h : Agree s [] []) (inj : Distinct s) (ρ : PureEnv) :
    Agree s ρ (ρ.map (fun p => (s.vars.read p.1,p.2))) := by
  refine ⟨?_, h.unused⟩
  intro x
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    change (PureEnv.bind _ (s.vars.read p.1) p.2).lookup? _ =
      (PureEnv.bind ρ p.1 p.2).lookup? _
    rw [lookup_bind, lookup_bind, ih]
    simp only [inj p.1 x]

end AlphaHygiene

/-- Transport an arbitrary starting environment to the renamed body.
Normal calls use the positional parameter binding theorem below. -/
def freshenEnv (d : AnfFunDecl) (ρ : PureEnv) : PureEnv :=
  let t := (formals d).state.vars
  ρ.map fun p => (t.read p.1,p.2)

/-- All environments and fuels, including open terms, repeated names,
unbound variables and exhaustion. -/
theorem freshenDecl_evalPure_eq (d : AnfFunDecl) (ds : List AnfFunDecl)
    (fuel : Nat) (ρ : PureEnv) :
    evalPureExp fuel ds (freshenEnv d ρ) [] (freshenDecl d).body =
      evalPureExp fuel ds ρ [] d.body := by
  have init : Distinct (State.start d) := by
    intro x y
    simp [State.start, Names.read, external]
    omega
  obtain ⟨h,inj⟩ := enter_distinct (d.params.map Prod.fst) (Agree.start d) init
  exact eval_visit ds fuel d.body (agree_map h inj ρ) (fun _ => .missing)

/-- The declaration-level equation for every call environment. The
arity equality is exactly the guard on entry to evalPureExp. -/
theorem freshenDecl_evalPure_eq_of_arity (d : AnfFunDecl) (ds : List AnfFunDecl)
    (fuel : Nat) (args : List PureVal) (arity : d.params.length = args.length) :
    evalPureExp fuel ds (PureEnv.bindMany [] ((freshenDecl d).params.map Prod.fst) args)
        [] (freshenDecl d).body =
    evalPureExp fuel ds (PureEnv.bindMany [] (d.params.map Prod.fst) args) [] d.body := by
  rw [formal_names]
  have len : (d.params.map Prod.fst).length = args.length := by simpa using arity
  exact eval_visit ds fuel d.body ((Agree.start d).enter len) (fun _ => .missing)

/-- Guarded declaration entry also agrees on too many or too few arguments. -/
theorem freshenDecl_call_eq (d : AnfFunDecl) (ds : List AnfFunDecl)
    (fuel : Nat) (args : List PureVal) :
    (if (freshenDecl d).params.length == args.length then
      evalPureExp fuel ds (PureEnv.bindMany [] ((freshenDecl d).params.map Prod.fst) args)
        [] (freshenDecl d).body else none) =
    (if d.params.length == args.length then
      evalPureExp fuel ds (PureEnv.bindMany [] (d.params.map Prod.fst) args) [] d.body
      else none) := by
  rw [freshenDecl_arity]
  split
  · next h => exact freshenDecl_evalPure_eq_of_arity d ds fuel args (eq_of_beq h)
  · rfl

/-- Changing every callee simultaneously is transparent to *any* expression,
including its current locals, join stack and partially applied functions. -/
theorem freshenDecl_table_eq (ds : List AnfFunDecl) (fuel : Nat) :
    evalPureExp fuel (ds.map freshenDecl) = evalPureExp fuel ds ∧
    evalPureRhs fuel (ds.map freshenDecl) = evalPureRhs fuel ds ∧
    evalPureApply fuel (ds.map freshenDecl) = evalPureApply fuel ds := by
  induction fuel with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨exp,rhs,app⟩ := ih
    refine ⟨?_,?_,?_⟩
    · funext ρ js e
      cases e <;> simp only [evalPureExp.eq_def (i+1), exp, rhs, List.getElem?_map] <;> try rfl
      rename_i f as
      cases ds[f]? <;> cases evalPureAtoms ρ as <;> first | rfl | exact freshenDecl_call_eq _ _ _ _
    · funext ρ r
      cases r <;> simp only [evalPureRhs.eq_def (i+1), exp, app, List.getElem?_map] <;> try rfl
      rename_i f as
      cases ds[f]? <;> cases evalPureAtoms ρ as <;> first | rfl | exact freshenDecl_call_eq _ _ _ _
    · funext fn vs
      cases fn <;> simp only [evalPureApply.eq_def (i+1), exp, app, List.getElem?_map] <;> try rfl
      rename_i f ar xs
      cases hd : ds[f]? with
      | none => rfl
      | some d =>
        simp only [Option.map_some,freshenDecl_arity]
        split
        · rfl
        · next enough =>
          split
          · rfl
          · next len =>
            have sat : d.params.length = ((xs ++ vs).take ar).length := by
              simp at len
              rw [List.length_take, Nat.min_eq_left (by omega)]
              exact len
            rw [freshenDecl_evalPure_eq_of_arity _ _ _ _ sat]

/-- All inputs and fuels, including arity errors, invalid entry indices,
unbound reads and fuel exhaustion. -/
theorem freshenModule_evalPure_eq (m : AnfModule) (fuel : Nat) (args : List PureVal) :
    evalPureModule fuel (freshenModule m) args = evalPureModule fuel m args := by
  simp only [freshenModule,evalPureModule,List.getElem?_map,(freshenDecl_table_eq m.funcs fuel).1]
  cases m.funcs[m.entryFunc]? with
  | none => rfl
  | some d => exact freshenDecl_call_eq d m.funcs fuel args

theorem freshenModule_noShadow (m : AnfModule) :
    ∀ d ∈ (freshenModule m).funcs, NoShadowDecl d = true := by
  intro d hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
  exact freshenDecl_noShadow a

end Sinter.Perceus
