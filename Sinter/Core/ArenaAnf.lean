-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Supercompile
import Sinter.Refine.Relators
import Sinter.Perceus.AnfRegion

/-! Postorder Join-ANF. Edges are indices. An alternatives spine is made
of ordinary arena rows too, including its optional default. The only
recursive values constructed by the reader are in the reference decoder. -/
set_option autoImplicit false
namespace Sinter.Core

open Perceus
abbrev NodeId := UInt32
abbrev VarId := UInt32
abbrev SliceId := UInt32

namespace Arena

inductive Op where
  | ret | atom | prim | ctor | reuse | proj | direct | fields | result
  | papData | dispatch | pap | apply | array | reserve | replicate | swap
  | len | get | set | push | runtime
  | dup | drop | reset | dropReuse | cases | cond | jp | jmp | tail
  | arm | otherwise | nil
  deriving DecidableEq, Repr, Inhabited

/-- Cold instruction metadata. No expressions, continuations or operands. -/
inductive Detail where
  | empty
  | prim (op : AnfPrimOp)
  | result (field : Option Nat) (raw : Bool)
  | table (targets : Array (Nat × Nat))
  | fallback (word : Option UInt64)
  | runtime (op : RuntimeOp)
  | bytes (data : Array UInt8)
  deriving Inhabited, Repr

def detail : RuntimeOp → Detail
  | .literal bs => .bytes bs.toArray
  | op => .runtime op

def runtime : Detail → RuntimeOp
  | .runtime op => op
  | .bytes bs => .literal bs.toList
  | _ => .objectTag

@[simp] theorem runtime_detail (op : RuntimeOp) : runtime (detail op) = op := by
  cases op <;> simp [detail,runtime]

/-- The first lane is a discriminator. No bit is stolen from an operand
or from a scalar. The fixed stride permits direct projection. -/
@[inline] def join32 (l h : UInt32) := l.toUInt64 ||| (h.toUInt64 <<< 32)

@[simp] theorem split64 (x : UInt64) :
    join32 x.toUInt32 (x >>> 32).toUInt32 = x := by
  apply UInt64.toNat_inj.mp
  simp only [join32, UInt64.toNat_or, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
    UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by rfl,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h := x.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat / 2^32 < 2^32),
      Nat.mod_eq_of_lt (by omega : x.toNat / 2^32 * 2^32 < 2^64), Nat.or_comm,
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  rw [Nat.shiftLeft_eq]
  omega

abbrev Pool := Array UInt32
def operand (a : Pool) (i : Nat) : AnfAtom :=
  if a[3*i]?.getD 0 = 0 then .var (a[3*i+1]?.getD 0).toNat
  else .scalar (join32 (a[3*i+1]?.getD 0) (a[3*i+2]?.getD 0))

def decode : List UInt32 → List AnfAtom
  | 0 :: x :: _ :: rest => .var x.toNat :: decode rest
  | _ :: l :: h :: rest => .scalar (join32 l h) :: decode rest
  | _ => []

def encode : List AnfAtom → Option (List UInt32)
  | [] => some []
  | .var x :: xs => if hx : x < 2^32 then
      (encode xs).map fun ys => 0 :: UInt32.ofNatLT x hx :: 0 :: ys else none
  | .scalar w :: xs => (encode xs).map fun ys => 1 :: w.toUInt32 :: (w >>> 32).toUInt32 :: ys

theorem decode_encode {xs : List AnfAtom} {ys} (h : encode xs = some ys) :
    decode ys = xs := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    cases a <;> simp only [encode] at h
    · split at h <;> try contradiction
      obtain ⟨zs,hz,rfl⟩ := Option.map_eq_some_iff.mp h
      simp [decode,ih hz]
    · obtain ⟨zs,hz,rfl⟩ := Option.map_eq_some_iff.mp h
      simp [decode,ih hz]

/-- A transient row view. Two numeric fields share one word. The second
word contains the two child indices. Operand offsets are machine Nats
because there can be more pool lanes than nodes. -/
structure Row where
  op : Op
  x : Nat := 0
  y : Nat := 0
  tag : UInt16 := 0
  aux : Detail := .empty
  rep : SlotRep := .scannedPtr 0
  args : Pool := #[]
  l : NodeId := 0
  r : NodeId := 0
  deriving Inhabited, Repr

@[inline] def Row.arg (n : Row) (i : Nat) := operand n.args i
@[inline] def Row.count (n : Row) := n.args.size / 3

def Row.atoms (n : Row) := decode n.args.toList
def names (xs : List AnfAtom) : List Nat := xs.map fun | .var x => x | _ => 0
@[simp] theorem names_vars (xs : List Nat) : names (xs.map .var) = xs := by
  simp [names,Function.comp_def]

def Row.mkRhs (n : Row) (a : List AnfAtom) : AnfRhs :=
  let u := a.headD (.scalar 0)
  let v := a[1]?.getD (.scalar 0)
  let targets := match n.aux with | .table ts => ts.toList | _ => []
  match n.op with
  | .atom => .atom u
  | .prim => .prim (match n.aux with | .prim p => p | _ => .add) u v
  | .ctor => .ctorBox n.tag a
  | .reuse => .reuseCtor n.y n.tag a
  | .proj => .projField ((names a).headD 0) n.y
  | .direct => .directCall n.y a
  | .fields => .returnFields n.tag a
  | .result => match n.aux with
    | .result f b => .readResult n.y f b
    | _ => .readResult n.y none false
  | .papData => .papData n.tag targets n.y a
  | .dispatch => .dispatch targets u a.tail
  | .pap => .mkPap n.y ((names a).headD 0) a.tail
  | .apply => .applyN u a.tail
  | .array => .mkArray a
  | .reserve => .arrayReserve u
  | .replicate => .arrayReplicate u v
  | .swap => .arraySwapCow n.y u v
  | .len => .arrayLen n.y
  | .get => .arrayGet n.y u (match n.aux with | .fallback w => w | _ => none)
  | .set => .arraySetCow n.y u v
  | .push => .arrayPushCow n.y u
  | .runtime => .runtimeCall (runtime n.aux) a
  | _ => .atom u

inductive Term where
  | exp (e : AnfExp)
  | arms (alts : List AnfAlt) (other : Option AnfExp)
  | bad
  deriving Inhabited

def Term.expr : Term → AnfExp
  | .exp e => e
  | _ => .ret (.scalar 0)

def Term.alts : Term → List AnfAlt
  | .arms as _ => as
  | _ => []

def Term.other : Term → Option AnfExp
  | .arms _ d => d
  | _ => none

def Row.assemble (n : Row) (a : List AnfAtom) (l r : Term) : Term :=
  match n.op with
  | .ret => .exp (.ret (a.headD (.scalar 0)))
  | .tail => .exp (.tailCall n.x a)
  | .jmp => .exp (.jmp n.x a)
  | .dup => .exp (.dup n.x l.expr)
  | .drop => .exp (.drop n.x l.expr)
  | .reset => .exp (.reset n.x n.y ((names a).headD 0) (names a.tail) l.expr)
  | .dropReuse => .exp (.dropReuse n.x l.expr)
  | .cases => .exp (.cases n.x l.alts l.other)
  | .cond => .exp (.ifScalar (a.headD (.scalar 0)) l.expr r.expr)
  | .jp => .exp (.jp n.x (names a) l.expr r.expr)
  | .nil => .arms [] none
  | .otherwise => .arms [] (some l.expr)
  | .arm => .arms (.mk n.tag (n.x != 0) (names a) l.expr :: r.alts) r.other
  | _ => .exp (.letVal n.x (n.mkRhs a) l.expr n.rep)

def Row.build (n : Row) := n.assemble n.atoms

end Arena
open Arena

structure AnfArena where
  ops : Array Op := #[]
  data : Array UInt64 := #[]
  edges : Array UInt64 := #[]
  tags : Array UInt16 := #[]
  extra : Array Detail := #[]
  slots : Array SlotRep := #[]
  ends : Array Nat := #[]
  pool : Pool := #[]
  summaries : Array UInt64 := #[]
  roots : Array NodeId := #[]
  aligned : data.size = ops.size ∧ edges.size = ops.size ∧ tags.size = ops.size ∧
    extra.size = ops.size ∧ slots.size = ops.size ∧ ends.size = ops.size := by decide
  lastEnd : (if ops.size = 0 then 0 else ends[ops.size-1]?.getD 0) = pool.size := by decide
  bounded : ∀ i, i < ops.size → (ends[i]?.getD 0) ≤ pool.size := by simp
  deriving Inhabited

namespace AnfArena

@[inline] def size (a : AnfArena) := a.ops.size
@[inline] def start (a : AnfArena) (i : Nat) := if i = 0 then 0 else a.ends[i-1]?.getD 0

@[inline] def low (v : UInt64) := v.toUInt32
@[inline] def high (v : UInt64) := (v >>> 32).toUInt32

@[simp] theorem halves (x y : UInt32) :
    low (join32 x y) = x ∧ high (join32 x y) = y := by
  have h : (join32 x y).toNat = y.toNat * 2^32 + x.toNat := by
    have h := y.toNat_lt
    rw [join32,UInt64.or_comm,UInt64.toNat_or,UInt64.toNat_shiftLeft,
        UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 by rfl,
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : y.toNat <<< 32 < 2^64),
        ← Nat.shiftLeft_add_eq_or_of_lt x.toNat_lt, Nat.shiftLeft_eq]
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  constructor <;> apply UInt32.toNat_inj.mp <;>
    simp only [low,high, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h,
      show (32 : UInt64).toNat % 64 = 32 by rfl, Nat.shiftRight_eq_div_pow] <;> omega

/-- A borrowed, constant-time view into a variable-width record. Row
materialization below is reserved for copying or full operand sweeps. -/
@[inline] def countAt (a : AnfArena) (i : NodeId) : Nat :=
  ((a.ends[i.toNat]?.getD 0) - a.start i.toNat) / 3

@[inline] def argAt (a : AnfArena) (i : NodeId) (k : Nat) : Option AnfAtom :=
  if k < a.countAt i then
    let j := a.start i.toNat + 3*k
    let lo := a.pool[j+1]?.getD 0
    if a.pool[j]?.getD 0 = 0 then some (.var lo.toNat)
    else some (.scalar (join32 lo (a.pool[j+2]?.getD 0)))
  else none

@[inline] def children (a : AnfArena) (i : NodeId) :=
  let e := a.edges[i.toNat]?.getD 0
  (low e,high e)

@[inline] def row (a : AnfArena) (i : Nat) : Row :=
  let d := a.data[i]?.getD 0
  let e := a.edges[i]?.getD 0
  ⟨a.ops[i]?.getD .nil, (low d).toNat, (high d).toNat, a.tags[i]?.getD 0,
    a.extra[i]?.getD .empty, a.slots[i]?.getD .tagged63,
    a.pool.extract (a.start i) (a.ends[i]?.getD 0), low e, high e⟩

def fits (n : Row) := n.x < 2^32 ∧ n.y < 2^32
instance (n : Row) : Decidable (fits n) := inferInstanceAs (Decidable (_ ∧ _))

theorem prior {α : Type} {xs : Array α} {i : Nat} (hi : i < xs.size) (x : α) :
    (xs.push x)[i]? = xs[i]? := by rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

def push (a : AnfArena) (n : Row) : AnfArena :=
  { a with
    ops := a.ops.push n.op
    data := a.data.push (join32 n.x.toUInt32 n.y.toUInt32)
    edges := a.edges.push (join32 n.l n.r)
    tags := a.tags.push n.tag
    extra := a.extra.push n.aux
    slots := a.slots.push n.rep
    ends := a.ends.push (a.pool.size + n.args.size)
    pool := a.pool ++ n.args
    aligned := by obtain ⟨h,i,j,k,l,m⟩ := a.aligned; simp [h,i,j,k,l,m]
    lastEnd := by have h := a.aligned.2.2.2.2.2; simp [← h]
    bounded := by
      intro i hi
      simp only [Array.size_push] at hi
      have h := a.aligned.2.2.2.2.2
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [prior (by omega)]
        simp only [Array.size_append]
        exact Nat.le_trans (a.bounded i lt) (Nat.le_add_right ..)
      · simp [← h] }

@[simp] theorem size_push (a : AnfArena) (n : Row) : (a.push n).size = a.size + 1 := by
  simp [size,push]

end AnfArena

namespace AnfArena

theorem row_push (a : AnfArena) (n : Row) (h : fits n) : (a.push n).row a.size = n := by
  have last : (a.push n).start a.size = a.pool.size := by
    unfold start size
    split
    next e => simpa [e] using a.lastEnd
    next e =>
      have he := a.aligned.2.2.2.2.2
      simp only [push, prior (show a.ops.size-1 < a.ends.size by omega)]
      simpa [e] using a.lastEnd
  unfold row
  rw [last]
  obtain ⟨d,e,t,f,s,m⟩ := a.aligned
  have atEnd {α : Type} {xs : Array α} (eq : xs.size = a.ops.size) (v : α) :
      (xs.push v)[a.ops.size]? = some v := by simp [← eq]
  have ha : (a.pool ++ n.args).extract a.pool.size (a.pool.size + n.args.size) = n.args := by
    simp [Array.extract_append]
  simp only [size,push,atEnd d,atEnd e,atEnd t,atEnd f,atEnd s,
    atEnd m,atEnd (xs := a.ops) rfl,Option.getD_some,halves,ha,
    Nat.toUInt32_eq,UInt32.toNat_ofNat',Nat.mod_eq_of_lt h.1,Nat.mod_eq_of_lt h.2]

theorem row_old (a : AnfArena) (n : Row) {i : Nat} (hi : i < a.size) :
    (a.push n).row i = a.row i := by
  obtain ⟨d,e,t,f,s,m⟩ := a.aligned
  unfold size at hi
  have ha : (a.pool ++ n.args).extract (a.start i) (a.ends[i]?.getD 0) =
      a.pool.extract (a.start i) (a.ends[i]?.getD 0) := by
    have h := a.bounded i hi
    simp [Array.extract_append,Nat.sub_eq_zero_of_le h,Nat.min_eq_left h]
  have h : (a.push n).start i = a.start i := by
    simp only [start,push,prior (show i-1 < a.ends.size by omega)]
  unfold row
  rw [h]
  simp only [push,prior hi,prior (show i < a.data.size by omega),
    prior (show i < a.edges.size by omega),
    prior (show i < a.tags.size by omega),
    prior (show i < a.extra.size by omega),
    prior (show i < a.slots.size by omega),
    prior (show i < a.ends.size by omega),ha]

/-- A single linear reference decode. Only previous rows are visible. -/
def read (ts : Array Term) (i : NodeId) := ts[i.toNat]?.getD .bad
def step (ts : Array Term) (n : Row) := n.build (read ts n.l) (read ts n.r)

def scan (a : AnfArena) : Nat → Array Term
  | 0 => #[]
  | i+1 =>
    let ts := scan a i
    ts.push (step ts (a.row i))

@[simp] theorem size_scan (a : AnfArena) (k : Nat) : (a.scan k).size = k := by
  induction k <;> simp [scan, *]

theorem scan_old (a : AnfArena) (n : Row) (k : Nat) (hk : k ≤ a.size) :
    (a.push n).scan k = a.scan k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scan,scan,ih (by omega),row_old a n hk]

def view (a : AnfArena) (i : NodeId) := read (a.scan a.size) i

def Extends (a b : AnfArena) : Prop :=
  a.size ≤ b.size ∧ ∀ i : NodeId, i.toNat < a.size → b.view i = a.view i

theorem Extends.trans {a b c : AnfArena} (h : Extends a b) (k : Extends b c) : Extends a c :=
  ⟨Nat.le_trans h.1 k.1,fun i hi => (k.2 i (Nat.lt_of_lt_of_le hi h.1)).trans (h.2 i hi)⟩

theorem extends_push (a : AnfArena) (n : Row) : Extends a (a.push n) := by
  refine ⟨by simp,fun i hi => ?_⟩
  unfold view read
  rw [size_push,scan,scan_old a n _ (Nat.le_refl _),prior (by simpa using hi)]

theorem view_push (a : AnfArena) (n : Row) (h : fits n) (bound : a.size < 2^32) :
    (a.push n).view a.size.toUInt32 = n.build (a.view n.l) (a.view n.r) := by
  unfold view read
  rw [size_push,scan,scan_old a n _ (Nat.le_refl _),row_push a n h]
  simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt bound,
    Array.getElem?_push, size_scan, ↓reduceIte, Nat.lt_irrefl]
  rfl

end AnfArena

abbrev AnfArenaM := StateT AnfArena Option

def unpackExp (a : AnfArena) (i : NodeId) : Option AnfExp :=
  match a.view i with
  | .exp e => some e
  | _ => none

def DenotesExp (a : AnfArena) (i : NodeId) (e : AnfExp) : Prop := a.view i = .exp e

def ExpRel : Refine.Rel AnfExp (NodeId × AnfArena) :=
  fun e p => DenotesExp p.2 p.1 e

namespace Arena

def emit (n : Row) : AnfArenaM NodeId := fun a =>
  if a.size < 2^32 ∧ AnfArena.fits n then some (a.size.toUInt32,a.push n) else none

/-- Values carried through the builder are just an arena and a root.
The semantic index and the frame property are erased. -/
structure Built (a : AnfArena) (t : Term) where
  id : NodeId
  arena : AnfArena
  ext : a.Extends arena
  lt : id.toNat < arena.size
  ok : arena.view id = t

abbrev Writer (t : Term) := (a : AnfArena) → Option (Built a t)

def write {t : Term} (a : AnfArena) (n : Row) (xs : List AnfAtom)
    (h : n.assemble xs (a.view n.l) (a.view n.r) = t) : Option (Built a t) :=
  match he : encode xs with
  | none => none
  | some ys =>
    let m := { n with args := ys.toArray }
    if hb : a.size < 2^32 ∧ AnfArena.fits m then
      some ⟨a.size.toUInt32,a.push m,a.extends_push m,
        by simp [Nat.mod_eq_of_lt hb.1],by
          rw [AnfArena.view_push _ _ hb.2 hb.1]
          simp only [Row.build, Row.atoms,m,List.toList_toArray,decode_encode he]
          exact h⟩
    else none

def leaf {t : Term} (n : Row) (xs : List AnfAtom)
    (h : ∀ l r, n.assemble xs l r = t) : Writer t :=
  fun a => write a n xs (h _ _)

def unary {t u : Term} (n : Row) (xs : List AnfAtom) (body : Writer u)
    (h : ∀ r, n.assemble xs u r = t) : Writer t := fun a => do
  let b ← body a
  let c ← write (t := t) b.arena {n with l := b.id} xs (by
    change n.assemble xs (b.arena.view b.id) _ = t
    rw [b.ok]; exact h _)
  return ⟨c.id,c.arena,b.ext.trans c.ext,c.lt,c.ok⟩

def binary {t u v : Term} (n : Row) (xs : List AnfAtom) (left : Writer u) (right : Writer v)
    (h : n.assemble xs u v = t) : Writer t := fun a => do
  let l ← left a
  let r ← right l.arena
  let c ← write (t := t) r.arena {n with l := l.id, r := r.id} xs (by
    change n.assemble xs (r.arena.view l.id) (r.arena.view r.id) = t
    rw [r.ext.2 _ l.lt,l.ok,r.ok]; exact h)
  return ⟨c.id,c.arena,(l.ext.trans r.ext).trans c.ext,c.lt,c.ok⟩

def binding (x : Nat) (rep : SlotRep) (r : AnfRhs) : Row × List AnfAtom :=
  let mk := fun (op : Op) (y : Nat) (tag : UInt16) (aux : Detail) (as : List AnfAtom) =>
    ({ op,x,y,tag,aux,rep : Row },as)
  match r with
  | .atom a => mk .atom 0 0 .empty [a]
  | .prim op a b => mk .prim 0 0 (.prim op) [a,b]
  | .ctorBox t as => mk .ctor 0 t .empty as
  | .reuseCtor y t as => mk .reuse y t .empty as
  | .projField y i => mk .proj i 0 .empty [.var y]
  | .directCall f as => mk .direct f 0 .empty as
  | .returnFields t as => mk .fields 0 t .empty as
  | .readResult y f b => mk .result y 0 (.result f b) []
  | .papData t ts ar as => mk .papData ar t (.table ts.toArray) as
  | .dispatch ts a as => mk .dispatch 0 0 (.table ts.toArray) (a::as)
  | .mkPap f ar as => mk .pap f 0 .empty (.var ar::as)
  | .applyN a as => mk .apply 0 0 .empty (a::as)
  | .mkArray as => mk .array 0 0 .empty as
  | .arrayReserve a => mk .reserve 0 0 .empty [a]
  | .arrayReplicate a b => mk .replicate 0 0 .empty [a,b]
  | .arraySwapCow y a b => mk .swap y 0 .empty [a,b]
  | .arrayLen y => mk .len y 0 .empty []
  | .arrayGet y i w => mk .get y 0 (.fallback w) [i]
  | .arraySetCow y i a => mk .set y 0 .empty [i,a]
  | .arrayPushCow y a => mk .push y 0 .empty [a]
  | .runtimeCall op as => mk .runtime 0 0 (detail op) as

theorem binding_ok (x : Nat) (rep : SlotRep) (rhs : AnfRhs) (b : AnfExp) (r : Term) :
    (binding x rep rhs).1.assemble (binding x rep rhs).2 (.exp b) r =
      .exp (.letVal x rhs b rep) := by
  cases rhs <;> first | rfl | simp [binding,Row.assemble,Row.mkRhs,Term.expr]

mutual
def compile (e : AnfExp) : Writer (.exp e) :=
  match e with
  | .ret a => leaf {op := .ret} [a] (by intros; rfl)
  | .letVal x rhs b rep =>
    let p := binding x rep rhs
    unary p.1 p.2 (compile b) (binding_ok x rep rhs b)
  | .dup x b => unary {op := .dup,x} [] (compile b) (by intros; rfl)
  | .drop x b => unary {op := .drop,x} [] (compile b) (by intros; rfl)
  | .dropReuse x b => unary {op := .dropReuse,x} [] (compile b) (by intros; rfl)
  | .reset x y k ps b => unary {op := .reset,x,y} (.var k :: ps.map .var) (compile b)
      (by intro; simp [Row.assemble,Term.expr,names,Function.comp_def])
  | .cases x as d =>
    let last : Writer (.arms [] d) := match d with
      | none => leaf {op := .nil} [] (by intros; rfl)
      | some b => unary {op := .otherwise} [] (compile b) (by intros; rfl)
    unary {op := .cases,x} [] (compileArms as d last) (by intros; rfl)
  | .ifScalar c t f => binary {op := .cond} [c] (compile t) (compile f) rfl
  | .jp x ps b e => binary {op := .jp,x} (ps.map .var) (compile b) (compile e)
      (by simp [Row.assemble,Term.expr])
  | .jmp x as => leaf {op := .jmp,x} as (by intros; rfl)
  | .tailCall x as => leaf {op := .tail,x} as (by intros; rfl)

def compileArms (as : List AnfAlt) (d : Option AnfExp) (last : Writer (.arms [] d)) :
    Writer (.arms as d) :=
  match as with
  | [] => last
  | .mk tag sc ps e :: rest =>
    binary {op := .arm,x := if sc then 1 else 0,tag} (ps.map .var) (compile e) (compileArms rest d last)
      (by cases sc <;> simp [Row.assemble,Term.expr,Term.alts,Term.other])
end

end Arena

def packExp (e : AnfExp) : AnfArenaM NodeId := fun a =>
  (Arena.compile e a).map fun b => (b.id,b.arena)

theorem pack_denotes {a b : AnfArena} {i : NodeId} {e : AnfExp}
    (h : (packExp e).run a = some (i,b)) : DenotesExp b i e := by
  obtain ⟨q,_,he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact q.ok

theorem unpack_pack_id {a b : AnfArena} {i : NodeId} {e : AnfExp}
    (h : (packExp e).run a = some (i,b)) : unpackExp b i = some e := by
  unfold unpackExp
  rw [show b.view i = .exp e from pack_denotes h]

theorem unpack_rel :
    (ExpRel ⇒ᵣ Eq) some (fun p => unpackExp p.2 p.1) := by
  intro e p h
  change p.2.view p.1 = .exp e at h
  simp only [unpackExp,h]

/-- Declaration metadata is orthogonal to the term algebra. -/
def AnfArena.withDecls (a : AnfArena) (roots : Array NodeId) (summaries : Array UInt64) :=
  {a with roots,summaries}

@[simp] theorem AnfArena.view_withDecls (a : AnfArena) (rs : Array NodeId)
    (cs : Array UInt64) (i : NodeId) : (a.withDecls rs cs).view i = a.view i := by
  have same (k : Nat) : (a.withDecls rs cs).scan k = a.scan k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [AnfArena.scan,AnfArena.scan,ih]; rfl
  unfold AnfArena.view
  rw [same]; rfl

def packDecl (e : AnfExp) (summary : CamSummary64) : AnfArenaM NodeId := fun a =>
  ((packExp e).run a).map fun (i,b) =>
    (i,b.withDecls (b.roots.push i) (b.summaries.push summary.word))

theorem packDecl_denotes {a b : AnfArena} {i : NodeId} {e : AnfExp} {s : CamSummary64}
    (h : (packDecl e s).run a = some (i,b)) : DenotesExp b i e := by
  obtain ⟨⟨j,c⟩,hp,he⟩ := Option.map_eq_some_iff.mp h
  cases he
  unfold DenotesExp
  rw [AnfArena.view_withDecls]; exact pack_denotes hp

end Sinter.Core
