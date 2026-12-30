/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.ScopedAeGraph
import Trjitt.SkewSpan

/-! Scalar superblocks with immutable address inputs. The sole side exit
of a guard publishes its label, live value and heap. At fallthrough the
entire register file is visible. Guest accesses and integer division are
barriers. A typed read uses the same byte slab as arena zero. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
namespace Sinter.Core.SuperblockSched
open Sinter.Ir Sinter.Ir.Slab Trjitt.SkewSpan

inductive Origin where
  | input | fresh | localHeap
  deriving DecidableEq, Inhabited

/-- Address inputs are frozen on entry to a superblock. The split separates
read-only input objects from objects allocated since the entry snapshot. -/
structure Layout where
  zero : ArenaView
  roots : Array UInt64
  splitAt : Nat
  valid : zero.wf

variable {L : Layout}

structure TypedPtr (L : Layout) where
  base : VReg
  disp : UInt32
  kind : Origin
  present : base.toNat < L.roots.size
  exactOff : L.zero.maskedOff (rdReg L.roots base) disp =
    (rdReg L.roots base).toNat + disp.toNat
  extent : (rdReg L.roots base).toNat + disp.toNat + 8 ≤ L.zero.byteLen.toNat
  inputEnd : kind = .input → (rdReg L.roots base).toNat + disp.toNat + 8 ≤ L.splitAt
  freshStart : kind = .fresh → L.splitAt ≤ (rdReg L.roots base).toNat + disp.toNat

def TypedPtr.offset (p : TypedPtr L) := (rdReg L.roots p.base).toNat + p.disp.toNat

theorem in_bounds (p : TypedPtr L) : p.offset + 8 ≤ L.zero.bytes.size := by
  unfold TypedPtr.offset
  rw [← p.exactOff]
  exact L.zero.maskedOff_in_bounds L.valid _ _ .w64

abbrev Heap (L : Layout) := { b : ByteArray // b.size = L.zero.bytes.size }

def arena0 (b : Heap L) : ArenaView := {L.zero with bytes := b.val}

def load (b : Heap L) (p : TypedPtr L) := baReadU64LE b.val p.offset

def store (b : Heap L) (p : TypedPtr L) (v : UInt64) : Heap L :=
  ⟨baWriteU64LE b.val p.offset v,by rw [baWriteU64LE_size,b.property]⟩

theorem load_arena0 (b : Heap L) (p : TypedPtr L) :
    p.offset + 8 ≤ b.val.size ∧
    load b p = (arena0 b).readMasked .w64 true (rdReg L.roots p.base) p.disp := by
  refine ⟨by rw [b.property]; exact in_bounds p,?_⟩
  unfold load TypedPtr.offset
  rw [← p.exactOff]
  rfl

theorem store_arena0 (b : Heap L) (p : TypedPtr L) (v : UInt64) :
    arena0 (store b p v) = (arena0 b).writeMasked .w64 (rdReg L.roots p.base) p.disp v := by
  have hx : (arena0 b).maskedOff (rdReg L.roots p.base) p.disp = p.offset := p.exactOff
  simp only [ArenaView.writeMasked,hx]
  simp only [arena0,store]


/-- Refinement at a concrete Sinter slot. Occupancy of arena zero and
the immutable base binding are explicit, independent of the token. -/
theorem typed_load_step {m : SinterModule} {s : ExecState} {f : SinterFunc}
    (cur : Current f m s) (b : Heap L) (p : TypedPtr L) (d tok : VReg)
    (zero : s.arenas[0]? = some (arena0 b))
    (root : rdReg s.regs p.base = rdReg L.roots p.base) :
    suppliedStep (.sliceLoad .w64 true d 0 p.base tok p.disp) m s =
      some (.next (put s d (load b p,some 0))) := by
  obtain ⟨hf,hb⟩ := cur
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  obtain ⟨hz,eq⟩ := Array.getElem?_eq_some_iff.mp zero
  simp only [suppliedStep,stepWith,hi,hb,↓reduceDIte,show (0:UInt16).toNat = 0 from rfl,
    hz,eq,root,← (load_arena0 b p).2,show (MemWidth.w64 == .w128) = false from rfl,
    Bool.false_eq_true,↓reduceIte,put]

theorem typed_store_step {m : SinterModule} {s : ExecState} {f : SinterFunc}
    (cur : Current f m s) (b : Heap L) (p : TypedPtr L) (x out tok : VReg)
    (zero : s.arenas[0]? = some (arena0 b))
    (root : rdReg s.regs p.base = rdReg L.roots p.base) :
    suppliedStep (.sliceStore .w64 out 0 p.base x tok p.disp) m s =
      some (.next {s with pc := s.pc+1, arenas := s.arenas.set! 0 (arena0 (store b p (rdReg s.regs x)))}) := by
  obtain ⟨hf,hb⟩ := cur
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  obtain ⟨hz,eq⟩ := Array.getElem?_eq_some_iff.mp zero
  simp only [suppliedStep,stepWith,hi,hb,↓reduceDIte,show (0:UInt16).toNat = 0 from rfl,
    hz,eq,root,store_arena0,show (MemWidth.w64 == .w128) = false from rfl,
    Bool.false_eq_true,↓reduceIte]

def apart (p q : TypedPtr L) : Bool :=
  (p.base == q.base &&
    (p.disp.toNat + 8 ≤ q.disp.toNat || q.disp.toNat + 8 ≤ p.disp.toNat)) ||
  (p.kind == .input && q.kind == .fresh) || (q.kind == .input && p.kind == .fresh)

theorem apart_ok {p q : TypedPtr L} (h : apart p q) :
    p.offset + 8 ≤ q.offset ∨ q.offset + 8 ≤ p.offset := by
  simp [apart,or_assoc] at h
  unfold TypedPtr.offset
  rcases h with ⟨eq,dis⟩|⟨a,b⟩|⟨a,b⟩
  · rw [eq]; omega
  · exact .inl (Nat.le_trans (p.inputEnd a) (q.freshStart b))
  · exact .inr (Nat.le_trans (q.inputEnd a) (p.freshStart b))

theorem read_store (b : Heap L) {p q : TypedPtr L} (v : UInt64) (h : apart p q) :
    load (store b p v) q = load b q :=
  baReadU64LE_write_disjoint _ _ _ _ (apart_ok h)

private theorem byte_comm (b : ByteArray) (i j : Nat) (v w : UInt8) (h : i ≠ j) :
    (b.set! i v).set! j w = (b.set! j w).set! i v := by
  cases b with
  | mk a =>
    change ByteArray.mk ((a.setIfInBounds i v).setIfInBounds j w) =
      ByteArray.mk ((a.setIfInBounds j w).setIfInBounds i v)
    by_cases hi : i < a.size <;> by_cases hj : j < a.size <;>
      simp [Array.setIfInBounds,hi,hj]
    apply Array.set_comm <;> first | exact h | exact Ne.symm h

private theorem map_word (f : ByteArray → ByteArray) (j : Nat)
    (sz : ∀ b, (f b).size = b.size)
    (comm : ∀ k, k < 8 → ∀ (b : ByteArray) v, f (b.set! (j+k) v) = (f b).set! (j+k) v)
    (b : ByteArray) (w : UInt64) :
    f (baWriteU64LE b j w) = baWriteU64LE (f b) j w := by
  unfold baWriteU64LE
  rw [sz]
  split
  · have z : ∀ (b : ByteArray) v, f (b.set! j v) = (f b).set! j v := comm 0 (by decide)
    simp only [z,
      comm 1 (by decide),
      comm 2 (by decide),
      comm 3 (by decide),
      comm 4 (by decide),
      comm 5 (by decide),
      comm 6 (by decide),
      comm 7 (by decide)]

  · rfl

private theorem byte_word (b : ByteArray) (i j : Nat) (v : UInt8) (w : UInt64)
    (h : i < j ∨ j+8 ≤ i) :
    baWriteU64LE (b.set! i v) j w = (baWriteU64LE b j w).set! i v :=
  (map_word (fun a => a.set! i v) j (fun _ => ByteArray.size_set! ..)
    (fun k hk b u => byte_comm b (j+k) i u v (by omega)) b w).symm

theorem stores_comm (b : Heap L) {p q : TypedPtr L} (v w : UInt64) (h : apart p q) :
    store (store b p v) q w = store (store b q w) p v := by
  have dis := apart_ok h
  apply Subtype.ext
  exact map_word (fun a => baWriteU64LE a q.offset w) p.offset
    (fun _ => baWriteU64LE_size ..)
    (fun k hk a u => byte_word a (p.offset+k) q.offset u w (by omega)) b.val v

inductive RHS (L : Layout) where
  | alu (op : AluOp) (x y : VReg)
  | typed (ptr : TypedPtr L)
  | guest (view : UInt16) (index : VReg) (disp : UInt32)

inductive Op (L : Layout) where
  | set (dst : VReg) (rhs : RHS L)
  | write (ptr : TypedPtr L) (src : VReg) (owned : ptr.kind ≠ .input)
  | guard (cond live : VReg) (cold : UInt16)

inductive MemAccessKind (L : Layout) where
  | none
  | typedHeapRead (p : TypedPtr L)
  | guestSfiRead (view : UInt16)
  | heapWrite (p : TypedPtr L)

inductive TrapKind where
  | total | guestSfiRead | divRem | guard
  deriving DecidableEq, Inhabited

/-- Sparse masks. Scalar operations have at most two reads and one write. -/
abbrev RegReadMask := List VReg
abbrev RegWriteMask := Option VReg

structure Resources (L : Layout) where
  reads : RegReadMask
  writes : RegWriteMask
  mem : MemAccessKind L
  trap : TrapKind

def RHS.resources (d : VReg) : RHS L → Resources L
  | .alu op x y => ⟨[x,y],some d,.none,if totalAlu op then .total else .divRem⟩
  | .typed p => ⟨[p.base],some d,.typedHeapRead p,.total⟩
  | .guest v i _ => ⟨[i],some d,.guestSfiRead v,.guestSfiRead⟩

def resources : Op L → Resources L
  | .set d rhs => rhs.resources d
  | .write p x _ => ⟨[p.base,x],none,.heapWrite p,.total⟩
  | .guard c x _ => ⟨[c,x],none,.none,.guard⟩

def noRead (d : RegWriteMask) (rs : RegReadMask) : Bool :=
  match d with
  | none => true
  | some x => !rs.contains x

def noWrite (a b : RegWriteMask) : Bool :=
  match a,b with
  | some x,some y => x != y
  | _,_ => true

def memFree : MemAccessKind L → MemAccessKind L → Bool
  | .heapWrite p,.typedHeapRead q | .heapWrite p,.heapWrite q => apart p q
  | .typedHeapRead q,.heapWrite p => apart p q
  | .guestSfiRead _,_ | _,.guestSfiRead _ => false
  | _,_ => true

def speculates (a b : Resources L) : Bool :=
  b.trap == .total &&
    (a.trap == .total || (a.trap == .guard && b.writes.isSome))

def canCross (earlier later : Op L) : Bool :=
  let a := resources earlier
  let b := resources later
  speculates a b && noWrite a.writes b.writes && noRead a.writes b.reads &&
    noRead b.writes a.reads && memFree a.mem b.mem

structure State (L : Layout) where
  regs : Array UInt64
  heap : Heap L
  guests : Array ArenaView

inductive Exit (L : Layout) where
  | next (s : State L)
  | cold (label : UInt16) (value : UInt64) (heap : Heap L)
  | trap (code : UInt32) (heap : Heap L)

def State.put (s : State L) (d : VReg) (v : UInt64) : State L :=
  {s with regs := wrReg s.regs d v}

def State.write (s : State L) (p : TypedPtr L) (v : UInt64) : State L :=
  {s with heap := store s.heap p v}

def RHS.eval (s : State L) : RHS L → Option UInt64
  | .alu op x y => evalAlu op (rdReg s.regs x) (rdReg s.regs y)
  | .typed p => some (load s.heap p)
  | .guest v i d => s.guests[v.toNat]?.map fun a =>
    a.readMasked .w64 true (rdReg s.regs i) d

def step (op : Op L) : Exit L → Exit L
  | .next s =>
    match op with
    | .set d r =>
      match r.eval s with
      | some v => .next (s.put d v)
      | none => .trap (match r with | .guest .. => 2 | _ => 1) s.heap
    | .write p x _ => .next (s.write p (rdReg s.regs x))
    | .guard c live label =>
      if rdReg s.regs c != 0 then .next s else .cold label (rdReg s.regs live) s.heap
  | stopped => stopped

def execute (xs : List (Op L)) (s : Exit L) := xs.foldl (fun a op => step op a) s

theorem rhs_total (s : State L) (r : RHS L) (d : VReg) (h : (r.resources d).trap = .total) :
    ∃ v, r.eval s = some v := by
  cases r with
  | typed => exact ⟨_,rfl⟩
  | guest => contradiction
  | alu op x y =>
    simp [RHS.resources] at h
    exact ScopedAeGraph.totalAlu_ok op h _ _

theorem after_put (s : State L) (r : RHS L) (x d : VReg) (v : UInt64)
    (h : noRead (some x) (r.resources d).reads) :
    r.eval (s.put x v) = r.eval s := by
  cases r <;> simp [RHS.resources,noRead] at h <;> simp only [RHS.eval,State.put]
  · rw [readOther _ _ (Ne.symm h.1),readOther _ _ (Ne.symm h.2)]
  · rw [readOther _ _ (Ne.symm h)]

theorem after_store (s : State L) (r : RHS L) (d : VReg) (p : TypedPtr L) (v : UInt64)
    (h : memFree (.heapWrite p) (r.resources d).mem) :
    r.eval (s.write p v) = r.eval s := by
  cases r with
  | guest => contradiction
  | alu => rfl
  | typed => exact congrArg some (read_store _ _ h)

@[simp] theorem rhs_dst (r : RHS L) (d : VReg) : (r.resources d).writes = some d := by
  cases r <;> rfl

theorem no_guard (r : RHS L) (d : VReg) : (r.resources d).trap ≠ .guard := by
  cases r <;> simp [RHS.resources]; split <;> decide

theorem step_set (s : State L) (d : VReg) (r : RHS L) {v : UInt64} (h : r.eval s = some v) :
    step (.set d r) (.next s) = .next (s.put d v) := by simp [step,h]


theorem cross_ok {a b : Op L} (ok : canCross a b) (s : Exit L) :
    step b (step a s) = step a (step b s) := by
  cases s with
  | cold | trap => rfl
  | next s =>
    cases a <;> cases b <;>
      simp only [canCross,speculates,resources,rhs_dst,no_guard,Bool.and_eq_true,
        Bool.or_eq_true,beq_iff_eq,Option.isSome_some,Option.isSome_none,
        Bool.false_eq_true, false_and, and_false, and_true, or_false, false_or,
        reduceCtorEq] at ok <;> try contradiction
    case set.set x r y t =>
      obtain ⟨⟨⟨⟨⟨ht,hr⟩,ne⟩,hx⟩,hy⟩,_⟩ := ok
      obtain ⟨u,hu⟩ := rhs_total s r x hr
      obtain ⟨v,hv⟩ := rhs_total s t y ht
      have neq : x ≠ y := by simpa [noWrite] using ne
      rw [step_set _ _ _ hu,step_set _ _ _ hv,
        step_set _ _ _ ((after_put s t x y u hx).trans hv),
        step_set _ _ _ ((after_put s r y x v hy).trans hu)]
      simp only [State.put,ScopedAeGraph.write_comm _ _ _ _ _ neq]
    case set.write d r p x _ =>
      have mem : memFree (.heapWrite p) (r.resources d).mem := by
        have a := ok.2
        cases r <;> exact a
      obtain ⟨u,hu⟩ := rhs_total s r d (by grind)
      have ne : x ≠ d := by simp [noRead,noWrite] at ok; grind
      rw [step_set _ _ _ hu]
      change Exit.next _ = step _ (.next (s.write p (rdReg s.regs x)))
      rw [step_set _ _ _ ((after_store s r d p _ mem).trans hu)]
      simp only [State.put,State.write,readOther _ _ ne]
    case write.set p x _ d r =>
      obtain ⟨u,hu⟩ := rhs_total s r d (by grind)
      have ne : x ≠ d := by simp [noRead,noWrite] at ok; grind
      rw [step_set _ _ _ hu]
      change step _ (.next (s.write p (rdReg s.regs x))) = Exit.next _
      rw [step_set _ _ _ ((after_store s r d p _ ok.2).trans hu)]
      simp only [State.put,State.write,readOther _ _ ne]
    case write.write p x _ q y _ =>
      simp only [step,State.write,stores_comm _ _ _ (show apart p q from ok.2)]
    case guard.set c x l d r =>
      obtain ⟨u,hu⟩ := rhs_total s r d (by grind)
      have ne : c ≠ d ∧ x ≠ d := by simp [noRead,noWrite] at ok; grind
      rw [step_set _ _ _ hu]
      cases he : (rdReg s.regs c != 0) <;>
        simp [step,State.put,readOther _ _ ne.1,readOther _ _ ne.2,hu,he]


def latency : Op L → Nat
  | .set _ (.typed _) | .set _ (.guest ..) => 4
  | .set _ (.alu .mul64 ..) | .set _ (.alu .mul32 ..) => 3
  | .set _ (.alu op ..) => if totalAlu op then 1 else 12
  | _ => 1

def adjacent (x y : TypedPtr L) : Bool :=
  x.base == y.base && x.disp.toNat % 8 == 0 &&
    (x.disp.toNat + 8 == y.disp.toNat || y.disp.toNat + 8 == x.disp.toNat)

def pair (a b : Op L) : Bool :=
  match (resources a).mem,(resources b).mem with
  | .typedHeapRead x,.typedHeapRead y | .heapWrite x,.heapWrite y => adjacent x y
  | _,_ => false

structure Task (L : Layout) where
  op : Op L
  height : Nat

def window := 16

/-- Reverse list priorities. Only latency estimates are windowed.
An instruction can never skip an unexamined dependency. -/
def rank (op : Op L) (tail : List (Task L)) : Task L :=
  let w := (resources op).writes
  let rest := (tail.take window).foldl (fun n x =>
    if noRead w (resources x.op).reads then n else max n x.height) 0
  ⟨op, latency op + rest⟩

def priorities : List (Op L) → List (Task L)
  | [] => []
  | op::ops =>
    let tail := priorities ops
    rank op tail :: tail

theorem priorities_ops (xs : List (Op L)) : (priorities xs).map Task.op = xs := by
  induction xs <;> simp [priorities,rank, *]

def score (prev : Option (Op L)) (t : Task L) : Nat :=
  t.height + if prev.any (pair · t.op) then 32 else 0

/-- Each ready choice carries the exchange lemma for its own prefix. -/
structure Pick (ok : Op L → Bool) (xs : List (Task L)) where
  first : Task L
  rest : List (Task L)
  ready : ok first.op
  perm : (first :: rest).Perm xs
  same : ∀ s, execute (rest.map Task.op) (step first.op s) = execute (xs.map Task.op) s

def here (ok : Op L → Bool) (a : Task L) (xs : List (Task L)) :
    Option (Pick ok (a::xs)) :=
  if h : ok a.op then some ⟨a,xs,h,List.Perm.refl _,fun _ => rfl⟩ else none

def promote (ok : Op L → Bool) (a : Task L) {xs : List (Task L)}
    (p : Pick (fun b => ok b && canCross a.op b) xs) : Pick ok (a::xs) :=
  ⟨p.first,a::p.rest,(Bool.and_eq_true_iff.mp p.ready).1,
    (List.Perm.swap ..).trans (.cons _ p.perm),by
      intro s
      change execute _ (step a.op (step p.first.op s)) = execute _ (step a.op s)
      rw [← cross_ok (Bool.and_eq_true_iff.mp p.ready).2]
      exact p.same _⟩

def pick (prev : Option (Op L)) : (k : Nat) → (ok : Op L → Bool) →
    (xs : List (Task L)) → Option (Pick ok xs)
  | 0,_,_ | _,_,[] => none
  | n+1,ok,a::xs =>
    match pick prev n (fun b => ok b && canCross a.op b) xs with
    | none => here ok a xs
    | some p =>
      if ok a.op && score prev a ≥ score prev p.first then here ok a xs
      else some (promote ok a p)

/-- One bounded ready-list scan per issue. Lookahead crosses guards only
in superblock mode. -/
def issue (linear : Bool) : Nat → Option (Op L) → List (Task L) → List (Op L)
  | 0,_,xs => xs.map Task.op
  | n+1,prev,xs =>
    let k := if linear then min window ((xs.take window).takeWhile
      (fun t => (resources t.op).trap != .guard)).length else window
    match pick prev k (fun _ => true) xs with
    | none => match xs with
      | [] => []
      | x::rest => x.op :: issue linear n (some x.op) rest
    | some p => p.first.op :: issue linear n (some p.first.op) p.rest

theorem issue_ok (linear : Bool) (n : Nat) (prev : Option (Op L)) (xs : List (Task L)) :
    (issue linear n prev xs).Perm (xs.map Task.op) ∧
    ∀ s, execute (issue linear n prev xs) s = execute (xs.map Task.op) s := by
  induction n generalizing prev xs with
  | zero => exact ⟨List.Perm.refl _,fun _ => rfl⟩
  | succ n ih =>
    simp only [issue]
    split
    · cases xs with
      | nil => exact ⟨List.Perm.refl _,fun _ => rfl⟩
      | cons x xs =>
        have h := ih (some x.op) xs
        exact ⟨.cons _ h.1,fun s => h.2 (step x.op s)⟩
    · rename_i p _
      have h := ih (some p.first.op) p.rest
      exact ⟨(List.Perm.cons p.first.op h.1).trans (p.perm.map Task.op),
        fun s => (h.2 (step p.first.op s)).trans (p.same s)⟩

def scheduleLinear (xs : List (Op L)) := issue true xs.length none (priorities xs)
def scheduleSuperblock (xs : List (Op L)) := issue false xs.length none (priorities xs)

theorem scheduleLinear_ok (xs : List (Op L)) (s : Exit L) :
    execute (scheduleLinear xs) s = execute xs s := by
  rw [scheduleLinear,(issue_ok ..).2,priorities_ops]

theorem scheduleSuperblock_ok (xs : List (Op L)) (s : Exit L) :
    execute (scheduleSuperblock xs) s = execute xs s := by
  rw [scheduleSuperblock,(issue_ok ..).2,priorities_ops]

theorem schedule_perm (xs : List (Op L)) : (scheduleSuperblock xs).Perm xs := by
  simpa only [scheduleSuperblock,priorities_ops] using
    (issue_ok false xs.length none (priorities xs)).1


/-- An exit discards all unissued instructions. In particular an early
cold exit can run a different number of steps after scheduling. -/
abbrev Cursor (L : Layout) := List (Op L) × Exit L

def tick : Cursor L → Option (Cursor L)
  | ([],_) => none
  | (a::xs,s) =>
    match step a s with
    | .next t => some (xs,.next t)
    | .cold l v h => some ([],.cold l v h)
    | .trap c h => some ([],.trap c h)

theorem retire (xs : List (Op L)) (s : Exit L) :
    ∃ k, k ≤ xs.length ∧ (xs ≠ [] → 1 ≤ k) ∧ iter tick k (xs,s) = some ([],execute xs s) := by
  induction xs generalizing s with
  | nil => exact ⟨0,Nat.le_refl _,by simp,rfl⟩
  | cons a xs ih =>
    change ∃ k, _ ∧ _ ∧ iter tick k (a::xs,s) = some ([],execute xs (step a s))
    cases he : step a s with
    | next u =>
      obtain ⟨k,h,_,eq⟩ := ih (.next u)
      refine ⟨k+1,Nat.succ_le_succ h,Nat.succ_pos k |> fun h _ => h,?_⟩
      simp only [iter,tick,he,Option.bind_some,eq]
    | cold l x b =>
      have e : execute xs (.cold l x b) = .cold l x b := by
        clear ih; induction xs <;> simp_all only [execute,List.foldl_cons,List.foldl_nil,step]
      exact ⟨1,by simp,by simp,by simp [iter,tick,he,e]⟩
    | trap c b =>
      have e : execute xs (.trap c b) = .trap c b := by
        clear ih; induction xs <;> simp_all only [execute,List.foldl_cons,List.foldl_nil,step]
      exact ⟨1,by simp,by simp,by simp [iter,tick,he,e]⟩

def Cut (K : Nat) (x y : Cursor L) : Prop :=
  x.1.length ≤ K ∧ y = (scheduleSuperblock x.1,x.2)

def meets (L : Layout) (K : Nat) : Meets (@tick L) (@tick L) K where
  met := Cut K
  look := Cut K
  look_met := id
  next := by
    rintro ⟨xs,s⟩ _ ⟨bound,rfl⟩
    have len := (schedule_perm xs).length_eq
    by_cases empty : scheduleSuperblock xs = []
    · left; simp [empty,tick]
    right
    obtain ⟨a,_,_,ha⟩ := retire xs s
    obtain ⟨b,ub,lb,hb⟩ := retire (scheduleSuperblock xs) s
    rw [scheduleSuperblock_ok] at hb
    exact ⟨a,b,_,_,lb empty,Nat.le_trans ub (len ▸ bound),ha,hb,by
      exact ⟨Nat.zero_le _,rfl⟩⟩

def skew (L : Layout) (K : Nat) : Skew (runs (@tick L)) (runs (@tick L)) :=
  (meets L K).skew (Cut K) id

theorem schedule_skew_ok (L : Layout) (K : Nat) :
    (skew L K).ObservesWithin (fun k => k.val ≤ K) (steps tick).of :=
  ⟨K,((meets L K).observes (start := Cut K) id).mono fun _ h => ⟨h,h⟩⟩

end Sinter.Core.SuperblockSched
