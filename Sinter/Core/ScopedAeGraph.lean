/- SPDX-License-Identifier: AGPL-3.0-only -/
import Std.Data.TreeMap.Lemmas
import Sinter.Core.RegionLayout
import Sinter.Core.RegionRewrite
import Sinter.Backend.RegAlloc
import Sinter.Refine.BitSet

/-! An instruction slot is also a fuel debit. A dead slot becomes a low-bank
self-copy. A normal exit exposes the complete state including both banks. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Sinter.Core
open Sinter.Ir
namespace ScopedAeGraph

abbrev EId := UInt32
def nullId : EId := 0xffffffff

inductive Node where
  | pure (e : Expr) (inputs : List EId)
  | union (a b : EId)
  deriving DecidableEq, Inhabited

def Node.deps : Node → List EId
  | .pure _ xs => xs
  | .union a b => [a,b]

def weight : Expr → Nat
  | .imm .add64 _ 0 => 0
  | .bin .mul64 .. | .imm .mul64 .. => 3
  | .bin .. | .cmp .. | .mux .. => 2
  | _ => 1

-- Keep the hash executable by kernel reduction as well as native code.
@[inline] private def mix (a b : UInt64) : UInt64 :=
  let h := a * 0x9e3779b185ebca87 + b * 0xc2b2ae3d27d4eb4f
  h ^^^ (h >>> 29) ^^^ (h >>> 47)

def hashExpr : Expr → UInt64
  | .lit t n => mix t.code.toUInt64 n
  | .mov t x => mix (16+t.code.toUInt64) x.toUInt64
  | .bin op x y => mix (32+op.code.toUInt64) (x.toUInt64*65536+y.toUInt64)
  | .imm op x k => mix (96+op.code.toUInt64) (x.toUInt64*4294967296+k.toUInt64)
  | .cmp cc w x y => mix (160+cc.code.toUInt64) (x.toUInt64*131072+y.toUInt64*2+w.toUInt64)
  | .mux t c x y => mix (192+t.code.toUInt64) (c.toUInt64*4294967296+x.toUInt64*65536+y.toUInt64)
  | .len v t => mix (208+v.toUInt64) t.toUInt64

def Node.hash : Node → UInt64
  | .pure e xs => xs.foldl (fun h i => mix h i.toUInt64) (hashExpr e)
  | .union x y => mix x.toUInt64 y.toUInt64

structure Cell where
  node : Node
  cost : Nat
  pressure : Nat
  best : EId
  deriving Inhabited

structure PureSea where
  nodes : Array Cell := #[]
  slots : Array EId := Array.replicate 32 nullId
  ordered : ∀ i (h : i < nodes.size), ∀ j ∈ nodes[i].node.deps, j.toNat < i

def emptySea : PureSea := { ordered := by simp }

namespace PureSea

private def locate (ns : Array Cell) (slots : Array EId) (key : Node) :
    Nat → Nat → Nat
  | 0, _ => slots.size
  | k+1, i =>
    let j := slots[i]?.getD nullId
    if j == nullId || (ns[j.toNat]?.map (fun c => decide (c.node = key))).getD false
    then i else locate ns slots key k ((i+1)%slots.size)

private def probe (ns : Array Cell) (slots : Array EId) (key : Node) :=
  locate ns slots key slots.size (key.hash.toNat % slots.size)

private def grow (g : PureSea) : Array EId :=
  if 2*g.nodes.size < g.slots.size then g.slots else
    (g.nodes.foldl (init := ((0 : Nat), Array.replicate (max 32 (g.slots.size*2)) nullId))
      (fun (i,t) c => (i+1,t.setIfInBounds (probe g.nodes t c.node) i.toUInt32))).2

def info (g : PureSea) (i : EId) : Cell := g.nodes[i.toNat]?.getD default

private def insertPressure (p : Nat) : List Nat → List Nat
  | [] => [p]
  | q::qs => if p ≥ q then p::q::qs else q::insertPressure p qs

/-- Sethi–Ullman numbers in descending order. A missing operand is a
register leaf. A union selects one child and never evaluates both. -/
def measure (g : PureSea) (id : EId) (key : Node) : Cell :=
  match key with
  | .pure e xs =>
    let ps := ((xs.map fun x => (g.info x).pressure) ++ List.replicate (e.reads.length-xs.length) 1).foldr insertPressure []
    let p := ps.foldl (fun (k,q) v => (k+1,max q (k+v))) (0,1)
    ⟨key, xs.foldl (fun n x => n + (g.info x).cost) (weight e),p.2,id⟩
  | .union a b =>
    let chosen := if (g.info b).cost ≤ (g.info a).cost then g.info b else g.info a
    {chosen with node := key}

/-- Open addressing with a reserved sentinel. Only the index is rehashed.
The ordering certificate is erased. Even calls with stale IDs cannot
introduce forward references. -/
def intern (g : PureSea) (key : Node) : PureSea × EId :=
  let slots := grow g
  let p := probe g.nodes slots key
  let old := slots[p]?.getD nullId
  if old != nullId then (g,old)
  else if h : g.nodes.size < nullId.toNat ∧ key.deps.all (fun j => j.toNat < g.nodes.size) then
    let id := g.nodes.size.toUInt32
    let c := g.measure id key
    (⟨g.nodes.push c, slots.setIfInBounds p id, by
      intro i hi
      simp only [Array.size_push] at hi
      by_cases lt : i < g.nodes.size
      · rw [Array.getElem_push_lt lt]
        exact g.ordered i lt
      · have eq : i = g.nodes.size := by omega
        subst i
        rw [Array.getElem_push_eq]
        have cn : c.node = key := by cases key <;> rfl
        rw [cn]
        simpa using h.2⟩,id)
  else (g,nullId)


/-- Rehashing never renumbers an existing enode or changes its contents. -/
theorem intern_preserves (g : PureSea) (key : Node) (i : Nat) (hi : i < g.nodes.size) :
    (g.intern key).1.nodes[i]? = some g.nodes[i] := by
  unfold intern
  dsimp only
  split
  · exact Array.getElem?_eq_getElem hi
  split
  · simp [Array.getElem?_push,hi,Nat.ne_of_lt hi]
  · exact Array.getElem?_eq_getElem hi

end PureSea

/-- Absolute generations avoid touching the expression table on a write.
The persistent maps share untouched paths between sibling blocks.
A short branch can use a high register without copying the whole bank. -/
structure Epoch where
  now : Nat
  /-- Installed bindings can only mention registers strictly below this bound. -/
  bound : Nat
  changed : Std.TreeMap Nat Nat

def Epoch.age (g : Epoch) (x : VReg) := g.changed[x.toNat]?.getD 0

def Epoch.bump (g : Epoch) (x : VReg) : Epoch :=
  ⟨g.now+1,g.bound,if x.toNat < g.bound then g.changed.insert x.toNat (g.now+1) else g.changed⟩

structure Entry where
  e : Expr
  dst : VReg
  id : EId
  stamp : Nat
  call : Nat

def full : Expr → Bool
  | .lit .. | .mov .. | .mux .. => true
  | _ => false

def copyValue (e : Expr) (s : ExecState) (x : VReg) : Value :=
  (rdReg s.regs x, if full e then some (rdReg s.regsHi x) else none)

def Entry.fresh (b : Entry) (g : Epoch) : Bool :=
  (b.dst :: b.e.reads).all fun x => g.age x ≤ b.stamp

def Entry.Ok (b : Entry) (g : Epoch) (s : ExecState) : Prop :=
  b.stamp ≤ g.now ∧ b.e.safe ∧
  (∀ x ∈ b.dst :: b.e.reads, x.toNat < g.bound) ∧ (b.fresh g → b.e.eval s = some (copyValue b.e s b.dst))

abbrev Index := Std.TreeMap Nat Entry
def Index.fetch (a : Index) (i : Nat) := a[i]?
def Index.write (a : Index) (i : Nat) (b : Entry) : Index := a.insert i b
def Index.stores (a : Index) (b : Entry) := ∃ i : Nat, a[i]? = some b

theorem mem_write {a : Index} {i : Nat} {b c : Entry}
    (h : (a.write i b).stores c) : c = b ∨ a.stores c := by
  obtain ⟨j,hj⟩ := h
  simp only [Index.write, Std.TreeMap.getElem?_insert] at hj
  split at hj
  · exact .inl (Option.some.inj hj.symm)
  · exact .inr ⟨j,hj⟩

structure Scope where
  /-- Physical register bound for admitting a new binding. -/
  limit : Nat
  epoch : Epoch
  defs : Index := {}
  values : Index := {}
  calls : Nat := 0

def initial (bound : Nat) : Scope := ⟨min bound 65536,⟨0,0,{}⟩,{},{},0⟩

def Scope.contains (g : Scope) (b : Entry) :=
  g.defs.stores b ∨ g.values.stores b

def Scope.Holds (g : Scope) (s : ExecState) :=
  g.limit ≤ s.regs.size ∧ g.epoch.bound ≤ g.limit ∧ ∀ b, g.contains b → b.Ok g.epoch s

def Scope.invalidate (g : Scope) (w : Foot) : Scope :=
  if w.allRegs then initial g.limit
  else {g with epoch := w.regs.foldl Epoch.bump g.epoch}

def Scope.clobber (g : Scope) (w : Foot) : Scope :=
  let g' := g.invalidate w
  {g' with calls := g.calls + (if w.memory then 1 else 0)}

theorem age_bump (g : Epoch) (x y : VReg) :
    (g.bump x).age y = if x = y ∧ x.toNat < g.bound then g.now+1 else g.age y := by
  unfold Epoch.age Epoch.bump
  by_cases hx : x.toNat < g.bound
  · by_cases he : x = y
    · subst y; simp [hx]
    · have hn : x.toNat ≠ y.toNat := fun h => he (UInt16.toNat_inj.mp h)
      simp [hx,he,hn,Std.TreeMap.getElem?_insert,Std.LawfulEqCmp.compare_eq_iff_eq]
  · simp [hx]

theorem epoch_fold (g : Epoch) (xs : List VReg) :
    let q := xs.foldl Epoch.bump g
    q.bound = g.bound ∧ g.now ≤ q.now ∧
    ∀ y, (min (g.age y) (g.now+1) ≤ q.age y) ∧
      (y ∈ xs → y.toNat < g.bound → g.now < q.age y) := by
  induction xs generalizing g with
  | nil => simp [Nat.min_le_left]
  | cons x xs ih =>
    obtain ⟨sz,now,age⟩ := ih (g.bump x)
    have same : (g.bump x).bound = g.bound := by simp [Epoch.bump]
    have inc : (g.bump x).now = g.now+1 := rfl
    refine ⟨sz.trans same,Nat.le_trans (Nat.le_succ _) now,fun y => ?_⟩
    obtain ⟨lo,gt⟩ := age y
    rw [age_bump, inc] at lo
    rw [inc,same] at gt
    simp only [List.mem_cons]
    split at lo <;> grind


variable {s t : ExecState} {g : Scope} {w : Foot} {e : Expr}

theorem initial_ok (n : Nat) (h : n ≤ s.regs.size) : (initial n).Holds s :=
  ⟨by simp [initial]; omega,by simp [initial,Scope.contains,Index.stores]⟩

theorem clobber_ok (h : g.Holds s) (st : Stable w s t) : (g.clobber w).Holds t := by
  unfold Scope.clobber Scope.invalidate
  split
  · exact initial_ok _ (st.size.symm ▸ h.1)
  rename_i ok
  let q := w.regs.foldl Epoch.bump g.epoch
  obtain ⟨sz,now,age⟩ := epoch_fold g.epoch w.regs
  refine ⟨by change g.limit ≤ _; rw [st.size]; exact h.1, ?_, fun b hb => ?_⟩
  · change q.bound ≤ g.limit
    exact sz.symm ▸ h.2.1
  obtain ⟨le,safe,bound,val⟩ := h.2.2 b hb
  refine ⟨Nat.le_trans le now,safe,fun x hx => sz.symm ▸ bound x hx,?_⟩
  intro fresh
  have hf : ∀ x ∈ b.dst :: b.e.reads, q.age x ≤ b.stamp := by
    simpa [Entry.fresh,q] using fresh
  have fr (x) (hx : x ∈ b.dst :: b.e.reads) : w.free x := by
    have ne : x ∉ w.regs := fun mem =>
      Nat.not_lt_of_ge (Nat.le_trans (hf x hx) le) ((age x).2 mem (bound x hx))
    simp [Foot.free,ok,ne]
  have kept : w.keeps b.e := by
    have a : b.e.reads.all w.free := List.all_eq_true.mpr fun x hx => fr x (.tail _ hx)
    unfold Foot.keeps
    rw [a]
    cases he : b.e <;> try rfl
    rw [he] at safe; contradiction
  have old : b.fresh g.epoch := by
    simp only [Entry.fresh,List.all_eq_true,decide_eq_true_eq]
    intro x hx
    have := Nat.le_trans (age x).1 (hf x hx)
    omega
  rw [st.expr kept,val old]
  simp only [copyValue,st.lo _ (fr _ (.head _)),st.hi _ (fr _ (.head _))]

theorem reflStable (w : Foot) (s : ExecState) : Stable w s s :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

def Scope.lookup (g : Scope) (tab : Index) (i : Nat) :=
  (tab.fetch i).filter fun b => b.fresh g.epoch

theorem lookup_ok {a : Index} {i : Nat} {b : Entry} (h : g.Holds s)
    (ha : a = g.defs ∨ a = g.values) (hit : g.lookup a i = some b) :
    b.e.eval s = some (copyValue b.e s b.dst) := by
  obtain ⟨eq,fr⟩ := Option.filter_eq_some_iff.mp hit
  have mem : a.stores b := ⟨i,eq⟩
  exact (h.2.2 b (by unfold Scope.contains; rcases ha with rfl|rfl <;> simp [mem])).2.2.2 fr

def Scope.definition (g : Scope) (x : VReg) :=
  (g.lookup g.defs x.toNat).filter fun b => b.dst == x

theorem def_ok {b : Entry} {x : VReg} (h : g.Holds s) (hit : g.definition x = some b) :
    b.e.eval s = some (copyValue b.e s x) := by
  obtain ⟨eq,hd⟩ := Option.filter_eq_some_iff.mp hit
  rw [← beq_iff_eq.mp hd]
  exact lookup_ok h (.inl rfl) eq

def firstBinding (g : Scope) (b : Entry) :=
  match g.lookup g.values b.id.toNat with
  | some a => a.call == g.calls && decide (a.e = b.e)
  | none => false

def remember (g : Scope) (b : Entry) : Index :=
  if firstBinding g b then g.values else g.values.write b.id.toNat b

theorem mem_remember {g : Scope} {b c : Entry} (h : (remember g b).stores c) :
    c = b ∨ g.values.stores c := by
  unfold remember at h
  split at h
  · exact .inr h
  · exact mem_write h

/-- A write above the largest register mentioned by any
    binding cannot invalidate a binding. The clock still advances, so a new
    binding receives a stamp at least as new as every preceding write. -/
private def supportBound : List VReg → Nat
  | [] => 0
  | x :: xs => max (x.toNat+1) (supportBound xs)

private theorem in_support {x : VReg} {xs : List VReg} (h : x ∈ xs) :
    x.toNat < supportBound xs := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rw [supportBound]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

private theorem expand {b : Entry} {a : Epoch} {s : ExecState} (ok : b.Ok a s) (n : Nat) :
    b.Ok {a with bound := max a.bound n} s :=
  ⟨ok.1,ok.2.1,fun x h => Nat.lt_of_lt_of_le (ok.2.2.1 x h) (Nat.le_max_left ..),ok.2.2.2⟩

def Scope.record (g : Scope) (d : VReg) (e : Expr) (id : EId) : Scope :=
  let q := g.clobber (writes d)
  let used := supportBound (d :: e.reads)
  if e.safe && id != nullId && (writes d).keeps e && used ≤ q.limit then
    let b := Entry.mk e d id q.epoch.now q.calls
    {q with epoch := {q.epoch with bound := max q.epoch.bound used}
            defs := q.defs.write d.toNat b, values := remember q b}
  else q

theorem readHiSelf {d : VReg} {n : Nat} (hd : d.toNat < n) (a : Array UInt64) (v : UInt64) :
    rdReg (wrRegHi n a d v) d = v := by
  apply readSelf (r := if a.size < n then a ++ Array.replicate (n-a.size) 0 else a)
  split <;> simp_all <;> omega

theorem full_eval {v : Value} (he : e.eval s = some v) :
    v.2.isSome = full e := by
  cases e <;> simp [Expr.eval,full] at * <;> grind

theorem record_ok {d : VReg} {v : Value} (h : g.Holds s)
    (he : e.eval s = some v) (id : EId) :
    (g.record d e id).Holds (put s d v) := by
  have st := stable_put s d v
  let q := g.clobber (writes d)
  have hq : q.Holds (put s d v) := clobber_ok h st
  unfold Scope.record
  dsimp only
  split <;> try exact hq
  rename_i ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  let used := supportBound (d :: e.reads)
  have hd : d.toNat < s.regs.size :=
    Nat.lt_of_lt_of_le (in_support (show d ∈ d :: e.reads from .head _))
      (Nat.le_trans ok.2 (by rw [← st.size]; exact hq.1))
  let grown := {q.epoch with bound := max q.epoch.bound used}
  have valid : (Entry.mk e d id q.epoch.now q.calls).Ok grown (put s d v) := by
    refine ⟨Nat.le_refl _,ok.1.1.1,fun _ hx => Nat.lt_of_lt_of_le (in_support hx) (Nat.le_max_right ..),fun _ => ?_⟩
    have hf := full_eval he
    change e.eval (put s d v) = some (copyValue e (put s d v) d)
    rw [st.expr ok.1.2,he]
    simp only [copyValue,put,readSelf hd,← hf]
    cases v with
    | mk l u => cases u <;> simp [readHiSelf hd]
  refine ⟨hq.1, Nat.max_le.mpr ⟨hq.2.1,ok.2⟩, fun b hb => ?_⟩
  rcases hb with hb|hb
  · rcases mem_write hb with rfl|old
    · exact valid
    · exact expand (hq.2.2 _ (.inl old)) used
  · rcases mem_remember hb with rfl|old
    · exact valid
    · exact expand (hq.2.2 _ (.inr old)) used

def sx (k : UInt32) := UInt64.ofBitVec (k.toBitVec.signExtend 64)

/-- Prefer an immediate if the sign extension required by the ISA is exact. -/
def Scope.literal (g : Scope) (x : VReg) : Option UInt64 :=
  match (g.definition x).map Entry.e with
  | some (.lit _ k) => some k
  | _ => none

theorem literal_ok {x : VReg} {k : UInt64} (h : g.Holds s)
    (hit : g.literal x = some k) : rdReg s.regs x = k := by
  unfold Scope.literal at hit
  split at hit <;> try contradiction
  rename_i he
  obtain ⟨b,hb,hv⟩ := Option.map_eq_some_iff.mp he
  have v := def_ok h hb
  rw [hv] at v
  cases hit
  exact (congrArg Prod.fst (Option.some.inj v)).symm

def canonical : Expr → Expr
  | .bin op x y =>
    if x > y && (op == .add64 || op == .and64 || op == .or64 || op == .xor64 || op == .mul64)
    then .bin op y x else .bin op x y
  | .mux ty c x y => if x = y then .mov ty x else .mux ty c x y
  | e => e

theorem canonical_ok (s : ExecState) (e : Expr) : (canonical e).eval s = e.eval s := by
  unfold canonical
  split <;> try rfl
  · split <;> try rfl
    rename_i ok
    simp [or_assoc] at ok
    rcases ok.2 with rfl|rfl|rfl|rfl|rfl <;> simp [Expr.eval,evalAlu,UInt64.add_comm,
      UInt64.and_comm,UInt64.or_comm,UInt64.xor_comm,UInt64.mul_comm]
  · split <;> try rfl
    subst_vars
    simp [Expr.eval]

def propagate (g : Scope) : Expr → Expr
  | .bin op x y =>
    match g.literal y with
    | some k => if sx k.toUInt32 = k ∧ Backend.aluOpSupportsImm op then .imm op x k.toUInt32 else .bin op x y
    | none => .bin op x y
  | .mux ty c x y =>
    match g.literal c with
    | some k => .mov ty (if k != 0 then x else y)
    | none => .mux ty c x y
  | e => e

theorem propagate_ok (h : g.Holds s) (e : Expr) : (propagate g e).eval s = e.eval s := by
  unfold propagate
  split <;> try rfl
  · split <;> try rfl
    rename_i eq
    split <;> try rfl
    rename_i ext
    simp only [Expr.eval, literal_ok h eq]
    unfold sx at ext
    rw [ext.1]
  · split <;> try rfl
    rename_i eq
    simp only [Expr.eval,literal_ok h eq]


def count (k : UInt32) := ((sx k &&& 63) % 64).toNat

def associate (g : Scope) : Expr → Expr
  | .imm op x k =>
    match (g.definition x).map Entry.e with
    | some (.imm inner y j) =>
      if op = inner then
        match op with
        | .and64 => .imm .and64 y (j &&& k)
        | .add64 =>
          if sx (j+k) = sx j + sx k then .imm .add64 y (j+k) else .imm op x k
        | .shl64 | .lshr64 =>
          if count (j+k) = count j + count k then .imm op y (j+k) else .imm op x k
        | .ashr64 =>
          if (sx (j+k) &&& 63).toNat = (sx j &&& 63).toNat + (sx k &&& 63).toNat then
            .imm op y (j+k) else .imm op x k
        | _ => .imm op x k
      else .imm op x k
    | _ => .imm op x k
  | e => e

theorem associate_ok (h : g.Holds s) (e : Expr) :
    (associate g e).eval s = e.eval s := by
  unfold associate
  split <;> try rfl
  split <;> try rfl
  rename_i inner y j eq
  obtain ⟨b,hb,hv⟩ := Option.map_eq_some_iff.mp eq
  have v := def_ok h hb
  rw [hv] at v
  split <;> try rfl
  subst inner
  split <;> try rfl
  all_goals
    try split <;> try rfl
  all_goals
    simp only [Expr.eval,evalAlu,Option.map_some,Option.some.injEq,Prod.mk.injEq,copyValue] at v ⊢
    rw [← v.1]
    refine ⟨?_,trivial⟩
  · rw [UInt64.and_assoc]
    congr 1
    apply UInt64.eq_of_toBitVec_eq
    simp [BitVec.signExtend_and]
  · rw [UInt64.add_assoc]
    exact congrArg (_ + ·) (by assumption)
  all_goals
    rename_i eq
    try unfold sx at eq
    apply UInt64.eq_of_toBitVec_eq
    first
    | exact (congrArg (fun n : Nat => (rdReg s.regs y).toBitVec <<< n) eq).trans (BitVec.shiftLeft_add ..)
    | exact (congrArg (fun n : Nat => (rdReg s.regs y).toBitVec >>> n) eq).trans (BitVec.shiftRight_add ..)
    | exact (congrArg (rdReg s.regs y).toBitVec.sshiftRight eq).trans (BitVec.sshiftRight_add ..)

def simplify : Expr → Expr
  | .bin op x y =>
    if x = y then match op with
      | .sub64 | .xor64 => .imm .and64 x 0
      | .or64 | .and64 => .imm .add64 x 0
      | _ => .bin op x y
    else .bin op x y
  | .imm op x k =>
    match op, k with
    | .sub64,0 | .or64,0 | .xor64,0 | .mul64,1
    | .shl64,0 | .lshr64,0 | .ashr64,0 => .imm .add64 x 0
    | .mul64,0 => .imm .and64 x 0
    | .mul64,2 => .imm .shl64 x 1
    | _,_ => .imm op x k
  | e => e

theorem simplify_ok (s : ExecState) (e : Expr) : (simplify e).eval s = e.eval s := by
  have z : UInt64.ofBitVec ((0:UInt32).toBitVec.signExtend 64) = 0 := rfl
  have o : UInt64.ofBitVec ((1:UInt32).toBitVec.signExtend 64) = 1 := rfl
  have t : UInt64.ofBitVec ((2:UInt32).toBitVec.signExtend 64) = 2 := rfl
  unfold simplify
  split <;> try rfl
  · split <;> try rfl
    subst_vars
    split <;> try rfl
    all_goals simp [Expr.eval,evalAlu] <;> apply UInt64.eq_of_toBitVec_eq <;> simp
  split <;> try rfl
  all_goals
    simp only [Expr.eval,evalAlu,z,o,t,Option.map_some,Option.some.injEq,Prod.mk.injEq,and_true]
    first
    | solve | simp
    | apply UInt64.eq_of_toBitVec_eq; simp
  all_goals rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

/-- Scalar folds must preserve the old high word. Encode a folded word
relative to a known input when the delta fits a signed immediate. -/
def encode (x : VReg) (a k : UInt64) (fallback : Expr) : Expr :=
  if k = 0 then .imm .and64 x 0
  else if sx (k-a).toUInt32 = k-a then .imm .add64 x (k-a).toUInt32
  else fallback

theorem encode_ok {x : VReg} {a k : UInt64} (h : rdReg s.regs x = a)
    (he : e.eval s = some (k,none)) : (encode x a k e).eval s = e.eval s := by
  unfold encode
  rw [he]
  split
  · subst k
    simp only [Expr.eval,evalAlu,Option.map_some,Option.some.injEq,Prod.mk.injEq,and_true]
    apply UInt64.eq_of_toBitVec_eq
    change (rdReg s.regs x).toBitVec &&& 0#64 = 0#64
    simp
  split <;> try exact he
  rename_i ext
  unfold sx at ext
  simp only [Expr.eval,evalAlu,h,ext,UInt64.add_comm a, UInt64.sub_add_cancel,Option.map_some]

def foldConst (g : Scope) (e : Expr) : Expr :=
  match e with
  | .imm op x k =>
    match g.literal x with
    | some a =>
      match evalAlu op a (sx k) with
      | some v => encode x a v e
      | none => e
    | none => e
  | .bin op x y =>
    match g.literal x, g.literal y with
    | some a, some b =>
      match evalAlu op a b with
      | some v => encode x a v e
      | none => e
    | _,_ => e
  | .cmp cc w x y =>
    match g.literal x, g.literal y with
    | some a, some b => encode x a (evalCmp cc w a b) e
    | _,_ => e
  | _ => e

theorem fold_ok (h : g.Holds s) (e : Expr) : (foldConst g e).eval s = e.eval s := by
  unfold foldConst
  split <;> try rfl
  · split <;> try rfl
    rename_i ha
    split <;> try rfl
    rename_i ev
    apply encode_ok (literal_ok h ha)
    unfold sx at ev
    simp [Expr.eval,literal_ok h ha,ev]
  · split <;> try rfl
    rename_i ha hb
    split <;> try rfl
    rename_i ev
    apply encode_ok (literal_ok h ha)
    simp [Expr.eval,literal_ok h ha,literal_ok h hb,ev]
  · split <;> try rfl
    rename_i ha hb
    apply encode_ok (literal_ok h ha)
    simp [Expr.eval,literal_ok h ha,literal_ok h hb]


def children (g : Scope) (e : Expr) :=
  e.reads.filterMap fun x => (g.definition x).map Entry.id

structure Choice where
  sea : PureSea
  id : EId
  expr : Expr

/-- Propagate the first available register for a low-word operand. The
unmodified high words of two equal scalar expressions can differ. -/
def leader (g : Scope) (x : VReg) :=
  match g.definition x with
  | some b =>
    match g.lookup g.values b.id.toNat with
    | some a => if a.e = b.e ∧ a.call = g.calls then a.dst else x
    | none => x
  | none => x

theorem leader_ok (h : g.Holds s) (x : VReg) :
    rdReg s.regs (leader g x) = rdReg s.regs x := by
  unfold leader
  split <;> try rfl
  rename_i b hb
  split <;> try rfl
  rename_i a ha
  split <;> try rfl
  rename_i he
  have v := lookup_ok h (.inr rfl) ha
  rw [he.1,def_ok h hb] at v
  exact congrArg Prod.fst (Option.some.inj v.symm)

def renameLow (g : Scope) : Expr → Expr
  | .imm op x k => .imm op (leader g x) k
  | .bin op x y => .bin op (leader g x) (leader g y)
  | .cmp cc w x y => .cmp cc w (leader g x) (leader g y)
  | .mux ty c x y => .mux ty (leader g c) x y
  | e => e

theorem renameLow_ok (h : g.Holds s) (e : Expr) : (renameLow g e).eval s = e.eval s := by
  cases e <;> simp only [renameLow,Expr.eval,leader_ok h]

def rewrite (g : Scope) (e : Expr) :=
  simplify (associate g (foldConst g (propagate g (canonical (renameLow g e)))))

/-- Build the original and reduced enodes before joining them. The chosen
ID, including its pressure number, is the key used for elaboration. -/
def create (g : Scope) (sea : PureSea) (e : Expr) : Choice :=
  let raw := canonical e
  let (sea,a) := sea.intern (.pure raw (children g raw))
  let alt := rewrite g e
  if raw = alt then ⟨sea,a,raw⟩ else
    let (sea,b) := sea.intern (.pure alt (children g alt))
    let (sea,u) := sea.intern (.union a b)
    if (sea.info u).best == b then ⟨sea,b,alt⟩ else ⟨sea,a,raw⟩

theorem create_ok (h : g.Holds s) (sea : PureSea) (e : Expr) :
    (create g sea e).expr.eval s = e.eval s := by
  have hr : (rewrite g e).eval s = e.eval s := by
    rw [rewrite,simplify_ok,associate_ok h,fold_ok h,propagate_ok h,canonical_ok,renameLow_ok h]
  unfold create
  dsimp only
  split
  · exact canonical_ok s e
  · split
    · exact hr
    · exact canonical_ok s e

def cheap : Expr → Bool
  | .lit .. => true
  | .imm _ _ k => k < 4096
  | _ => false

def direct (d : VReg) : Expr → Assign
  | .imm .add64 x 0 => ⟨d,.imm .add64 x 0,.low x⟩
  | e => ⟨d,e,.compute⟩

def choose (g : Scope) (d : VReg) (e : Expr) (i : EId) : Assign :=
  match g.lookup g.values i.toNat with
  | none => direct d e
  | some b =>
    if b.e = e ∧ (b.call = g.calls ∨ cheap e = false) then
      if full e then ⟨d,.mov .i64 b.dst,.compute⟩ else ⟨d,e,.low b.dst⟩
    else direct d e

theorem direct_ok (s : ExecState) (ρ : Cache) (d : VReg) (e : Expr) :
    (direct d e).value ρ s = e.eval s := by
  unfold direct
  split <;> try rfl
  simp [Assign.value,Expr.eval,evalAlu]

theorem choose_ok (h : g.Holds s) (ρ : Cache) (d : VReg) (e : Expr) (i : EId) :
    (choose g d e i).value ρ s = e.eval s := by
  unfold choose
  split <;> try exact direct_ok ..
  rename_i b hit
  have hv := lookup_ok h (.inr rfl) hit
  split <;> try exact direct_ok ..
  rename_i ok
  rw [ok.1] at hv
  rw [hv]
  split <;> simp [Assign.value,Expr.eval,copyValue, *]

def reads (a : Assign) : List VReg :=
  match a.src with
  | .compute => a.expr.reads
  | .low x => [x]
  | .saved => []

def total (a : Assign) : Bool :=
  match a.src with
  | .compute => a.expr.safe
  | .low _ => true
  | .saved => false

theorem totalAlu_ok (op : AluOp) (h : totalAlu op) (a b : UInt64) :
    ∃ v, evalAlu op a b = some v := by
  cases op <;> first | contradiction | exact ⟨_,rfl⟩

theorem total_ok (a : Assign) (h : total a) (ρ : Cache) (s : ExecState) :
    ∃ v, a.value ρ s = some v := by
  rcases a with ⟨d,e,src⟩
  cases src <;> first | contradiction | exact ⟨_,rfl⟩ | skip
  cases e <;> first | contradiction | exact ⟨_,rfl⟩ | skip
  all_goals
    simp only [Assign.value,Expr.eval]
    rename_i op x y
    obtain ⟨v,hv⟩ := totalAlu_ok op h (rdReg s.regs x)
      (by first | exact rdReg s.regs y | exact sx y)
    try unfold sx at hv
    simp [hv]

/-- Two states which agree on the live banks. The remaining fields are
kept even when the continuation is a return to a caller. -/
structure Agree (s t : ExecState) (xs : List VReg) : Prop where
  other : {s with regs := t.regs, regsHi := t.regsHi} = t
  size : s.regs.size = t.regs.size
  hiSize : s.regsHi.size = t.regsHi.size
  lo : ∀ x ∈ xs, rdReg s.regs x = rdReg t.regs x
  hi : ∀ x ∈ xs, rdReg s.regsHi x = rdReg t.regsHi x

theorem Agree.weaken {xs ys : List VReg} (h : Agree s t xs) (sub : ∀ x ∈ ys, x ∈ xs) :
    Agree s t ys := ⟨h.other,h.size,h.hiSize,fun x hx => h.lo x (sub x hx),fun x hx => h.hi x (sub x hx)⟩

theorem Agree.value {xs : List VReg} (h : Agree s t xs) (ρ : Cache) (a : Assign)
    (sub : ∀ x ∈ reads a, x ∈ xs) : a.value ρ s = a.value ρ t := by
  rcases a with ⟨d,e,src⟩
  cases src with
  | saved => rfl
  | low x => simp only [Assign.value,h.lo x (sub x (.head _))]
  | compute =>
    have hm := congrArg ExecState.arenas h.other
    change s.arenas = t.arenas at hm
    cases e <;> simp [reads,Expr.reads] at sub <;> simp only [Assign.value,Expr.eval]
    case mov => rw [h.lo _ sub,h.hi _ sub]
    case imm => rw [h.lo _ sub]
    case bin | cmp => rw [h.lo _ sub.1,h.lo _ sub.2]
    case mux =>
      rw [h.lo _ sub.1]
      split <;> simp [h.lo _ sub.2.1,h.hi _ sub.2.1,h.lo _ sub.2.2,h.hi _ sub.2.2]
    case len => rw [hm]

theorem rd_eq {a b : Array UInt64} {x : VReg} (sz : a.size = b.size) (v : UInt64) :
    rdReg (wrReg a x v) x = rdReg (wrReg b x v) x := by
  by_cases hx : x.toNat < a.size
  · rw [readSelf hx,readSelf (sz ▸ hx)]
  · simp [wrReg,rdReg,hx,← sz]

def pad (n : Nat) (a : Array UInt64) :=
  if a.size < n then a ++ Array.replicate (n-a.size) 0 else a

theorem pad_size (n : Nat) (a : Array UInt64) : (pad n a).size = max n a.size := by
  unfold pad
  split <;> simp_all <;> omega

theorem Agree.putBoth {xs ys : List VReg} (h : Agree s t xs) (d : VReg) (v : Value)
    (sub : ∀ x ∈ ys, x ≠ d → x ∈ xs)
    (keep : d ∈ ys → v.2 = none → d ∈ xs) :
    Agree (put s d v) (put t d v) ys := by
  have hm := h.other
  have hp : (pad s.regs.size s.regsHi).size = (pad t.regs.size t.regsHi).size := by
    rw [pad_size,pad_size,h.size,h.hiSize]
  refine ⟨?_,by simp [put,wrReg_size,h.size],?_,?_,?_⟩
  · exact congrArg (fun u => {u with pc := u.pc+1, regs := (put t d v).regs, regsHi := (put t d v).regsHi}) hm
  · simp only [put]
    split
    · exact (wrReg_size ..).trans (hp.trans (wrReg_size _ d _).symm)
    · exact h.hiSize
  · intro x hx
    by_cases eq : x = d
    · subst x; exact rd_eq h.size _
    · exact (readOther _ _ eq).trans ((h.lo x (sub x hx eq)).trans (readOther _ _ eq).symm)
  · intro x hx
    simp only [put]
    split
    · by_cases eq : x = d
      · subst x; exact rd_eq hp _
      · rw [readHiOther _ _ _ eq,readHiOther _ _ _ eq,h.hi x (sub x hx eq)]
    · by_cases eq : x = d
      · subst x; exact h.hi _ (keep hx (by assumption))
      · exact h.hi x (sub x hx eq)


def Supports (r : SRegion) (xs : Option (List VReg)) : Prop :=
  ∀ ys, xs = some ys → ∀ (m : SinterModule) (ρ : Cache) (n : Nat) (s t : ExecState),
    Agree s t ys → evalRegion m ρ r n s = evalRegion m ρ r n t

structure Frag where
  code : SRegion
  live : Option (List VReg)
  support : Supports code live

def opaqueFrag (r : SRegion) : Frag := ⟨r,none,by intro xs h; contradiction⟩

def retFrag (ty : ValTy) (x tok : UInt16) : Frag :=
  ⟨.effect (.ret ty x tok),some [x],by
    rintro ys h m ρ n s t a
    cases h
    have lo := a.lo x (.head _)
    have hi := a.hi x (.head _)
    have eq := a.other
    cases s; cases t
    simp only [ExecState.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,_,_,rfl,rfl,rfl⟩ := eq
    cases n
    · rw [evalRegion]; rfl
    simp only [evalRegion,effectRun,suppliedStep,stepWith,continueStep,transfer,lo,hi]⟩

def unionLive (c : VReg) (a b : Option (List VReg)) :=
  a.bind fun xs => b.map fun ys => c :: xs ++ ys

def branchFrag (c : VReg) (a b : Frag) (os : Array VReg) : Frag :=
  ⟨.branch c a.code b.code os,unionLive c a.live b.live,by
    intro ys h m ρ n s t ag
    obtain ⟨u,hu,hh⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hh
    simp only [evalRegion,ag.lo c (by simp)]
    split
    · exact a.support _ hu _ _ _ _ _ (ag.weaken (by simp; grind))
    · exact b.support _ hv _ _ _ _ _ (ag.weaken (by simp; grind))⟩


def switchLive (c : VReg) (arms : Array Frag) (d : Frag) :=
  if arms.all (fun a => a.live.isSome) then
    d.live.map (fun ys => c :: ys ++ arms.toList.flatMap (fun a => a.live.getD []))
  else none

def switchFrag (c : VReg) (arms : Array Frag) (d : Frag) (os : Array VReg) : Frag :=
  ⟨.switch c (arms.map Frag.code) d.code os,switchLive c arms d,by
    intro ys h m ρ n s t ag
    unfold switchLive at h
    split at h <;> try contradiction
    rename_i all
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [evalRegion,Array.getElem?_map,ag.lo c (by simp)]
    cases eq : arms[(rdReg t.regs c).toNat]? with
    | none => exact d.support _ hv _ _ _ _ _ (ag.weaken (by simp; grind))
    | some a =>
      have mem := Array.mem_of_getElem? eq
      have ha : a.live.isSome := by
        rw [Array.all_eq_true] at all
        obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp mem
        rw [← he]; exact all i hi
      obtain ⟨xs,hx⟩ := Option.isSome_iff_exists.mp ha
      apply a.support _ hx _ _ _ _ _ (ag.weaken _)
      intro x hm
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a, Array.mem_toList_iff.mpr mem,by simpa [hx]⟩)⟩

/-- Parallel edge transfers read both banks before any writes. Treat all
arguments as roots, including surplus arguments in malformed input. -/
def BanksAgree (a b : Array UInt64) (xs : List VReg) :=
  a.size = b.size ∧ ∀ x ∈ xs, rdReg a x = rdReg b x

theorem bank_fold (xs : List VReg) (ps : List (VReg × UInt64))
    (a b : Array UInt64) (h : BanksAgree a b xs)
    (f : Array UInt64 → VReg → UInt64 → Array UInt64)
    (ok : ∀ a b, BanksAgree a b xs → ∀ x v, BanksAgree (f a x v) (f b x v) xs) :
    BanksAgree (ps.foldl (fun r p => f r p.1 p.2) a)
      (ps.foldl (fun r p => f r p.1 p.2) b) xs := by
  induction ps generalizing a b with
  | nil => exact h
  | cons p ps ih => exact ih _ _ (ok a b h p.1 p.2)

theorem edge_agree (e : Edge) (xs : List VReg)
    (h : Agree s t (e.args.toList ++ xs)) : Agree (e.bind s) (e.bind t) xs := by
  have sub (x) (hx : x ∈ xs) := List.mem_append_right e.args.toList hx
  have low : BanksAgree (e.bind s).regs (e.bind t).regs xs := by
    have eq : e.args.toList.map (rdReg s.regs) = e.args.toList.map (rdReg t.regs) :=
      List.map_congr_left (fun x hx => h.lo x (List.mem_append_left _ hx))
    simp only [Edge.bind,eq,bindParams]
    apply bank_fold xs _ s.regs t.regs ⟨h.size,fun x hx => h.lo x (sub x hx)⟩ wrReg
    intro a b hb d v
    refine ⟨by simp [wrReg_size,hb.1],fun x hx => ?_⟩
    by_cases he : x = d
    · subst x; exact rd_eq hb.1 _
    · rw [readOther _ _ he,readOther _ _ he,hb.2 x hx]
  have high : BanksAgree (e.bind s).regsHi (e.bind t).regsHi xs := by
    have eq : e.args.toList.map (rdReg s.regsHi) = e.args.toList.map (rdReg t.regsHi) :=
      List.map_congr_left (fun x hx => h.hi x (List.mem_append_left _ hx))
    simp only [Edge.bind,eq,bindParamsHi,h.size]
    apply bank_fold xs _ s.regsHi t.regsHi ⟨h.hiSize,fun x hx => h.hi x (sub x hx)⟩ (wrRegHi t.regs.size)
    intro a b hb d v
    have sz : (pad t.regs.size a).size = (pad t.regs.size b).size := by
      rw [pad_size,pad_size,hb.1]
    refine ⟨(wrReg_size ..).trans (sz.trans (wrReg_size _ d _).symm),fun x hx => ?_⟩
    by_cases he : x = d
    · subst x; exact rd_eq sz _
    · rw [readHiOther _ _ _ he,readHiOther _ _ _ he,hb.2 x hx]
  refine ⟨?_,low.1,high.1,low.2,high.2⟩
  exact congrArg (fun u => {u with blkId := e.target, pc := e.start, regs := (e.bind t).regs, regsHi := (e.bind t).regsHi}) h.other

def edgeFrag (e : Edge) (b : Frag) : Frag :=
  ⟨.seq (.step (.edge e)) b.code,b.live.map (e.args.toList ++ ·),by
    intro ys hit m ρ n s t h
    obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp hit
    cases n with
    | zero => simp [evalRegion,atomRun,thenRun]
    | succ n =>
      simp only [evalRegion,atomRun,thenRun]
      exact b.support _ hx _ _ _ _ _ (edge_agree e xs h)⟩


def effectLive (op : SinterSlot) (live : Option (List VReg)) :=
  match op with
  | .sliceLoad _ _ d _ i .. => live.map fun (xs : List VReg) => i :: xs.filter (· != d)
  | .sliceStore _ _ _ i x .. => live.map fun xs => i :: x :: xs
  | _ => none

def effectFrag (op : SinterSlot) (r : Frag) : Frag :=
  ⟨.seq (.effect op) r.code,effectLive op r.live,by
    intro ys h m ρ n s t a
    unfold effectLive at h
    split at h <;> try contradiction
    · rename_i w z d vid i tok disp
      obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      have same (v : Value) (hv : v.2 ≠ none) : Agree (put s d v) (put t d v) xs :=
        a.putBoth _ _ (fun x mem ne => by simp [mem,ne]) (fun _ eq => (hv eq).elim)
      have lo := a.lo i (.head _)
      have eq := a.other
      cases t; rcases s with ⟨fn,blk,pc,rs,hi,fs,ars,sn⟩
      simp only [ExecState.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,_,_,rfl,rfl,rfl⟩ := eq
      cases n <;> simp only [evalRegion,effectRun,suppliedStep,stepWith,lo]
      by_cases hf : fn.toNat < m.funcs.size
      · by_cases hb : blk.toNat < m.funcs[fn.toNat].blocks.size
        · by_cases hm : vid.toNat < ars.size
          · cases (w == .w128) <;> simp only [hf,hb,hm,Bool.false_eq_true,↓reduceDIte,↓reduceIte,
              continueStep,transfer,thenRun]
            all_goals apply r.support _ hx; exact same (_,some _) (by simp)
          · simp [hf,hb,hm]
        · simp [hf,hb]
      · simp [hf]
    · rename_i w out vid i x tok disp
      obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      have lo := a.lo i (.head _)
      have v := a.lo x (.tail _ (.head _))
      have u := a.hi x (.tail _ (.head _))
      have eq := a.other
      have sub := a.weaken (ys := xs) (fun _ hx => .tail _ (.tail _ hx))
      cases t; rcases s with ⟨fn,blk,pc,rs,hi,fs,ars,sn⟩
      simp only [ExecState.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,_,_,rfl,rfl,rfl⟩ := eq
      cases n <;> simp only [evalRegion,effectRun,suppliedStep,stepWith,lo,v,u]
      by_cases hf : fn.toNat < m.funcs.size
      · by_cases hb : blk.toNat < m.funcs[fn.toNat].blocks.size
        · by_cases hm : vid.toNat < ars.size
          · simp only [hf,hb,hm,↓reduceDIte,continueStep,transfer,Bool.false_eq_true,↓reduceIte,thenRun]
            apply r.support _ hx
            exact ⟨rfl,sub.size,sub.hiSize,sub.lo,sub.hi⟩
          · simp [hf,hb,hm]
        · simp [hf,hb]
      · simp [hf]⟩

def writesHi (a : Assign) : Bool :=
  match a.src with
  | .compute => full a.expr
  | _ => false

def demand (a : Assign) (xs : List VReg) :=
  reads a ++ (if writesHi a then xs.filter (· != a.dst) else xs)

theorem before_ok (a : Assign) (r : Frag) :
    Supports (.seq (.step (.set a)) r.code) (r.live.map (demand a)) := by
  intro ys hit m ρ n s t h
  obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases n with
  | zero => simp [evalRegion,atomRun,thenRun]
  | succ n =>
    have he := h.value ρ a (by simp [demand]; grind)
    simp only [evalRegion,atomRun,he]
    split
    · rename_i v hv
      apply r.support xs hx
      apply h.putBoth
      · intro x mem ne
        simp only [demand,List.mem_append]
        right; split <;> simp [mem,ne]
      · intro mem no
        have wh : writesHi a = false := by
          unfold writesHi
          split <;> try rfl
          rename_i eq
          simp only [Assign.value,eq] at hv
          rw [← full_eval hv,no]; rfl
        simp [demand,wh,mem]
    · have ar := congrArg ExecState.arenas h.other
      have sn := congrArg ExecState.snaps h.other
      simp only at ar sn
      simp only [thenRun,ar,sn]

def debit (a : Assign) : Assign :=
  if writesHi a then ⟨a.dst,.mov .i64 a.dst,.compute⟩
  else ⟨a.dst,.imm .add64 a.dst 0,.low a.dst⟩

theorem debit_ok (a : Assign) (r : Frag) (xs : List VReg) (hx : r.live = some xs)
    (dead : a.dst ∉ xs) (safe : total a) (m : SinterModule) (ρ : Cache) (n : Nat) (s : ExecState) :
    evalRegion m ρ (.seq (.step (.set (debit a))) r.code) n s =
    evalRegion m ρ (.seq (.step (.set a)) r.code) n s := by
  cases n with
  | zero => simp [evalRegion,atomRun,thenRun]
  | succ n =>
    obtain ⟨v,hv⟩ := total_ok a safe ρ s
    have wh : v.2.isSome = writesHi a := by
      rcases a with ⟨d,e,k⟩
      cases k <;> try contradiction
      · exact full_eval hv
      · cases hv; rfl
    have keep (u : Value) (hu : u.2.isSome = v.2.isSome) :
        Agree (put s a.dst u) (put s a.dst v) xs := by
      refine ⟨rfl,by simp [put,wrReg_size],?_,?_,?_⟩
      · simp only [put]
        cases eu : u.2 <;> cases ev : v.2 <;> simp [eu,ev] at hu
        all_goals first | rfl | exact (wrReg_size ..).trans (wrReg_size ..).symm
      · intro x mem
        have ne : x ≠ a.dst := by grind
        exact (readOther _ _ ne).trans (readOther _ _ ne).symm
      · intro x mem
        have ne : x ≠ a.dst := by grind
        exact ((stable_put _ _ _).hi x (free_write.mpr ne)).trans
          ((stable_put _ _ _).hi x (free_write.mpr ne)).symm
    simp only [evalRegion,atomRun,hv,debit]
    by_cases yes : writesHi a = true
    · rw [ite_eq_left yes]
      exact r.support _ hx _ _ _ _ _ (keep (rdReg s.regs a.dst,some (rdReg s.regsHi a.dst)) (wh.trans yes).symm)
    · rw [ite_eq_right yes]
      exact r.support _ hx _ _ _ _ _ (keep (rdReg s.regs a.dst,none) (by simp [wh,yes]))

def place (a : Assign) (r : Frag) :=
  match r.live with
  | some xs => if total a && !xs.contains a.dst then debit a else a
  | none => a

def prepend (a : Assign) (r : Frag) : Frag :=
  let b := place a r
  ⟨.seq (.step (.set b)) r.code,r.live.map (demand b),before_ok b r⟩

theorem prepend_ok (a : Assign) (r : Frag) (m : SinterModule) (ρ : Cache) (n : Nat) (s : ExecState) :
    evalRegion m ρ (prepend a r).code n s = evalRegion m ρ (.seq (.step (.set a)) r.code) n s := by
  simp only [prepend,place]
  split <;> try rfl
  rename_i xs hx
  split <;> try rfl
  rename_i ok
  simp at ok
  exact debit_ok a r xs hx ok.2 ok.1 m ρ n s


theorem write_comm (a : Array UInt64) (x y : VReg) (u v : UInt64) (ne : x ≠ y) :
    wrReg (wrReg a x u) y v = wrReg (wrReg a y v) x u := by
  have hn : x.toNat ≠ y.toNat := fun h => ne (UInt16.toNat_inj.mp h)
  by_cases hx : x.toNat < a.size <;> by_cases hy : y.toNat < a.size <;>
    simp [wrReg,hx,hy,Array.set!_eq_setIfInBounds,Array.setIfInBounds]
  apply Array.set_comm <;> first | exact hn | exact Ne.symm hn

theorem pad_again (n : Nat) (a : Array UInt64) (x : VReg) (u : UInt64) :
    pad n (wrReg (pad n a) x u) = wrReg (pad n a) x u := by
  rw [pad,wrReg_size,pad_size,ite_eq_right (Nat.not_lt_of_ge (Nat.le_max_left ..))]

theorem put_comm (s : ExecState) (x y : VReg) (u v : Value) (ne : x ≠ y) :
    put (put s x u) y v = put (put s y v) x u := by
  have eq (n : Nat) (a : Array UInt64) (x : VReg) (u : UInt64) :
      wrRegHi n a x u = wrReg (pad n a) x u := rfl
  simp only [put,wrReg_size,eq,write_comm _ x y _ _ ne]
  cases u.2 <;> cases v.2 <;> simp only [pad_again,write_comm _ x y _ _ ne]

theorem value_after (a : Assign) (d : VReg) (v : Value) (s : ExecState) (ρ : Cache)
    (ne : d ∉ reads a) : a.value ρ (put s d v) = a.value ρ s := by
  rcases a with ⟨x,e,src⟩
  cases src with
  | saved => rfl
  | low y =>
    exact congrArg (fun z => some (z,none)) (readOther _ _ (by simp [reads] at ne; exact Ne.symm ne))
  | compute =>
    apply (stable_put s d v).expr
    have h : e.reads.all (writes d).free := by
      simp only [List.all_eq_true,free_write]
      intro y mem eq
      exact ne (eq ▸ mem)
    simp only [Foot.keeps,h,Bool.true_and]
    cases e <;> rfl

def independent (a b : Assign) :=
  total a && total b && a.dst != b.dst &&
    !(reads a).contains b.dst && !(reads b).contains a.dst

def cons (a : Assign) (r : SRegion) := SRegion.seq (.step (.set a)) r

theorem commute (a b : Assign) (r : SRegion) (ok : independent a b)
    (m : SinterModule) (ρ : Cache) (n : Nat) (s : ExecState) :
    evalRegion m ρ (cons a (cons b r)) n s = evalRegion m ρ (cons b (cons a r)) n s := by
  simp [independent] at ok
  obtain ⟨⟨⟨⟨ha,hb⟩,ne⟩,ab⟩,ba⟩ := ok
  obtain ⟨u,hu⟩ := total_ok a ha ρ s
  obtain ⟨v,hv⟩ := total_ok b hb ρ s
  cases n with
  | zero => simp [cons,evalRegion,atomRun,thenRun]
  | succ n =>
    cases n <;> simp [cons,evalRegion,atomRun,thenRun,hu,hv,
      value_after a b.dst _ s ρ ab,value_after b a.dst _ s ρ ba,put_comm s _ _ _ _ ne]

/-- Insert an earlier instruction as late as its priority and dependencies
permit. The ranks run in parallel with the contiguous pure prefix. -/
def sink (a : Assign) (p : Nat) : List Nat → SRegion → List Nat × SRegion
  | q::qs, .seq (.step (.set b)) r =>
    if p < q && independent a b then
      let (ps,out) := sink a p qs r
      (q::ps,cons b out)
    else (p::q::qs,cons a (cons b r))
  | qs,r => (p::qs,cons a r)

theorem sink_ok (a : Assign) (p : Nat) (ps : List Nat) (r : SRegion)
    (m : SinterModule) (ρ : Cache) (n : Nat) (s : ExecState) :
    evalRegion m ρ (sink a p ps r).2 n s = evalRegion m ρ (cons a r) n s := by
  induction ps,r using sink.induct a p generalizing n s with
  | case1 q qs b r h _ _ _ ih =>
    simp only [sink,h,↓reduceIte]
    change _ = evalRegion m ρ (cons a (cons b r)) n s
    rw [commute a b r (Bool.and_eq_true_iff.mp h).2]
    simp only [cons,evalRegion]
    apply RegionPass.bind_congr
    intro k t _
    simpa only [cons,evalRegion] using ih k t
  | case2 q qs b r h => simp only [sink,h]; rfl
  | case3 => rw [sink] <;> first | rfl | assumption

structure Output where
  graph : PureSea
  /-- Scope before any pending clobber. Consumers use `next`. -/
  base : Scope
  pending : Option SRegion := none
  frag : Frag
  requests : List Expr := []
  ranks : List Nat := []
  priority : Nat := 0
  wishes : List (VReg × Nat) := []
  ranksByReg : Std.TreeMap Nat Nat := {}

/-- Opaque regions invalidate every register in their footprint. Consumers
    that use only the optimized fragment or requests need neither that
    traversal nor the invalidated register map. Keep the original region
    until a successor actually asks for its scope. -/
@[inline] def Output.next (o : Output) : Scope :=
  match o.pending with
  | none => o.base
  | some r => o.base.clobber (footprint r)

def pack (g : Scope) (sea : PureSea) (r : SRegion) : Output :=
  {graph := sea, base := g, pending := some r, frag := opaqueFrag r}

def request (allow : Expr → Bool) (a : Assign) : Assign × List Expr :=
  match a.src with
  | .compute =>
    if allow a.expr && a.expr.safe then ({a with src := .saved},[a.expr])
    else (a,[])
  | _ => (a,[])

/-- An invariant is available through the preheader even when the
local instruction could be implemented as a low-register copy. -/
private def candidate (g : Scope) (allow : Expr → Bool) (d : VReg) (x : Choice) : Assign :=
  if allow x.expr then ⟨d,x.expr,.compute⟩ else choose g d x.expr x.id

def one (g : Scope) (sea : PureSea) (allow : Expr → Bool) (d : VReg) (e : Expr) : Output :=
  if e.safe then
    let x := create g sea e
    let a := candidate g allow d x
    let (b,es) := request allow a
    let wishes := (reads b).map fun r =>
      (r,((g.definition r).map fun en => (x.sea.info en.id).pressure).getD 1)
    { graph := x.sea, base := g.record d x.expr x.id, frag := opaqueFrag (.step (.set b))
      requests := es, priority := (x.sea.info x.id).pressure, wishes }
  else pack g sea (scalar d e)

def sorted (a : Assign) (p : Nat) (r : Output) : List Nat × Frag :=
  let f := prepend a r.frag
  let b := place a r.frag
  let result := sink b p r.ranks r.frag.code
  (result.1,⟨result.2,f.live,by
    intro xs hx m ρ n s t h
    unfold result
    rw [sink_ok,sink_ok]
    exact f.support xs hx m ρ n s t h⟩)

/-- A parent passes its rank to its children, breaking ties by their own
pressure. Store only pending requests, even for high register numbers. -/
def want (t : Std.TreeMap Nat Nat) (x : VReg) (p : Nat) := t.insert x.toNat p

def append (a b : Output) : Output :=
  match a.frag.code with
  | .step (.set x) =>
    let p := max a.priority (b.ranksByReg[x.dst.toNat]?.getD 0)
    let result := sorted x p b
    let rest := b.ranksByReg.erase x.dst.toNat
    let wants := a.wishes.foldl (fun t (r,n) => want t r (n+p)) rest
    {graph := b.graph, base := b.base, pending := b.pending, frag := result.2
     requests := a.requests ++ b.requests, ranks := result.1, ranksByReg := wants}
  | .step (.edge e) =>
    {graph := b.graph, base := b.base, pending := b.pending, frag := edgeFrag e b.frag, requests := a.requests ++ b.requests}
  | .effect op =>
    {graph := b.graph, base := b.base, pending := b.pending, frag := effectFrag op b.frag, requests := a.requests ++ b.requests}
  | _ => {graph := b.graph, base := b.base, pending := b.pending, frag := opaqueFrag (.seq a.frag.code b.frag.code)
          requests := a.requests ++ b.requests}

theorem append_ok (a b : Output) (m : SinterModule) (ρ : Cache) (n : Nat) (s : ExecState) :
    evalRegion m ρ (append a b).frag.code n s =
      thenRun (evalRegion m ρ a.frag.code n s) (evalRegion m ρ b.frag.code) := by
  unfold append
  split
  · rename_i x he
    rw [he]
    simp only [sorted,sink_ok]
    exact (prepend_ok x b.frag m ρ n s).trans (by simp only [evalRegion])
  · rename_i e he; simp only [he,edgeFrag,evalRegion]
  · rename_i op he; simp only [he,effectFrag,evalRegion]
  · simp only [opaqueFrag,evalRegion]


abbrev Permit := Expr → Bool
def off : Permit := fun _ => false

def loopPermit (b : SRegion) : Permit :=
  if RegionLICM.independent b then (footprint b).keeps else off


/-! ## Dependent invariant chains

A lexical cache entry can name only a single Expr. For an invariant
prefix we can also bind actual registers before the loop. Rotate the
fuel debits to the back edge, preserving short exits and the PC.
The accumulating continuation contains only conditional self-copies. -/

def Decreases (f : Run) := (∀ s, f 0 s = none) ∧
  ∀ {s t n k}, f n s = some (k,.next t) → k ≤ n

theorem dec_bind {x : Result} {f : Run} {n k : Nat} {t : ExecState}
    (left : ∀ {j u}, x = some (j,.next u) → j ≤ n)
    (right : ∀ {j u}, f j u = some (k,.next t) → k ≤ j)
    (run : thenRun x f = some (k,.next t)) : k ≤ n := by
  unfold thenRun at run
  split at run
  next h => exact Nat.le_trans (right run) (left rfl)
  next hn => exact (hn _ _ run).elim

theorem dec_atom (ρ : Cache) (a : Atom) : Decreases (atomRun ρ a) := by
  refine ⟨fun _ => rfl,?_⟩
  intro s t n k run
  cases n <;> cases a <;> simp only [atomRun] at run <;> try contradiction
  · split at run <;> cases run; omega
  · cases run; omega

theorem dec_seq {a b : Run} (ha : Decreases a) (hb : Decreases b) :
    Decreases (fun n s => thenRun (a n s) b) :=
  ⟨by simp [ha.1,thenRun],fun h => dec_bind ha.2 hb.2 h⟩

theorem dec_region (m : SinterModule) (ρ : Cache) (r : SRegion) :
    Decreases (evalRegion m ρ r) := by
  induction ρ,r using evalRegion.induct <;> rw [evalRegion]
  case case1 => exact dec_atom ..
  case case2 ρ op =>
    refine ⟨fun _ => rfl,?_⟩
    intro s t n k run
    cases n <;> simp only [effectRun] at run <;> try contradiction
    split at run <;> try contradiction
    next u eq =>
      unfold continueStep at run
      split at run
      next ty d out id off cnt tok =>
        have stack : u.frames = [] ++ frame s d :: s.frames := call_frame eq
        exact Nat.le_succ_of_le (Nat.le_of_lt (call_exit stack run).1)
      split at run
      · obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp run; cases he; omega
      · cases run; omega
    next o hn => cases run; exact (o _ rfl).elim
  case case3 ρ c =>
    induction c with
    | atom => exact dec_atom ..
    | append _ _ ha hb => exact dec_seq ha hb
    | select _ _ _ ha hb =>
      constructor
      · intro s; rw [Linear.run_select]; split <;> simp [ha.1,hb.1]
      · intro s t n k run; rw [Linear.run_select] at run
        split at run <;> first | exact ha.2 run | exact hb.2 run
  case case4 ρ a b ia ib => exact dec_seq ia ib
  case case5 ρ c a b os ia ib =>
    constructor
    · intro s; simp [ia.1,ib.1]
    · intro s t n k h; dsimp only at h; split at h <;> first | exact ia.2 h | exact ib.2 h
  case case6 ρ i xs d os ix id =>
    have all (j : Nat) :
        Decreases (((xs.map (evalRegion m ρ))[j]?).getD (evalRegion m ρ d)) := by
      rw [Array.getElem?_map]
      cases he : xs[j]?
      · exact id
      · exact ix _ (Array.mem_of_getElem? he)
    exact ⟨fun _ => (all _).1 _,fun h => (all _).2 h⟩
  case case7 ρ l a b ia ib =>
    refine ⟨by simp [ia.1,thenRun],?_⟩
    intro s t n k h
    refine dec_bind ia.2 ?_ h
    intro j u eq
    split at eq
    · exact ib.2 eq
    · cases eq; omega
  case case8 ρ l ps is b os ih =>
    refine ⟨fun _ => rfl,?_⟩
    suffices ∀ i, ∀ {s t n k}, iterate l (evalRegion m ρ b) i n s = some (k,.next t) → k ≤ n
      from fun {_ _ _ _} h => this _ h
    intro i
    induction i with
    | zero => simp [iterate]
    | succ i ii =>
      intro s t n k h
      rw [iterate] at h
      refine dec_bind ih.2 ?_ h
      intro j u eq
      split at eq
      · exact ii eq
      · cases eq; omega
  case case9 ρ e b ih => exact ⟨fun s => (ih s).1 s,fun {s _ _ _} run => (ih s).2 run⟩
  case case10 =>
    refine ⟨fun _ => rfl,?_⟩
    intro s t n k run
    obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp run; cases he; omega

  case case11 =>
    refine ⟨by simp [Counted.run, Counted.cost],?_⟩
    intro s t n k run
    unfold Counted.run at run
    split at run <;> cases run
    exact Nat.sub_le ..
  case case12 =>
    refine ⟨fun _ => rfl,?_⟩
    intro s t n k run
    unfold Packed.Pair.run at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    split at run <;> cases run
    omega

def neutral : Assign := ⟨0,.imm .add64 0 0,.low 0⟩

theorem self_write (r : Array UInt64) (x : VReg) : wrReg r x (rdReg r x) = r := by
  unfold wrReg
  split
  next h => simp [rdReg,h,Array.set!_eq_setIfInBounds,Array.setIfInBounds]
  · rfl

def rotateTail (l : UInt16) (k : SRegion → SRegion) (r : SRegion) :=
  SRegion.join l (k r) (.step (.set neutral))

structure TailOK (m : SinterModule) (ρ : Cache) (k : SRegion → SRegion) : Prop where
  stable : ∀ {r n s j t}, evalRegion m ρ (k r) n s = some (j,.next t) → Stable (footprint r) s t
  consEq : ∀ a r, evalRegion m ρ (k (cons a r)) = evalRegion m ρ (cons a (k r))

theorem rotate_tail_ok {m : SinterModule} {ρ : Cache} {k : SRegion → SRegion}
    (hk : TailOK m ρ k) (l : UInt16) : TailOK m ρ (rotateTail l k) := by
  constructor
  · intro r n s j t run
    simp only [rotateTail,evalRegion,thenRun] at run
    split at run
    next u v h =>
      have st := hk.stable h
      split at run
      · cases u <;> simp [neutral,atomRun,Assign.value,put,self_write] at run
        obtain ⟨rfl,rfl⟩ := run
        exact ⟨st.size,st.lo,st.hi,st.mem⟩
      · cases run; exact st
    next hn => exact (hn _ _ run).elim
  · intro a r
    funext n s
    simp only [rotateTail,evalRegion,hk.consEq]
    simp only [cons,evalRegion]
    cases n <;> cases he : a.value ρ s <;> simp only [atomRun,he,thenRun]

def movable (es : List Expr) (a : Assign) (r : SRegion) :=
  a.expr.numbered && a.expr.safe && (writes a.dst).keeps a.expr &&
    (footprint r).keeps a.expr && (footprint r).free a.dst &&
    match a.src with
    | .compute => true
    | .saved => es.contains a.expr
    | .low _ => false

def rotate (l : UInt16) (ps is os : Array VReg) (es : List Expr)
    (k : SRegion → SRegion) : SRegion → SRegion
  | .seq (.step (.set a)) r =>
    if movable es a r then cons a (rotate l ps is os es (rotateTail l k) r)
    else .loop l ps is (k (cons a r)) os
  | r => .loop l ps is (k r) os


theorem then_assoc (x : Result) (f g : Run) :
    thenRun (thenRun x f) g = thenRun x (fun n s => thenRun (f n s) g) := by
  match x with
  | none => rfl
  | some (_,o) => cases o <;> rfl

theorem repeated {a : Assign} {es : List Expr} {r : SRegion} {ρ : Cache}
    (good : movable es a r) (shape : ∀ e ∈ es, ∃ u, ρ e = e.eval u)
    {v : Value} (hv : a.value ρ s = some v)
    (st : Stable (footprint r) (put s a.dst v) t) :
    (∀ n, atomRun ρ (.set neutral) n t = atomRun ρ (.set a) n t) := by
  simp only [movable,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨⟨num,sa⟩,ke⟩,kr⟩,free⟩,src⟩ := good
  have both : a.value ρ t = some v ∧ v.2 = none := by
    cases hs : a.src with
    | low => simp [hs] at src
    | compute =>
      simp only [Assign.value,hs] at hv ⊢
      rw [st.expr kr,(stable_put ..).expr ke]
      exact ⟨hv,low_only num hv⟩
    | saved =>
      obtain ⟨u,hu⟩ := shape a.expr (by simpa [hs] using src)
      simp only [Assign.value,hs,hu] at hv ⊢
      exact ⟨hv,low_only num hv⟩
  have eq : wrReg t.regs a.dst v.1 = t.regs := by
    by_cases hd : a.dst.toNat < s.regs.size
    · have lo : rdReg t.regs a.dst = v.1 := (st.lo _ free).trans (readSelf hd _)
      exact lo ▸ self_write t.regs a.dst
    · have nt : ¬a.dst.toNat < t.regs.size := by simpa [st.size,put,wrReg_size] using hd
      simp [wrReg,nt]
  intro n
  cases n <;> simp only [atomRun,both.1]
  simp [neutral,Assign.value,put,self_write,eq,both.2]

theorem rotate_one {m : SinterModule} {ρ : Cache} {k : SRegion → SRegion}
    {a : Assign} {es : List Expr} {r : SRegion} (hk : TailOK m ρ k)
    (good : movable es a r) (shape : ∀ e ∈ es, ∃ u, ρ e = e.eval u)
    (l : UInt16) (ps is os : Array VReg) :
    evalRegion m ρ (cons a (.loop l ps is (rotateTail l k r) os)) =
    evalRegion m ρ (.loop l ps is (k (cons a r)) os) := by
  let body := evalRegion m ρ (k r)
  let back := evalRegion m ρ (rotateTail l k r)
  let orig := evalRegion m ρ (cons a (k r))
  have B := dec_region m ρ (k r)
  have aux (j : Nat) : ∀ n s, n ≤ j →
      thenRun (atomRun ρ (.set a) (n+1) s) (iterate l back j) =
      iterate l orig (j+1) (n+1) s := by
    induction j with
    | zero =>
      intro n s le
      have hn : n = 0 := by omega
      subst n
      cases he : a.value ρ s <;>
        simp only [orig,cons,evalRegion,atomRun,he,thenRun,iterate,B.1]
    | succ j ij =>
      intro n s le
      rw [iterate.eq_2 l orig]
      cases hv : a.value ρ s with
      | none => simp only [orig,cons,evalRegion,atomRun,hv,thenRun]
      | some v =>
        have ha : atomRun ρ (.set a) (n+1) s = some (n,.next (put s a.dst v)) := by
          simp [atomRun,hv]
        have ho : orig (n+1) s = body n (put s a.dst v) := by
          simp only [orig,body,cons,evalRegion,ha]; rfl
        simp only [ho,ha]
        change iterate l back (j+1) n (put s a.dst v) = _
        have hb : back n (put s a.dst v) =
            thenRun (body n (put s a.dst v)) (fun f u =>
              if u.blkId == l then atomRun ρ (.set neutral) f u else some (f,.next u)) := by
          simp only [back,body,rotateTail,evalRegion]
        rw [iterate.eq_2 l back]
        simp only [hb,then_assoc]
        apply RegionPass.bind_congr
        intro f u hu
        by_cases hit : u.blkId == l
        · simp only [hit,↓reduceIte,repeated good shape hv (hk.stable hu)]
          cases f with
          | zero =>
            rw [iterate.eq_2 l orig]
            simp [orig,cons,evalRegion,atomRun,thenRun]
          | succ f =>
            have := B.2 hu
            cases he : a.value ρ u with
            | none =>
              rw [iterate.eq_2 l orig]
              simp [orig,cons,evalRegion,atomRun,he,thenRun]
            | some val =>
              have ht := ij f u (by omega)
              simp only [atomRun,he,thenRun] at ht ⊢
              rw [ite_eq_left (show (put u a.dst val).blkId == l from hit)]
              exact ht
        · simp [hit,thenRun]
  funext n s
  simp only [evalRegion,hk.consEq]
  cases n with
  | zero => simp [cons,evalRegion,atomRun,thenRun,iterate]
  | succ n =>
    simp only [cons,evalRegion]
    cases he : a.value ρ s <;> simpa only [orig,back,cons,evalRegion,atomRun,he,thenRun] using aux n n s (Nat.le_refl _)


theorem rotate_ok (m : SinterModule) (ρ : Cache) (l : UInt16) (ps is os : Array VReg)
    (es : List Expr) (shape : ∀ e ∈ es, ∃ u, ρ e = e.eval u)
    (k : SRegion → SRegion) (r : SRegion) (hk : TailOK m ρ k) :
    evalRegion m ρ (rotate l ps is os es k r) = evalRegion m ρ (.loop l ps is (k r) os) := by
  induction k,r using rotate.induct l es with
  | case1 k a r good ih =>
    rw [rotate,ite_eq_left good]
    refine Eq.trans ?_ (rotate_one hk good shape l ps is os)
    funext n s
    simp only [cons,evalRegion,ih (rotate_tail_ok hk l)]
  | case2 k a r no => rw [rotate,ite_eq_right no]; rfl
  | case3 => rw [rotate] <;> first | rfl | assumption


/-- Request a loop binding from the outermost available preheader.
An unmodified outer cache is also a valid source of a nested binding. -/
def locals (outer : Permit) (es : List Expr) := es.filter (fun e => !outer e)

def bindLoop (l : UInt16) (ps is os : Array VReg) (es : List Expr) (body : SRegion) :=
  match body with
  | .seq (.step (.set _)) (.seq (.step (.set _)) _) => rotate l ps is os es id body
  | _ => .loop l ps is body os

theorem bindLoop_ok (m : SinterModule) (ρ : Cache) (l : UInt16) (ps is os : Array VReg)
    (es : List Expr) (shape : ∀ e ∈ es, ∃ u, ρ e = e.eval u) (body : SRegion) :
    evalRegion m ρ (bindLoop l ps is os es body) = evalRegion m ρ (.loop l ps is body os) := by
  unfold bindLoop
  split
  · exact rotate_ok _ _ _ _ _ _ _ shape id _ ⟨fun run => stable run,fun _ _ => rfl⟩
  · rfl

/-- The output of a dead source slot has no consumers. In particular a
tentative loop binding must disappear as well. Its fuel debit remains. -/
def unused (a : SRegion) (f : Frag) : Bool :=
  match a,f.live with
  | .step (.set ⟨d,e,.compute⟩),some xs => e.safe && !xs.contains d
  | _,_ => false

def assemble (a : SRegion) (x y : Output) : Output :=
  if unused a y.frag then
    append {x with frag := opaqueFrag a,requests := [],wishes := []} y
  else append x y

/-- The backward pass uses the fragment and its requests, never the
forward tables. Release those references before descending so the next
instruction can update the growing arrays in place. -/
@[noinline] private def backward (x : Output) : Output :=
  {x with graph := emptySea, base := initial 0, pending := none}

private theorem assemble_backward (a : SRegion) (x y : Output) :
    assemble a (backward x) y = assemble a x y := by
  unfold assemble
  split <;> simp only [backward, append]

def walk (g : Scope) (sea : PureSea) (allow : Permit) : SRegion → Output
  | .step (.set ⟨d,e,.compute⟩) => one g sea allow d e
  | .effect (.ret ty x tok) =>
    {pack g sea (.effect (.ret ty x tok)) with frag := retFrag ty x tok}
  | .seq a b =>
    let x := walk g sea allow a
    let saved := backward x
    let y := walk x.next x.graph allow b
    assemble a saved y
  | .branch c a b os =>
    let x := walk g sea allow a
    let y := walk g x.graph allow b
    {pack g y.graph (.branch c a b os) with
      frag := branchFrag c x.frag y.frag os, requests := x.requests ++ y.requests}
  | .join l a b =>
    let x := walk g sea allow a
    let y := walk x.next x.graph allow b
    {pack g y.graph (.join l a b) with
      frag := opaqueFrag (.join l x.frag.code y.frag.code)
      requests := x.requests ++ y.requests}
  | .switch c arms d os =>
    let xs := arms.map fun a => walk g sea allow a
    let y := walk g sea allow d
    {pack g y.graph (.switch c arms d os) with
      frag := switchFrag c (xs.map Output.frag) y.frag os
      requests := (xs.toList.flatMap Output.requests) ++ y.requests}
  | .loop l ps is b os =>
    -- Keep both traversals outside the predicate. Arity expansion of
    -- loopPermit otherwise rebuilds the entire loop footprint per request.
    let writes := footprint b
    let permit : Permit := if RegionLICM.independent b then writes.keeps else off
    let x := walk (g.clobber writes) sea permit b
    let es := (x.requests.filter permit).eraseDups
    {pack g x.graph (.loop l ps is b os) with
      frag := opaqueFrag (RegionLICM.preheader (locals allow es) (bindLoop l ps is os es x.frag.code))
      requests := es.filter allow}
  | .letVal e b =>
    let x := walk g sea off b
    {pack g x.graph (.letVal e b) with frag := opaqueFrag (.letVal e x.frag.code)}
  | r => pack g sea r
termination_by r => sizeOf r

def Covers (allow : Permit) (w : Foot) := ∀ e, allow e → w.keeps e
def Ready (allow : Permit) (ρ : Cache) (s : ExecState) (xs : List Expr) :=
  ∀ e ∈ xs, allow e → ρ e = e.eval s

theorem covers_union {p : Permit} {a b : Foot} (h : Covers p (a.union b)) :
    Covers p a ∧ Covers p b := by
  have both (e : Expr) (ok : p e) : a.keeps e ∧ b.keeps e := by
    have he := h e ok
    simp only [Foot.keeps,Bool.and_eq_true,List.all_eq_true,free_union] at he ⊢
    cases e <;> simp [Foot.union] at he ⊢ <;> grind
  exact ⟨fun e ok => (both e ok).1,fun e ok => (both e ok).2⟩

theorem covers_fold {p : Permit} {a : Foot} {xs : List Foot}
    (h : Covers p (xs.foldr Foot.union a)) : Covers p a ∧ ∀ w ∈ xs, Covers p w := by
  induction xs with
  | nil => exact ⟨h,by simp⟩
  | cons x xs ih =>
    obtain ⟨l,r⟩ := covers_union h
    obtain ⟨d,all⟩ := ih r
    exact ⟨d, fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ l) (all w)⟩

theorem append_req (a b : Output) : (append a b).requests = a.requests ++ b.requests := by
  unfold append; split <;> rfl

theorem append_next (a b : Output) : (append a b).next = b.next := by
  unfold append; split <;> rfl

theorem request_ok (p : Permit) (a : Assign) (ρ : Cache) (s : ExecState)
    (h : Ready p ρ s (request p a).2) :
    (request p a).1.value ρ s = a.value ρ s := by
  unfold request at *
  split <;> try rfl
  rename_i eq
  split <;> try rfl
  rename_i ha
  simp only [Assign.value,eq]
  simp only [eq,ha,↓reduceIte] at h
  exact h a.expr (.head _) (Bool.and_eq_true_iff.mp ha).1

def Correct (g : Scope) (p : Permit) (r : SRegion) (o : Output) :=
  ∀ (m : SinterModule) (ρ : Cache) (s : ExecState) (n : Nat), g.Holds s →
    Covers p (footprint r) → Ready p ρ s o.requests →
    evalRegion m ρ o.frag.code n s = evalRegion m ρ r n s ∧
    ∀ {k t}, evalRegion m ρ r n s = some (k,.next t) → o.next.Holds t

theorem pack_ok (g : Scope) (p : Permit) (sea : PureSea) (r : SRegion) :
    Correct g p r (pack g sea r) :=
  fun _ _ _ _ hg _ _ => ⟨rfl,fun run => clobber_ok hg (stable run)⟩

theorem one_ok (g : Scope) (p : Permit) (sea : PureSea) (d : VReg) (e : Expr) :
    Correct g p (scalar d e) (one g sea p d e) := by
  unfold one
  split
  case isFalse => exact pack_ok g p sea _
  rename_i safe
  intro m ρ s n h _ rd
  let x := create g sea e
  let a := candidate g p d x
  let b := (request p a).1
  have pick : a.value ρ s = x.expr.eval s := by
    unfold a candidate
    split
    · rfl
    · exact choose_ok h ρ d x.expr x.id
  have eq : b.value ρ s = e.eval s :=
    (request_ok p a ρ s rd).trans (pick.trans (create_ok h sea e))
  have dst : b.dst = d := by
    have hr (a : Assign) : (request p a).1.dst = a.dst := by
      unfold request; split <;> first | rfl | split <;> rfl
    unfold b a
    rw [hr]
    unfold candidate
    split
    · rfl
    unfold choose
    have hd : (direct d x.expr).dst = d := by unfold direct; split <;> rfl
    split <;> try exact hd
    split <;> try exact hd
    split <;> rfl
  obtain ⟨v,hv⟩ := total_ok ⟨d,e,.compute⟩ safe ρ s
  change e.eval s = some v at hv
  change evalRegion m ρ (.step (.set b)) n s = _ ∧ _
  constructor
  · cases n <;> simp only [scalar,evalRegion,atomRun,eq,dst,hv]
    simp [Assign.value,hv]
  · intro k t run
    cases n <;> simp [scalar,evalRegion,atomRun,Assign.value,hv] at run
    obtain ⟨rfl,rfl⟩ := run
    exact record_ok (d := d) h ((create_ok h sea e).trans hv) x.id

def pushAll (ρ : Cache) (s : ExecState) (es : List Expr) :=
  es.foldl (fun σ e => σ.push e s) ρ

theorem pre_eval (m : SinterModule) (ρ : Cache) (n : Nat) (s : ExecState)
    (es : List Expr) (r : SRegion) :
    evalRegion m ρ (RegionLICM.preheader es r) n s = evalRegion m (pushAll ρ s es) r n s := by
  induction es generalizing ρ with
  | nil => rfl
  | cons e xs ih =>
    change evalRegion m ρ (.letVal e (RegionLICM.preheader xs r)) n s = _
    rw [evalRegion]; exact ih _

theorem pushed (ρ : Cache) (s : ExecState) (es : List Expr) (e : Expr) :
    pushAll ρ s es e = if e ∈ es then e.eval s else ρ e := by
  induction es generalizing ρ with
  | nil => simp [pushAll]
  | cons x xs ih =>
    change pushAll (ρ.push x s) s xs e = _
    rw [ih]
    simp only [List.mem_cons,Cache.push]
    split <;> split <;> grind

theorem loop_ok {g : Scope} {b : SRegion} {o : Output}
    (ih : Correct (g.clobber (footprint b)) (loopPermit b) b o)
    (m : SinterModule) (ρ : Cache) (n : Nat) (s : ExecState) (h : g.Holds s)
    (l : UInt16) (ps is os : Array VReg) (outer : Permit)
    (up : Ready outer ρ s ((o.requests.filter (loopPermit b)).eraseDups.filter outer)) :
    evalRegion m ρ (RegionLICM.preheader (locals outer (o.requests.filter (loopPermit b)).eraseDups)
      (bindLoop l ps is os (o.requests.filter (loopPermit b)).eraseDups o.frag.code)) n s = evalRegion m ρ (.loop l ps is b os) n s := by
  let p := loopPermit b
  let es := (o.requests.filter p).eraseDups
  let σ := pushAll ρ s (locals outer es)
  have cov : Covers p (footprint b) := by
    unfold p loopPermit; split
    · exact fun _ he => he
    · intro e he; contradiction
  have same : evalRegion m σ b = evalRegion m ρ b := by
    by_cases ind : RegionLICM.independent b
    · exact RegionLICM.independent_ok _ _ _ _ ind
    · have emp : es = [] := by
        have no : o.requests.filter off = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ => by simp [off]
        simp [es,p,loopPermit,ind,no]
      unfold σ; rw [emp]; rfl
  have shape : ∀ e ∈ es, ∃ u, σ e = e.eval u := fun e he =>
    ⟨s,by
      unfold σ; rw [pushed]
      split
      · rfl
      · rename_i miss
        have hit : outer e = true := by simpa [locals,he] using miss
        exact up e (List.mem_filter.mpr ⟨he,hit⟩) hit⟩
  rw [pre_eval]
  change evalRegion m σ (bindLoop l ps is os es o.frag.code) n s = _
  rw [bindLoop_ok m σ l ps is os es shape,evalRegion,evalRegion]
  suffices ∀ j k t, Stable (footprint b) s t →
      iterate l (evalRegion m σ o.frag.code) j k t =
      iterate l (evalRegion m ρ b) j k t from this _ _ _ (reflStable ..)
  intro j
  induction j with
  | zero => intros; rfl
  | succ j ij =>
    intro k t st
    have ready : Ready p σ t o.requests := by
      intro e mem ok
      have he : e ∈ es := by simpa [es] using And.intro mem ok
      unfold σ
      rw [pushed,st.expr (cov e ok)]
      split
      · rfl
      · rename_i miss
        have hit : outer e = true := by simpa [locals,he] using miss
        exact up e (List.mem_filter.mpr ⟨he,hit⟩) hit
    simp only [iterate,(ih m σ t k (clobber_ok h st) cov ready).1,same]
    apply RegionPass.bind_congr
    intro k' u hu
    simp only [ij k' u (st.trans (stable hu))]




theorem assemble_correct {p : Permit} {a : SRegion} {x : Output} (y : Output)
    (ia : Correct g p a x) (m : SinterModule) (ρ : Cache) (s : ExecState) (n : Nat)
    (h : g.Holds s) (cov : Covers p (footprint a)) (rd : Ready p ρ s (assemble a x y).requests) :
    Ready p ρ s y.requests ∧ (assemble a x y).next = y.next ∧
    evalRegion m ρ (assemble a x y).frag.code n s =
      thenRun (evalRegion m ρ a n s) (evalRegion m ρ y.frag.code) ∧
    ∀ {k t}, evalRegion m ρ a n s = some (k,.next t) → x.next.Holds t := by
  unfold assemble at *
  split
  · rename_i dead
    rw [ite_eq_left dead,append_req] at rd
    refine ⟨rd,append_next ..,append_ok ..,?_⟩
    unfold unused at dead
    split at dead <;> try contradiction
    let σ := pushAll ρ s x.requests
    have hx := (ia m σ s n h cov (fun e mem _ => (pushed ρ s _ e).trans (ite_eq_left mem)))
    intro k t run
    apply hx.2
    cases n <;> simp [evalRegion,atomRun,Assign.value] at run ⊢
    exact run
  · rename_i live
    rw [ite_eq_right live,append_req] at rd
    obtain ⟨eq,post⟩ := ia m ρ s n h cov (fun e mem => rd e (List.mem_append_left _ mem))
    exact ⟨fun e mem => rd e (List.mem_append_right _ mem),append_next ..,
      by rw [append_ok,eq],post⟩

theorem walk_ok (g : Scope) (sea : PureSea) (p : Permit) (r : SRegion) :
    Correct g p r (walk g sea p r) := by
  induction g,sea,p,r using walk.induct <;> rw [walk] <;> try assumption
  case case1 => exact one_ok _ _ _ _ _
  case case2 => intro m ρ s n h _ _; exact ⟨rfl,fun run => clobber_ok h (stable run)⟩
  case case3 g sea p a b x ia ib =>
    rw [assemble_backward]
    intro m ρ s n h cov rd
    rw [footprint] at cov
    obtain ⟨ca,cb⟩ := covers_union cov
    obtain ⟨yr,nx,eq,post⟩ := assemble_correct _ ia m ρ s n h ca rd
    have rest {k t} (run : evalRegion m ρ a n s = some (k,.next t)) :=
      ib m ρ t k (post run) cb (fun e mem ok =>
        (yr e mem ok).trans ((stable run).expr (ca e ok)).symm)
    rw [nx,eq]
    simp only [evalRegion]
    constructor
    · exact RegionPass.bind_congr fun _ _ run => (rest run).1
    · intro k t run
      unfold thenRun at run
      split at run
      next he => exact (rest he).2 run
      next hn => exact (hn _ _ run).elim
  case case4 g sea p c a b os x ia ib =>
    intro m ρ s n h cov rd
    refine ⟨?_,fun run => clobber_ok h (stable run)⟩
    rw [footprint] at cov
    obtain ⟨ca,cb⟩ := covers_union cov
    have l := ia m ρ s n h ca (fun e mem => rd e (List.mem_append_left _ mem))
    have r := ib m ρ s n h cb (fun e mem => rd e (List.mem_append_right _ mem))
    simp only [branchFrag,evalRegion,l.1]
    split <;> first | rfl | exact r.1
  case case5 g sea p l a b x ia ib =>
    intro m ρ s n h cov rd
    refine ⟨?_,fun run => clobber_ok h (stable run)⟩
    rw [footprint] at cov
    obtain ⟨ca,cb⟩ := covers_union cov
    obtain ⟨eq,post⟩ := ia m ρ s n h ca (fun e mem => rd e (List.mem_append_left _ mem))
    simp only [opaqueFrag,evalRegion,eq]
    apply RegionPass.bind_congr
    intro k t run
    have r := ib m ρ t k (post run) cb (fun e mem ok =>
        (rd e (List.mem_append_right _ mem) ok).trans ((stable run).expr (ca e ok)).symm)
    split <;> first | rfl | exact r.1
  case case6 g sea p c arms d os ix id =>
    intro m ρ s n h cov rd
    refine ⟨?_,fun run => clobber_ok h (stable run)⟩
    rw [footprint] at cov
    obtain ⟨cd,cs⟩ := covers_fold cov
    simp only [switchFrag,evalRegion,Array.getElem?_map]
    cases eq : arms[(rdReg s.regs c).toNat]? with
    | none => exact (id m ρ s n h cd (fun e mem => rd e (List.mem_append_right _ mem))).1
    | some a =>
      have mem := Array.mem_of_getElem? eq
      have ca := cs (footprint a) (by simpa using Array.mem_map.mpr ⟨a,mem,rfl⟩)
      apply (ix a mem m ρ s n h ca _).1
      intro e he ok
      apply rd e _ ok
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨a,mem,rfl⟩),he⟩
  case case7 g sea p l ps is b os _ _ ih =>
    intro m ρ s n h _ rd
    exact ⟨loop_ok ih m ρ n s h l ps is os p rd,fun run => clobber_ok h (stable run)⟩
  case case8 g sea p e b ih =>
    intro m ρ s n h _ _
    refine ⟨?_,fun run => clobber_ok h (stable run)⟩
    simp only [opaqueFrag,evalRegion]
    exact (ih m (ρ.push e s) s n h (by intro x hx; contradiction)
      (by intro x _ hx; contradiction)).1
  case case9 => exact pack_ok _ _ _ _

end ScopedAeGraph

open ScopedAeGraph

/-- A single normalized binary result has no earlier value to combine
with and no sibling to reorder. Avoid constructing an arena for it. -/
private def atomicResult : SRegion → Bool
  | .seq (.step (.set ⟨d,.bin _ x y,.compute⟩)) (.effect (.ret _ v _)) => x < y && d == v
  | _ => false

def elaborateRegion (numRegs : Nat) (r : SRegion) : SRegion :=
  if atomicResult r then r else (walk (initial numRegs) emptySea off r).frag.code

theorem elaborateRegion_ok (m : SinterModule) (r : SRegion) (ρ : Cache)
    (n : Nat) (s : ExecState) :
    evalRegion m ρ (elaborateRegion s.regs.size r) n s = evalRegion m ρ r n s := by
  unfold elaborateRegion
  split
  · rfl
  exact (walk_ok (initial s.regs.size) emptySea off r m ρ s n (initial_ok _ (Nat.le_refl _))
    (by intro e he; contradiction) (by intro e _ he; contradiction)).1

theorem elaborateFunc_ok {f : SinterFunc} {m : SinterModule} {s : ExecState}
    (cur : Current f m s) (en : Entry f s) (id : s.blkId = 0)
    (sz : s.regs.size = f.numRegs.toNat) (n : Nat) :
    finish m (evalRegion m emptyCache (elaborateRegion f.numRegs.toNat (liftFunc f)) n s) =
      runSteps n m s := by
  rw [← sz,elaborateRegion_ok]
  exact (lift_ok f cur en id n emptyCache).done

end Sinter.Core
