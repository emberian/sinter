-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ArrayCow
import Sinter.Perceus.ObservationGraph
import Sinter.Core.ObservationWorld

/-!
A read immediately before a consuming array update ordinarily forces a
retain. A different index survives in the *result* even if COW moves it.
Schedule the read there when Perceus can lend it through its last use.
This is a pre-RC candidate, never an instruction to erase an existing dup.
-/
namespace Sinter.Perceus.ObservationOwnership
set_option autoImplicit false

structure Region where
  parent : AnfVar
  value : AnfVar
  child : AnfVar
  result : AnfVar
  read : UInt64
  write : UInt64
  fallback : Option UInt64
  childRep : SlotRep
  resultRep : SlotRep
  body : AnfExp

def inspect? : AnfExp → Option Region
  | .letVal x (.arrayGet a (.scalar i) fb)
      (.letVal b (.arraySetCow c (.scalar j) (.var y)) k rb) rx =>
    if a == c then some ⟨a,y,x,b,i,j,fb,rx,rb,k⟩ else none
  | _ => none

inductive Decision where
  | reborrow | overlap | alias | lifetime
  deriving DecidableEq, Repr

namespace Region

variable (r : Region)

def update := AnfRhs.arraySetCow r.parent (.scalar r.write) (.var r.value)

def source := AnfExp.letVal r.child (.arrayGet r.parent (.scalar r.read) r.fallback)
  (.letVal r.result r.update r.body r.resultRep) r.childRep

def target := AnfExp.letVal r.result r.update
  (.letVal r.child (.arrayGet r.result (.scalar r.read) r.fallback) r.body r.childRep) r.resultRep

private def localUntilLast (x : AnfVar) : LiveInfo → AnfExp → Bool
  | info, .letVal _ rhs k _ =>
    match rhs with
    | .directCall .. | .applyN .. | .dispatch .. => false
    | .runtimeCall op _ => op == .objectTag &&
      (!info.first.free.contains x || localUntilLast x info.first k)
    | _ => !info.first.free.contains x || localUntilLast x info.first k
  | _, _ => false

/-- An unknown call, escape or transfer ends the loan. The local check
    assumes a fresh SSA fragment with no externally captured binders. -/
def check : Decision :=
  if r.read.toNat = r.write.toNat then .overlap
  else if !decide [r.parent,r.value,r.child,r.result].Nodup then .alias
  else
    let info := LiveInfo.build r.body
    if info.free.contains r.parent || info.free.contains r.value ||
        !localUntilLast r.child info r.body ||
        !canBorrowWith (fun _ => none) r.result r.child info r.body then .lifetime
    else .reborrow

def schedule : AnfExp :=
  if r.check = .reborrow then r.target else r.source

/-- A successful read, including an optional default, survives a
    disjoint set. The statement also preserves a partial miss. -/
theorem frame {α : Type} (xs : List α) (v : α) (ok : r.check = .reborrow) :
    (xs.set r.write.toNat v)[r.read.toNat]? = xs[r.read.toNat]? := by
  have ne : r.read.toNat ≠ r.write.toNat := by
    intro eq
    simp [check, eq] at ok
  simp [List.getElem?_set, Ne.symm ne, ne]

def inputs (a : HeapAddr) (v : RcVal) (env : RcEnv) : RcEnv :=
  { env with owned := (r.parent,.ptr a) :: (r.value,v) :: env.owned }

def loan (w : RcVal) (env : RcEnv) : RcEnv :=
  { env with borrowed := (r.child,w) :: env.borrowed }

/-- Distinguish the write's payload effect from COW's header and RC
    traffic. For a shared parent the destination is a fresh object. -/
def Writes (h : RcHeap) (a : HeapAddr) (v : RcVal) (p : HeapAddr) (out : RcHeap)
    (fuel : Nat) : Prop :=
  ∀ (ds : List AnfFunDecl) (env : RcEnv),
    evalRcRhs (fuel+1) ds h (r.inputs a v env) r.update = .ok (.ptr p,out,env)

theorem unique (h dropped : RcHeap) (a : HeapAddr) (old : List RcVal) (v : RcVal)
    (fuel : Nat) (valid : r.write.toNat < old.length)
    (live : h.getCell a = .live 1 (.array old))
    (drop : h.dropVal fuel old[r.write.toNat] = .ok dropped)
    (bound : a < dropped.cells.size) :
    let out := { dropped.setCell a (.live 1 (.array (old.set r.write.toNat v))) with
      reuseHits := dropped.reuseHits + 1 }
    r.Writes h a v a out fuel ∧ out.getCell a = .live 1 (.array (old.set r.write.toNat v)) := by
  refine ⟨?_,?_⟩
  · intro ds env
    simp [evalRcRhs, update, inputs, RcEnv.consumeOwned, RcEnv.consumeAtom, RcEnv.peekAtom,
      RcEnv.removeFirst, Bind.bind, Except.bind, live, valid, drop]
  · simp [RcHeap.setCell, RcHeap.getCell, bound, Array.set!, Array.setIfInBounds]

def retained (old : List RcVal) :=
  (List.range old.length).filterMap fun j => if j == r.write.toNat then none else old[j]?

theorem shared (h copied : RcHeap) (a n : Nat) (old : List RcVal) (v : RcVal)
    (valid : r.write.toNat < old.length)
    (live : h.getCell a = .live (n+2) (.array old))
    (acyclic : RcVal.ptr a ∉ r.retained old)
    (dup : (h.setCell a (.live (n+1) (.array old))).dupVals (r.retained old) = .ok copied) :
    let (p,out) := copied.allocFresh (.array (old.set r.write.toNat v))
    (∀ fuel, r.Writes h a v p out fuel) ∧ p ≠ a ∧
      out.getCell a = .live (n+1) (.array old) ∧
      out.getCell p = .live 1 (.array (old.set r.write.toNat v)) := by
  refine ⟨?_,cow_shared_alias_preserved h copied a n old _ _ live acyclic dup⟩
  intro fuel ds env
  simp only [retained, beq_iff_eq] at dup
  simp [evalRcRhs, update, inputs, RcEnv.consumeOwned, RcEnv.consumeAtom, RcEnv.peekAtom,
    RcEnv.removeFirst, Bind.bind, Except.bind, live, valid, dup, RcHeap.allocFresh]

/-- An out-of-bounds set drops the proposed element and keeps the
    parent. This can change the parent's count if the element aliases it. -/
theorem missed (h dropped : RcHeap) (a n m : Nat) (old : List RcVal) (v : RcVal)
    (fuel : Nat) (miss : old.length ≤ r.write.toNat)
    (live : h.getCell a = .live (n+1) (.array old))
    (drop : h.dropVal fuel v = .ok dropped)
    (kept : dropped.getCell a = .live (m+1) (.array old)) :
    r.Writes h a v a dropped fuel ∧
    dropped.getCell a = .live (m+1) (.array (old.set r.write.toNat v)) := by
  refine ⟨?_,by rw [List.set_eq_of_length_le miss, kept]⟩
  intro ds env
  simp [evalRcRhs, update, inputs, RcEnv.consumeOwned, RcEnv.consumeAtom, RcEnv.peekAtom,
    RcEnv.removeFirst, Bind.bind, Except.bind, live, Nat.not_lt_of_ge miss, drop]

/-- Both schedules are compared with the same continuation. Moving
    the set one step earlier gives its recursive drop one extra fuel
    unit. Both depths must work. The source read must be defined. -/
def Preserves (src dst : AnfExp) : Prop :=
  ∀ (ds : List AnfFunDecl) (jps : List RcJp) (env : RcEnv)
    (fuel : Nat) (h out : RcHeap) (a p n m : Nat) (old : List RcVal) (v w : RcVal),
    h.getCell a = .live (n+1) (.array old) →
    (old[r.read.toNat]? <|> r.fallback.map RcVal.scalar) = some w →
    r.Writes h a v p out fuel →
    r.Writes h a v p out (fuel+1) →
    out.getCell p = .live (m+1) (.array (old.set r.write.toNat v)) →
    evalRcExp (fuel+3) ds h (r.inputs a v env) jps src =
      evalRcExp (fuel+3) ds h (r.inputs a v env) jps dst

theorem reborrow (ok : r.check = .reborrow) : r.Preserves r.source r.schedule := by
  intro ds jps env fuel h out a p n m old v w live read before after updated
  have first : evalRcRhs (fuel+2) ds h (r.inputs a v env)
      (.arrayGet r.parent (.scalar r.read) r.fallback) = .ok (w,h,r.inputs a v env) := by
    simp [evalRcRhs, inputs, RcEnv.peekAtom, RcEnv.peekVar?, Bind.bind, Except.bind, live, read]
  have second : evalRcRhs (fuel+1) ds out (env.bindOwned r.result (.ptr p))
      (.arrayGet r.result (.scalar r.read) r.fallback) =
        .ok (w,out,env.bindOwned r.result (.ptr p)) := by
    simp [evalRcRhs, RcEnv.bindOwned, RcEnv.peekAtom, RcEnv.peekVar?, Bind.bind, Except.bind,
      updated, frame r old v ok, read]
  rw [schedule, ite_eq_left ok, source, target, evalRcExp, first]
  simp only [Bind.bind, Except.bind]
  change evalRcExp (fuel+2) ds h (r.inputs a v (r.loan w env)) jps
    (.letVal r.result r.update r.body r.resultRep) = _
  rw [show r.update = .arraySetCow r.parent (.scalar r.write) (.var r.value) from rfl,
    evalRcExp, evalRcExp]
  unfold Writes update at before after
  rw [before, after]
  simp only [Bind.bind, Except.bind]
  conv => rhs; rw [evalRcExp, second]
  rfl
  all_goals simp

end Region

theorem inspected {e : AnfExp} {r : Region} (ok : inspect? e = some r) :
    e = r.source := by
  unfold inspect? at ok
  split at ok
  · split at ok
    · rename_i same
      simp only [beq_iff_eq] at same
      cases same
      cases ok
      rfl
    · contradiction
  · contradiction

/-- All binding IDs and sites are local to one graph. In particular the
    last use is a site in the same straight-line region as the update. -/
structure Loan where
  readSite : Nat
  writeSite : Nat
  lastUse : Nat
  parent : Nat
  value : Nat
  child : Nat
  result : Nat
  deriving Repr, DecidableEq

private def owned (m : AnfModule) (b : ObservationGraph.Binding) : Bool :=
  match b.kind with
  | .param i => m.funcs[b.owner]?.any fun d => d.params[i]? == some (b.name,.owned)
  | .letVal (.arraySetCow ..) | .letVal (.mkArray ..) | .letVal (.ctorBox ..)
    | .letVal (.arrayPushCow ..) | .letVal (.arrayReplicate ..) => true
  | _ => false

/-- A partial read can trap before a write. Never move it without a
    length witness, even if the slot would survive a successful write. -/
private def total (r : Region) (b : ObservationGraph.Binding) : Bool :=
  r.fallback.isSome || match b.kind with
  | .letVal (.mkArray xs) => r.read.toNat < xs.length
  | .letVal (.arrayReplicate (.scalar n) _) => r.read < n
  | _ => false

/-- Require lexical evidence for the consumed inputs, last use and
    retained owner. Use the graph of the same module before any edits.
    This lexical witness must also pass Region.check before rewriting. -/
def Region.lexicalLoan? (r : Region) (m : AnfModule) (g : ObservationGraph.Graph)
    (site : Nat) : Option Loan := do
  guard g.valid
  let (x,get) ← g.rhsAt? site
  let (z,set) ← g.rhsAt? (site+1)
  guard (get == .arrayGet r.parent (.scalar r.read) r.fallback && set == r.update)
  let #[.value a,_] := (← g.inputs[x]?) | none
  let #[.value b,_,.value v] := (← g.inputs[z]?) | none
  guard (a == b)
  let parent ← g.bindings[a]?
  let value ← g.bindings[v]?
  let child ← g.bindings[x]?
  let result ← g.bindings[z]?
  guard (total r parent && owned m parent && owned m value && child.region == result.region &&
    child.name == r.child && result.name == r.result &&
    child.rep == r.childRep && result.rep == r.resultRep)
  guard (parent.uses.all (·.site ≤ site+1) && value.uses.all (·.site ≤ site+1))
  guard (!child.uses.isEmpty && child.uses.all fun u =>
    u.region == child.region && u.site > site+1 && u.role != .capture)
  let last := child.uses.foldl (fun n u => max n u.site) 0
  guard (result.uses.any fun u => u.region == child.region && u.site > last)
  return ⟨site,site+1,last,a,v,x,z⟩

/-- Only replace on a successful lexical and local check. The normal
    path still inserts the retain before any overlapping update. -/
def propose? (m : AnfModule) (g : ObservationGraph.Graph) (site : Nat)
    (e : AnfExp) : Option (Loan × AnfExp) := do
  let r ← inspect? e
  let l ← r.lexicalLoan? m g site
  if r.check = .reborrow then some (l,r.target) else none

theorem proposed {m : AnfModule} {g : ObservationGraph.Graph} {site : Nat}
    {e dst : AnfExp} {l : Loan} (ok : propose? m g site e = some (l,dst)) :
    ∃ r : Region, r.lexicalLoan? m g site = some l ∧ r.check = .reborrow ∧
      e = r.source ∧ dst = r.schedule ∧ r.Preserves e dst := by
  cases h : inspect? e with
  | none => simp [propose?,h] at ok
  | some r =>
    cases hg : r.lexicalLoan? m g site with
    | none => simp [propose?,hg,h] at ok
    | some cert =>
      by_cases good : r.check = .reborrow
      · simp [propose?,hg,h,good] at ok
        have dstEq : dst = r.schedule := by simp [Region.schedule,good,ok.2]
        exact ⟨r,by rw [hg,ok.1],good,inspected h,dstEq,
          by rw [inspected h,dstEq]; exact r.reborrow good⟩
      · simp [propose?,hg,h,good] at ok

open Sinter.Core.Observation.World Sinter.Ir.Slab

/-- Evidence for the normal heap must agree with the runtime address.
    The closed pool can fall back to an ordinary allocation even on a
    normal heap. The header here is the runtime header of the parent. -/
structure Parent where
  limit : Nat
  expected : Nat
  actual : Nat
  header : UInt64
  length : Nat

def slot (base i : Nat) := base + ArrayLayout.dataOff.toNat + 8*i

/-- Isolate only the initialized payload of an array. Metadata, recursive
    drops and the collector barrier are outside this window. -/
def Represents (encode : RcVal → UInt64) (base : Nat) (xs : List RcVal) (b : ByteArray) :=
  ∀ i v, xs[i]? = some v →
    slot base i + 8 ≤ b.size ∧ baReadU64LE b (slot base i) = encode v

namespace Region

variable (r : Region)

/-- Payload projection of updateArray's in-place arm. None means the
    ordinary COW path must handle this parent. Never interpret None as
    an empty write set. -/
def store? (p : Parent) (size : Nat) (word : UInt64) : Option Store :=
  if 65536 ≤ p.limit ∧ p.limit ≤ size ∧ p.actual = p.expected ∧
      128 ≤ p.actual ∧ p.actual % 8 = 0 ∧ p.limit < 2^64 ∧
      unpackObjTag p.header = arrayObjTag ∧ unpackObjRc p.header = 1 ∧
      r.write.toNat < p.length ∧ slot p.actual p.length ≤ p.limit then
    some ⟨slot p.actual r.write.toNat, word⟩
  else none

theorem store_spec {p : Parent} {size : Nat} {word : UInt64} {s : Store}
    (ok : r.store? p size word = some s) :
    p.actual = p.expected ∧ unpackObjRc p.header = 1 ∧ r.write.toNat < p.length ∧
    s = ⟨slot p.actual r.write.toNat,word⟩ := by
  unfold store? at ok
  split at ok
  · rename_i safe
    obtain ⟨_,_,eq,_,_,_,_,rc,valid,_⟩ := safe
    exact ⟨eq,rc,valid,(Option.some.inj ok).symm⟩
  · contradiction

/-- A checked store writes precisely the slot in the logical COW result.
    The encoding can contain either tagged scalars or physical pointers. -/
theorem stores {p : Parent} {b : ByteArray} {xs : List RcVal} {v : RcVal}
    {encode : RcVal → UInt64} {s : Store}
    (ok : r.store? p b.size (encode v) = some s)
    (repr : Represents encode p.expected xs b) (len : xs.length = p.length) :
    Represents encode p.actual (xs.set r.write.toNat v) (run [s] b) := by
  obtain ⟨eq,_,valid,rfl⟩ := r.store_spec ok
  rw [← eq] at repr
  rw [← len] at valid
  intro i x hx
  rw [List.getElem?_set] at hx
  simp only [Core.Observation.World.run, baWriteU64LE_size]
  by_cases same : r.write.toNat = i
  · subst i
    simp [valid] at hx
    have bound := (repr _ _ (List.getElem?_eq_getElem valid)).1
    exact ⟨bound,by rw [baReadU64LE_write_self _ _ _ bound, hx]⟩
  · simp [same,Ne.symm same] at hx
    obtain ⟨bound,before⟩ := repr i x hx
    exact ⟨bound, (baReadU64LE_write_disjoint _ _ _ _ (by unfold slot; omega)).trans before⟩

/-- The unique ANF step produces a header whose logical slots agree with
    the payload store. The chooser can then request a historical byte and
    independently refresh a current nonzero fact. This models the isolated
    payload projection. A whole-heap refinement must also frame drop and
    collector traffic, or include those effects in the write set. -/
theorem transport (w : Window) (x : w.Input) (q : w.Question) (i : w.Index)
    {p : Parent} {xs : List RcVal} {v : RcVal} {encode : RcVal → UInt64} {s : Store}
    (ok : r.store? p x.val.size (encode v) = some s)
    (repr : Represents encode p.expected xs x.val) (len : xs.length = p.length)
    (h dropped : RcHeap) (a fuel : Nat)
    (live : h.getCell a = .live 1 (.array xs))
    (drop : ∀ valid : r.write.toNat < xs.length,
      h.dropVal fuel xs[r.write.toNat] = .ok dropped)
    (bound : a < dropped.cells.size) :
    let now := run [s] x.val
    (∃ out ys, r.Writes h a v a out fuel ∧ out.getCell a = .live 1 (.array ys) ∧
      Represents encode p.actual ys now) ∧
    w.resume (w.protect [s] x) now q = w.answer [s] x q ∧
    Sinter.Splice.FactCtx.holds w.arena (w.refresh [s] x i) now := by
  have valid : r.write.toNat < xs.length := by
    rw [len]
    exact (r.store_spec ok).2.2.1
  obtain ⟨step,post⟩ := r.unique h dropped a xs v fuel valid live (drop valid) bound
  exact ⟨⟨_,_,step,post,r.stores ok repr len⟩,w.resume_ok [s] x q,w.refresh_holds [s] x i⟩

end Region
end Sinter.Perceus.ObservationOwnership
