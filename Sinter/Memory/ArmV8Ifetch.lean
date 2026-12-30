/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.ArmV8Mca

/-! Simner et al., ESOP 2020, Fig. 2. Projected to aligned whole
instruction replacements with one execution event per instruction.
Non-memory instructions can use guard events. Fetch is a distinct node
even when its instruction produces no memory event. The intervention
is within one inner-shareable domain with IDC and DIC both clear. -/
set_option autoImplicit false
namespace Sinter.Memory
open ImmExec
variable {E : Type}

inductive FetchNode (E : Type) where
  | IFetch (instruction : E)
  | exec (instruction : E)
  deriving DecidableEq, Repr

structure FetchExec (E : Type) where
  g : ImmExec E
  pc : E → Cell
  /-- None denotes immutable text outside the modified code range. -/
  fromCode : E → Option E
  lineBits : Nat
  cacheTime : E → Nat

namespace FetchExec
open FetchNode
variable (a : FetchExec E)
def scl : Rel E := fun i j =>
  (a.g.ev i).addr >>> a.lineBits = (a.g.ev j).addr >>> a.lineBits
def cache : ESet E := fun i => a.g.W i ∨ a.g.isK .dc i ∨ a.g.isK .ic i
/-- wco restricted to relevant same-line events. The clock is a linear
extension on each line, independent of the clocks on other lines. -/
def cmo : Rel E := fun i j => a.cache i ∧ a.cache j ∧ a.scl i j ∧
  a.cacheTime i < a.cacheTime j

def irf : Rel E := fun w i => a.fromCode i = some w
def ifr : Rel E := fun i w => ∃ old, a.irf old i ∧ a.g.W w ∧
  (a.g.ev w).addr = a.pc i ∧ a.cmo old w

def iseq : Rel E := fun w inv => a.g.W w ∧ a.g.isK .ic inv ∧
  ∃ clean, a.g.isK .dc clean ∧ a.cmo w clean ∧ a.cmo clean inv

def fpo : Rel E := a.g.po
def fe : Rel (FetchNode E) := fun i j => ∃ e, i = IFetch e ∧ j = exec e
def fob : Rel (FetchNode E) := fun i j => match i,j with
  | .IFetch x,.IFetch y => a.fpo x y
  | .IFetch x,.exec y => x = y
  | .exec x,.IFetch y => a.g.isK .isb x ∧ a.fpo x y
  | _,_ => False

def cob : Rel E := fun i j => a.g.po i j ∧ a.scl i j ∧ a.g.isK .dc j ∧
  (a.g.R i ∨ a.g.W i ∨ a.g.isK .dc i)

def dob : Rel E := a.g.addr ∪ a.g.data ∪ (a.g.ctrl ⨾ ⟦a.g.W⟧) ∪
  ((a.g.ctrl ∪ (a.g.addr ⨾ a.g.po)) ⨾ ⟦a.g.isK .isb⟧) ∪
  (a.g.addr ⨾ a.g.po ⨾ ⟦a.g.W⟧) ∪ ((a.g.addr ∪ a.g.data) ⨾ a.g.rfi)

def mem : ESet E := fun i => a.g.R i ∨ a.g.W i
def bob : Rel E := fun i j => a.g.po i j ∧
  (a.g.isK .dsb i ∨ a.g.isK .dsb j ∨ (a.mem i ∧ a.g.F j) ∨
   (a.g.F i ∧ (a.mem j ∨ a.g.isK .dc j)) ∨ (a.g.L i ∧ a.g.A j) ∨
   (a.g.R i ∧ a.g.isK .dmbLd j) ∨ (a.g.isK .dmbLd i ∧ a.mem j) ∨
   (a.g.A i ∧ a.mem j) ∨ (a.g.W i ∧ a.g.isK .dmbSt j) ∨
   (a.g.isK .dmbSt i ∧ a.g.W j) ∨ (a.mem i ∧ a.g.L j))

def execute : Rel E := a.g.rfe ∪ a.g.fr ∪ a.cmo ∪ a.dob ∪ a.g.aob ∪ a.bob ∪ a.cob

/-- The ifr;iseq edge points *back* from a stale fetch to the IC
completing the clean/invalidate sequence. -/
def step : Rel (FetchNode E) := fun i j => a.fob i j ∨ match i,j with
  | .exec x,.exec y => a.execute x y
  | .exec x,.IFetch y => a.irf x y
  | .IFetch x,.exec y => (a.ifr ⨾ a.iseq) x y
  | _,_ => False
def ob := a.step ⁺ʳ

def ValidText : Prop :=
  ∀ i, (a.fromCode i = none ∧ ∀ w, a.g.W w →
    (a.g.ev w).addr + (a.g.ev w).byteWidth ≤ a.pc i ∨ a.pc i + 4 ≤ (a.g.ev w).addr) ∨
    ∃ w, a.irf w i ∧ a.g.W w ∧ (a.g.ev w).addr = a.pc i ∧ (a.g.ev w).width = .b4

structure Consistent : Prop where
  wf : a.g.WF
  internal : a.g.Internal
  atomic : a.g.Atomic
  text : a.ValidText
  aligned : ∀ i, a.pc i % 4 = 0
  whole : ∀ i w, a.g.W w → (a.g.ev w).addr < a.pc i + 4 →
    a.pc i < (a.g.ev w).addr + (a.g.ev w).byteWidth →
    (a.g.ev w).addr = a.pc i ∧ (a.g.ev w).width = .b4
  line : 2 ≤ a.lineBits
  total : ∀ i j, a.cache i → a.cache j → a.scl i j → a.cacheTime i = a.cacheTime j → i = j
  extendsCo : a.g.co.Sub a.cmo
  external : Acyclic a.step

/-- Check a topological numbering without having to enumerate paths. -/
theorem byRank (run fetch : E → Nat)
    (execOrder : ∀ i j, a.execute i j → run i < run j)
    (before : ∀ i, fetch i < run i)
    (fetchOrder : ∀ i j, a.fpo i j → fetch i < fetch j)
    (flush : ∀ i j, a.g.isK .isb i → a.fpo i j → run i < fetch j)
    (read : ∀ i j, a.irf i j → run i < fetch j)
    (sync : ∀ i w j, a.ifr i w → a.iseq w j → fetch i < run j) :
    Acyclic a.step := by
  apply acyclic_of_rank (fun n => match n with | IFetch i => fetch i | exec i => run i)
  intro i j e
  cases i with
  | IFetch x =>
    cases j with
    | IFetch y => exact e.elim (fetchOrder x y) False.elim
    | exec y =>
      rcases e with rfl|⟨w,u,v⟩
      · exact before x
      · exact sync _ _ _ u v
  | exec x =>
    cases j with
    | IFetch y => exact e.elim (fun u => flush _ _ u.1 u.2) (read _ _)
    | exec y => exact e.elim False.elim (execOrder x y)

variable {a : FetchExec E} {i j k : E}
theorem runEdge (e : a.execute i j) : a.ob (.exec i) (.exec j) := .single (.inr e)
theorem dsbEdge (p : a.g.po i j) (b : a.g.isK .dsb i ∨ a.g.isK .dsb j) :
    a.ob (.exec i) (.exec j) :=
  runEdge (.inl (.inr ⟨p,b.elim Or.inl (fun x => .inr (.inl x))⟩))

theorem Consistent.cacheOrder (h : a.Consistent) (u : a.cache i) (v : a.cache j)
    (s : a.scl i j) (p : a.ob (.exec i) (.exec j)) : a.cmo i j := by
  refine ⟨u,v,s,?_⟩
  rcases Nat.lt_trichotomy (a.cacheTime i) (a.cacheTime j) with l|l|l
  · exact l
  · obtain rfl := h.total i j u v s l
    exact False.elim (h.external _ p)
  · have b : a.cmo j i := ⟨v,u,Eq.symm s,l⟩
    have e : a.execute j i := .inl (.inl (.inl (.inl (.inr b))))
    exact False.elim (h.external _ (.tail p (.inr e)))

/-- An ObservePt patch on one line. The receiving core tests the published
flag and passes through an ISB. Branch prediction alone is insufficient.
The second DSB orders publication directly. A writer-side ISB is optional
when the writer is not itself resuming the modified code. -/
structure HotSplice (a : FetchExec E) (patch target : E) where
  dc : E
  first : E
  ic : E
  second : E
  pub : E
  load : E
  readerSync : E
  store : a.g.W patch
  address : (a.g.ev patch).addr = a.pc target
  clean : a.g.isK .dc dc
  barrier1 : a.g.isK .dsb first
  invalidate : a.g.isK .ic ic
  barrier2 : a.g.isK .dsb second
  release : a.g.L pub
  acquire : a.g.A load
  sync2 : a.g.isK .isb readerSync
  line1 : a.scl patch dc
  line2 : a.scl dc ic
  p1 : a.g.po patch dc
  p2 : a.g.po dc first
  p3 : a.g.po first ic
  p4 : a.g.po ic second
  p5 : a.g.po second pub
  observed : a.g.rfe pub load
  testFlag : a.g.ctrl load readerSync
  resumed : a.fpo readerSync target

theorem HotSplice.sequence (h : a.Consistent) (s : a.HotSplice i j) : a.iseq i s.ic := by
  have dc : a.cache s.dc := .inr (.inl s.clean)
  refine ⟨s.store,s.invalidate,s.dc,s.clean,?_,?_⟩
  · exact h.cacheOrder (.inl s.store) dc s.line1
      (runEdge (.inr ⟨s.p1,s.line1,s.clean,.inr (.inl s.store)⟩))
  · exact h.cacheOrder dc (.inr (.inr s.invalidate)) s.line2 (Relation.TransGen.trans
      (dsbEdge s.p2 (.inr s.barrier1)) (dsbEdge s.p3 (.inl s.barrier1)))

theorem HotSplice.resumption (s : a.HotSplice i j) : a.ob (.exec s.ic) (.IFetch j) := by
  have p := dsbEdge (a := a) s.p4 (.inr s.barrier2)
  have q := dsbEdge (a := a) s.p5 (.inl s.barrier2)
  have r : a.execute s.pub s.load := .inl (.inl (.inl (.inl (.inl (.inl s.observed)))))
  have t : a.dob s.load s.readerSync := .inl (.inl (.inr ⟨_,.inl s.testFlag,rfl,s.sync2⟩))
  have u : a.execute s.load s.readerSync := .inl (.inl (.inl (.inr t)))
  have chain := Relation.TransGen.trans (Relation.TransGen.trans p q)
    (Relation.TransGen.trans (runEdge r) (runEdge u))
  exact .tail chain (.inl ⟨s.sync2,s.resumed⟩)

end FetchExec

abbrev IfetchConsistent (a : FetchExec E) := a.Consistent

/-- No fetch reading a coherence predecessor of this patch can occur
on a core that observed publication and performed context synchronization.
Iterate over the patched instruction addresses and their cache lines. -/
theorem hotSplice_ifetch_coherent {a : FetchExec E} (h : IfetchConsistent a)
    {patch target old : E} (s : a.HotSplice patch target)
    (earlier : a.g.co old patch) (stale : a.irf old target) : False := by
  have x : a.ifr target patch := ⟨old,stale,s.store,s.address,h.extendsCo earlier⟩
  exact h.external _ (.tail s.resumption (.inr ⟨patch,x,s.sequence h⟩))

/-- If the patch is the final version at this PC, the target actually
fetches the patch. The positive statement also excludes a missing irf. -/
theorem hotSplice_fetches_patch {a : FetchExec E} (h : IfetchConsistent a)
    {patch target : E} (s : a.HotSplice patch target)
    (finalWrite : ∀ w, a.g.W w → (a.g.ev w).addr = a.pc target →
      w = patch ∨ a.g.co w patch) : a.irf patch target := by
  rcases h.text target with ⟨_,none⟩|⟨w,f,v,pc,_⟩
  · have pos : 0 < (a.g.ev patch).byteWidth := by
      unfold Event.byteWidth
      cases (a.g.ev patch).width <;> decide
    have disjoint := none patch s.store
    rw [s.address] at disjoint
    exact False.elim (disjoint.elim (Nat.not_le_of_lt (Nat.lt_add_of_pos_right pos))
      (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by decide))))
  · rcases finalWrite w v pc with rfl|old
    · exact f
    · exact False.elim (hotSplice_ifetch_coherent h s old f)

end Sinter.Memory
