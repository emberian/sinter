-- SPDX-License-Identifier: AGPL-3.0-only
import Std

/-!
# Weak executions and a bounded Chase–Lev deque

Finite executions, nonwrapping counters (start at one to leave room for the
empty decrement), one owner, atomic slots. A version is a modification index
*at one location*. A read carries its source's index. No global time is used.
See Lê et al. §§4.2–4.4, IMM §§3.1–3.3 and Pulte et al. §5.
-/

set_option autoImplicit false
namespace Sinter.Memory.Protocol

inductive Loc where
  | top | bottom | buf (i : Nat) | field (ptr offset : Nat)
  | word (arena address : Nat) | control
  deriving DecidableEq, Repr

/-- An acqRel RMW has an acquire read and a release write. -/
inductive Kind where
  | rd | wr | acq | rel | plainR | plainW | sc | dep | api
  deriving DecidableEq, Repr

def Kind.read : Kind → Bool
  | .rd | .acq | .plainR => true
  | _ => false

def Kind.write : Kind → Bool
  | .wr | .rel | .plainW => true
  | _ => false

structure Event where
  kind : Kind
  loc : Loc
  val : Nat
  tid : Nat
  pc : Nat
  ver : Nat
  deriving DecidableEq, Repr

structure Graph (E : Type) where
  ev : E → Event
  src : E → E
  mate : E → Option E

inductive Path {E : Type} (R : E → E → Prop) : E → E → Prop where
  | one {x y} : R x y → Path R x y
  | join {x y z} : Path R x y → Path R y z → Path R x z

variable {E : Type} {g : Graph E} {a b c d : E}

namespace Graph
variable (g : Graph E)

def po (x y : E) := (g.ev x).tid = (g.ev y).tid ∧ (g.ev x).pc < (g.ev y).pc
def rf (w r : E) := (g.ev r).kind.read = true ∧ g.src r = w
def co (x y : E) := (g.ev x).kind.write = true ∧ (g.ev y).kind.write = true ∧
  (g.ev x).loc = (g.ev y).loc ∧ (g.ev x).ver < (g.ev y).ver
def fr (r w : E) := (g.ev r).kind.read = true ∧ g.co (g.src r) w
def ext (x y : E) := (g.ev x).tid ≠ (g.ev y).tid
def rmw (r w : E) := g.mate r = some w

/-- Direct release/acquire plus the same-thread po-loc prefix of
rsRC11 (IMM, Remark 2). We need the prefix for relaxed bottom restores.
Chains of acqRel RMWs compose by transitivity. -/
def sw (w r : E) := (g.ev w).kind = .rel ∧ (g.ev r).kind = .acq ∧
  (g.src r = w ∨ (g.po w (g.src r) ∧ (g.ev w).loc = (g.ev (g.src r)).loc))
def hb := Path (fun x y => g.po x y ∨ g.sw x y)

def eco (x y : E) := g.rf x y ∨ g.co x y ∨ g.fr x y ∨
  (g.rf (g.src y) y ∧ (g.co x (g.src y) ∨ g.fr x (g.src y)))

def localStep (x y : E) := (g.po x y ∧ (g.ev x).loc = (g.ev y).loc) ∨
  g.rf x y ∨ g.fr x y ∨ g.co x y

/-- Distinct writes have distinct versions. Reads of the same version
can be unordered. The odd positions follow the write at the even position. -/
def pos (x : E) := 2 * (g.ev x).ver + (if (g.ev x).kind.read then 1 else 0)

def atOp (x : E) (o : Kind) (l : Loc) (v : Nat) :=
  (g.ev x).kind = o ∧ (g.ev x).loc = l ∧ (g.ev x).val = v

end Graph

theorem Graph.po.trans (h : g.po a b) (i : g.po b c) : g.po a c :=
  ⟨h.1.trans i.1, Nat.lt_trans h.2 i.2⟩

theorem Graph.po.hb (h : g.po a b) : g.hb a b := .one (.inl h)
theorem Graph.sw.hb (h : g.sw a b) : g.hb a b := .one (.inr h)

theorem Graph.hb.trans (h : g.hb a b) (i : g.hb b c) : g.hb a c := .join h i

/-- Common fragment. Dense RMW numbering records adjacency in co.
The SC order is restricted to full fences, with the hb and psc constraints.
The local bound is the rank form of hb/eco coherence. -/
structure WeakExec (g : Graph E) : Prop where
  pcUnique : ∀ x y, (g.ev x).tid = (g.ev y).tid → (g.ev x).pc = (g.ev y).pc → x = y
  unique : ∀ x y, (g.ev x).kind.write = true → (g.ev y).kind.write = true →
    (g.ev x).loc = (g.ev y).loc → (g.ev x).ver = (g.ev y).ver → x = y
  source : ∀ r, (g.ev r).kind.read = true →
    (g.ev (g.src r)).kind.write = true ∧ (g.ev (g.src r)).loc = (g.ev r).loc ∧
    (g.ev (g.src r)).val = (g.ev r).val ∧ (g.ev (g.src r)).ver = (g.ev r).ver
  pair : ∀ r w, g.rmw r w → g.po r w ∧ (g.ev r).kind.read = true ∧
    (g.ev w).kind.write = true ∧ (g.ev r).loc = (g.ev w).loc ∧
    (g.ev w).ver = (g.ev r).ver + 1
  adjacent : ∀ r w, g.rmw r w → (g.ev w).pc = (g.ev r).pc + 1
  irreflexive : ∀ x, ¬g.hb x x
  coherent : ∀ x y, g.hb x y → (g.ev x).loc = (g.ev y).loc → g.pos x ≤ g.pos y
  fences : ∃ order : E → Nat,
    (∀ x y, (g.ev x).kind = .sc → (g.ev y).kind = .sc → order x = order y → x = y) ∧
    ∀ x y, (g.ev x).kind = .sc → (g.ev y).kind = .sc →
      (g.hb x y ∨ ∃ u v, g.hb x u ∧ g.eco u v ∧ g.hb v y) → order x < order y

namespace WeakExec
variable (ok : WeakExec g)

theorem co_total (ok : WeakExec g) (wa : (g.ev a).kind.write = true)
    (wb : (g.ev b).kind.write = true) (same : (g.ev a).loc = (g.ev b).loc) (ne : a ≠ b) :
    g.co a b ∨ g.co b a := by
  rcases Nat.lt_trichotomy (g.ev a).ver (g.ev b).ver with lt | eq | gt
  · exact .inl ⟨wa,wb,same,lt⟩
  · exact (ne (ok.unique a b wa wb same eq)).elim
  · exact .inr ⟨wb,wa,same.symm,gt⟩

theorem rmw_unique (ok : WeakExec g) (p : g.rmw a c) (q : g.rmw b c) : a = b := by
  apply ok.pcUnique _ _ ((ok.pair _ _ p).1.1.trans (ok.pair _ _ q).1.1.symm)
  exact Nat.add_right_cancel ((ok.adjacent _ _ p).symm.trans (ok.adjacent _ _ q))

theorem rmw_atomic (ok : WeakExec g) (pair : g.rmw a c) (fr : g.fr a b)
    (_ : g.ext a b) (co : g.co b c) (_ : g.ext b c) : False := by
  have := (ok.pair a c pair).2.2.2.2
  have := (ok.source a fr.1).2.2.2
  have := fr.2.2.2.2
  have := co.2.2.2
  omega

theorem ordered (ok : WeakExec g) (h : g.hb a b) (loc : (g.ev a).loc = (g.ev b).loc) :
    (g.ev a).ver ≤ (g.ev b).ver := by
  have t := ok.coherent a b h loc
  unfold Graph.pos at t
  split at t <;> split at t <;> omega

theorem readBefore (ok : WeakExec g) (h : g.hb a b) (loc : (g.ev a).loc = (g.ev b).loc)
    (r : (g.ev a).kind.read = true) (w : (g.ev b).kind.write = true) :
    (g.ev a).ver < (g.ev b).ver := by
  have t := ok.coherent a b h loc
  have n : (g.ev b).kind.read = false := by cases e : (g.ev b).kind <;> simp_all [Kind.read, Kind.write]
  simp [Graph.pos,r,n] at t
  omega

theorem noStale (ok : WeakExec g) (h : g.hb a b) (loc : (g.ev a).loc = (g.ev b).loc)
    (r : (g.ev b).kind.read = true) : ¬g.co (g.src b) a := by
  intro old
  have := (ok.source b r).2.2.2
  have := ok.ordered h loc
  have := old.2.2.2
  omega

private theorem localPath (ok : WeakExec g) (p : Path g.localStep a b) :
    g.pos a < g.pos b ∨ (g.pos a ≤ g.pos b ∧ g.hb a b) := by
  induction p with
  | join _ _ i j =>
    rcases i with i | ⟨i,h⟩ <;> rcases j with j | ⟨j,k⟩
    · exact .inl (Nat.lt_trans i j)
    · exact .inl (Nat.lt_of_lt_of_le i j)
    · exact .inl (Nat.lt_of_le_of_lt i j)
    · exact .inr ⟨Nat.le_trans i j,h.trans k⟩
  | @one x y h =>
    rcases h with ⟨p,l⟩ | ⟨r,rfl⟩ | ⟨r,_,_,_,lt⟩ | ⟨_,_,_,lt⟩
    · exact .inr ⟨ok.coherent _ _ p.hb l,p.hb⟩
    · have s := ok.source y r
      have n : (g.ev (g.src y)).kind.read = false := by
        have w := s.1
        cases e : (g.ev (g.src y)).kind <;> simp_all [Kind.read,Kind.write]
      exact .inl (by simp [Graph.pos,n,s.2.2.2,r])
    · have := (ok.source x r).2.2.2
      left; unfold Graph.pos; split <;> split <;> omega
    · left; unfold Graph.pos; split <;> split <;> omega

theorem sc_per_location (ok : WeakExec g) (x : E) : ¬Path g.localStep x x := by
  intro p
  exact (ok.localPath p).elim (Nat.lt_irrefl _) (fun h => ok.irreflexive x h.2)

end WeakExec

/-- A small fragment of native ordered-before. The same-thread cases of
fr to a release and rf from an acqRel CAS use po-to-release and the ordered
exclusive pair respectively. Restrict the latter to an actual RMW write.
Unlike psc, this additional hardware hypothesis orders the two loads on
the thief without an SC fence. -/
structure NativeOrder (g : Graph E) (ob : E → Nat) : Prop where
  full : ∀ x f y, g.po x f → (g.ev f).kind = .sc → g.po f y → ob x < ob y
  acquire : ∀ x y, (g.ev x).kind = .acq → g.po x y → ob x < ob y
  fromRead : ∀ x y, g.fr x y → (g.ext x y ∨ (g.ev y).kind = .rel) → ob x < ob y
  fromCas : ∀ r w x, g.rmw r w → (g.ev w).kind = .rel → g.rf w x →
    (g.ev x).kind = .acq → ob w < ob x

namespace ChaseLev

structure CAS (g : Graph E) (r w : E) (k : Nat) : Prop where
  read : g.atOp r .acq .top k
  write : g.atOp w .rel .top (k+1)
  pair : g.rmw r w

/-- Each field can be selected separately. The guard is the owner's
capacity observation for a fixed-size ring. -/
structure Put (g : Graph E) (n : Nat) (mode : Kind) (k ptr : Nat)
    (guard slot pub : E) : Prop where
  check : g.atOp guard .acq .top (g.ev guard).val
  room : k < (g.ev guard).val + n
  store : g.atOp slot .wr (.buf (k % n)) ptr
  publish : g.atOp pub mode .bottom (k+1)
  beforeSlot : g.po guard slot
  beforePub : g.po slot pub
  adjacent : (g.ev pub).pc = (g.ev slot).pc + 1
  fresh : 0 < (g.ev slot).ver

def InitPayload (g : Graph E) (x slot : E) (ptr field value : Nat) :=
  g.atOp x .plainW (.field ptr field) value ∧ g.po x slot

structure Reserve (g : Graph E) (k : Nat) (w : E) : Prop where
  dec : g.atOp w .wr .bottom k
  load : ∃ r, g.atOp r .rd .bottom (k+1) ∧ g.po r w ∧ (g.ev w).ver = (g.ev r).ver + 1

/-- The unfenced variant has no dummy fence event. -/
structure TakeHead (g : Graph E) (fenced : Bool) (k : Nat) (w top : E)
    : Prop extends Reserve g k w where
  topRead : g.atOp top .rd .top (g.ev top).val
  beforeTop : g.po w top
  adjacent : fenced = true → (g.ev top).pc = (g.ev w).pc + 2
  barrier : fenced = true → ∃ f, g.po w f ∧ (g.ev f).kind = .sc ∧ g.po f top

structure Fast (g : Graph E) (n : Nat) (fenced : Bool) (k : Nat) (w top slot : E)
    : Prop extends TakeHead g fenced k w top where
  many : (g.ev top).val < k
  read : g.atOp slot .rd (.buf (k % n)) (g.ev slot).val
  afterTop : g.po top slot
  nextSlot : (g.ev slot).pc = (g.ev top).pc + 1

structure Last (g : Graph E) (n k : Nat) (w top slot r win restore : E)
    : Prop extends TakeHead g true k w top where
  single : (g.ev top).val = k
  read : g.atOp slot .rd (.buf (k % n)) (g.ev slot).val
  afterTop : g.po top slot
  nextSlot : (g.ev slot).pc = (g.ev top).pc + 1
  beforeCas : g.po slot r
  cas : CAS g r win k
  afterCas : g.po win restore
  reset : g.atOp restore .wr .bottom (k+1)
  version : (g.ev restore).ver = (g.ev w).ver + 1

structure Steal (g : Graph E) (n k : Nat) (top fence bottom slot r win : E) : Prop where
  first : g.atOp top .acq .top k
  second : g.atOp bottom .acq .bottom (g.ev bottom).val
  thief : (g.ev bottom).tid ≠ 0
  order₁ : g.po top fence
  order₂ : g.po fence bottom
  barrier : (g.ev fence).kind = .sc ∨ (g.ev fence).kind = .dep
  live : k < (g.ev bottom).val
  read : g.atOp slot .rd (.buf (k % n)) (g.ev slot).val
  afterBottom : g.po bottom slot
  beforeCas : g.po slot r
  cas : CAS g r win k

/-- Empty and losing paths are stuttering steps on the owner's stack. -/
def Restores (g : Graph E) (n k : Nat) (w z : E) :=
  ∃ t, TakeHead g true k w t ∧ g.atOp z .wr .bottom (k+1) ∧ g.po t z ∧
    (k < (g.ev t).val ∨ ((g.ev t).val = k ∧
      ∃ s r, g.atOp s .rd (.buf (k % n)) (g.ev s).val ∧ g.po t s ∧ g.po s r ∧
        ((g.atOp r .rd .top (g.ev r).val ∧ (g.ev r).val ≠ k ∧ g.po r z) ∨
         ∃ win, CAS g r win k ∧ g.po win z)))

/-- Prefixes ending at completed owner operations. Each transition records
the previous and next bottom versions. A restore consumes two versions,
including the tentative decrement that a thief may observe. -/
inductive History (g : Graph E) (n : Nat) : E → Prop where
  | start {x} : g.atOp x .wr .bottom 1 → (g.ev x).ver = 0 → History g n x
  | push {x a s w p} : History g n x → Put g n .rel (g.ev x).val p a s w →
      g.po x a → (g.ev w).ver = (g.ev x).ver + 1 → History g n w
  | pop {x w t s k} : History g n x → (g.ev x).val = k+1 →
      Fast g n true k w t s → (g.ev w).ver = (g.ev x).ver + 1 → History g n w
  | undo {x w z k} : History g n x → (g.ev x).val = k+1 → Restores g n k w z →
      (g.ev w).ver = (g.ev x).ver + 1 → (g.ev z).ver = (g.ev w).ver + 1 → History g n z

/-- Coverage of the writes. Owner steps never interleave. Every speculative
decrement also has a completed prefix immediately before it. -/
structure Deque (g : Graph E) (n : Nat) : Prop where
  size : 0 < n
  owner : ∀ x, (g.ev x).kind.write = true → (g.ev x).loc = .bottom → (g.ev x).tid = 0
  tops : ∀ x, (g.ev x).kind.write = true → (g.ev x).loc = .top →
    ((g.ev x).ver = 0 ∧ (g.ev x).val = 1) ∨ ∃ r k, CAS g r x k
  bottom : ∀ x, (g.ev x).kind.write = true → (g.ev x).loc = .bottom →
    History g n x ∨ ∃ y, History g n y ∧ (g.ev x).ver = (g.ev y).ver + 1 ∧
      (g.ev y).val = (g.ev x).val + 1
  slots : ∀ s i, (g.ev s).kind.write = true → (g.ev s).loc = .buf i →
    (g.ev s).ver = 0 ∨ ∃ x a w, History g n x ∧ g.po x a ∧
      (g.ev w).ver = (g.ev x).ver + 1 ∧ Put g n .rel (g.ev x).val (g.ev s).val a s w

variable {n k p : Nat} {t f u s r w z : E}

private theorem topIndex (ok : WeakExec g) (q : Deque g n) (x : E)
    (wx : (g.ev x).kind.write = true) (lx : (g.ev x).loc = .top) :
    (g.ev x).val = (g.ev x).ver + 1 := by
  induction h : (g.ev x).ver using Nat.strongRecOn generalizing x with
  | ind m ih =>
    rcases q.tops x wx lx with ⟨v,l⟩ | ⟨y,i,cas⟩
    · omega
    have sem := ok.pair y x cas.pair
    obtain ⟨wr,loc,val,ver⟩ := ok.source y sem.2.1
    have := sem.2.2.2.2
    have := ih _ (by exact show (g.ev (g.src y)).ver < m from by omega)
      (g.src y) wr (loc.trans cas.read.2.1) rfl
    have := cas.read.2.2
    have := cas.write.2.2
    omega

theorem topRead (ok : WeakExec g) (q : Deque g n) (rd : (g.ev t).kind.read = true)
    (l : (g.ev t).loc = .top) : (g.ev t).val = (g.ev t).ver + 1 := by
  obtain ⟨wr,loc,val,ver⟩ := ok.source t rd
  rw [← val, topIndex ok q _ wr (loc.trans l), ver]

theorem cas_unique (ok : WeakExec g) (q : Deque g n) (one : CAS g a b k)
    (two : CAS g c d k) : b = d := by
  have h := ok.pair _ _ one.pair
  have i := ok.pair _ _ two.pair
  apply ok.unique _ _ h.2.2.1 i.2.2.1 (one.write.2.1.trans two.write.2.1.symm)
  have := topIndex ok q _ h.2.2.1 one.write.2.1
  have := topIndex ok q _ i.2.2.1 two.write.2.1
  have := one.write.2.2
  have := two.write.2.2
  omega

def Bottom (g : Graph E) (x : E) := (g.ev x).kind.write = true ∧ (g.ev x).loc = .bottom

theorem History.bot (h : History g n a) : Bottom g a := by
  cases h with
  | start op _ => exact ⟨by rw [op.1]; rfl,op.2.1⟩
  | push _ p _ _ => exact ⟨by rw [p.publish.1]; rfl,p.publish.2.1⟩
  | pop _ _ p _ => exact ⟨by rw [p.dec.1]; rfl,p.dec.2.1⟩
  | undo _ _ p _ _ =>
    obtain ⟨_,_,op,_⟩ := p
    exact ⟨by rw [op.1]; rfl,op.2.1⟩

theorem Reserve.bot (h : Reserve g k a) : Bottom g a :=
  ⟨by rw [h.dec.1]; rfl,h.dec.2.1⟩

theorem Put.bot (h : Put g n .rel k p a b c) : Bottom g c :=
  ⟨by rw [h.publish.1]; rfl,h.publish.2.1⟩

private theorem eqBottom (ok : WeakExec g) (x : Bottom g a) (y : Bottom g b)
    (eq : (g.ev a).ver = (g.ev b).ver) : a = b :=
  ok.unique _ _ x.1 y.1 (x.2.trans y.2.symm) eq

private theorem earlier (ok : WeakExec g) (q : Deque g n) (x : Bottom g a) (y : Bottom g b)
    (lt : (g.ev a).ver < (g.ev b).ver) : g.po a b := by
  have same := (q.owner a x.1 x.2).trans (q.owner b y.1 y.2).symm
  rcases Nat.lt_trichotomy (g.ev a).pc (g.ev b).pc with l | e | l
  · exact ⟨same,l⟩
  · cases ok.pcUnique _ _ same e
    exact (Nat.lt_irrefl _ lt).elim
  · have rev : g.po b a := ⟨same.symm,l⟩
    exact (Nat.not_le.mpr lt (ok.ordered rev.hb (y.2.trans x.2.symm))).elim

/-- The first later push cannot store its pointer inside the owner's
decrement, fence, top read, slot read sequence. -/
private theorem serial (ok : WeakExec g) (q : Deque g n) (m : Fast g n true k a b c)
    {j : Nat} (put : Put g n .rel j p t s w) (lt : (g.ev a).ver < (g.ev w).ver) :
    g.po c s := by
  have aw := earlier ok q m.toReserve.bot put.bot lt
  have same := aw.1.trans put.beforePub.1.symm
  have bs := m.beforeTop.1.symm.trans same
  have cs := m.afterTop.1.symm.trans bs
  obtain ⟨d,ad,sc,db⟩ := m.barrier rfl
  have ne : (g.ev a).pc ≠ (g.ev s).pc := by
    intro e
    have l := put.store.2.1
    rw [← ok.pcUnique a s same e,m.dec.2.1] at l
    contradiction
  have diff : ∀ x, (g.ev x).tid = (g.ev s).tid → (g.ev x).kind ≠ .wr →
      (g.ev x).pc ≠ (g.ev s).pc := by
    intro x eq h e
    exact h ((congrArg (fun y => (g.ev y).kind) (ok.pcUnique x s eq e)).trans put.store.1)
  have := diff b bs (by rw [m.topRead.1]; decide)
  have := diff c cs (by rw [m.read.1]; decide)
  have := diff d (ad.1.symm.trans same) (by rw [sc]; decide)
  have := m.adjacent rfl
  have := m.nextSlot
  have := put.adjacent
  exact ⟨cs,by have := ad.2; have := db.2; have := aw.2; omega⟩

/-- Version zero or the end of a fast take. -/
def Cut (g : Graph E) (n k v : Nat) :=
  v = 0 ∨ ∃ x y z, Fast g n true k x y z ∧ (g.ev x).ver = v

private theorem cut_undo (ok : WeakExec g) (cut : Cut g n k p)
    {j : Nat} (undo : Restores g n j a b) (pos : 0 < (g.ev a).ver) : (g.ev a).ver ≠ p := by
  intro e
  rcases cut with rfl | ⟨x,y,z,h,v⟩
  · omega
  obtain ⟨t,hd,_,_,branch⟩ := undo
  cases eqBottom ok hd.toReserve.bot h.toReserve.bot (e.trans v.symm)
  cases ok.pcUnique t y (hd.beforeTop.1.symm.trans h.beforeTop.1)
    ((hd.adjacent rfl).trans (h.adjacent rfl).symm)
  have := h.many
  have := hd.dec.2.2
  have := h.dec.2.2
  rcases branch with l | ⟨l,_⟩ <;> omega

/-- Discrete intermediate value lemma for increases of bottom. -/
private theorem rise (ok : WeakExec g) (q : Deque g n) (cut : Cut g n k p) (pos : 1 ≤ k)
    (x : Bottom g a) (high : k < (g.ev a).val) (after : p < (g.ev a).ver ∨ p = 0) :
    ∃ ptr check slot pub, Put g n .rel k ptr check slot pub ∧
      p < (g.ev pub).ver ∧ (g.ev pub).ver ≤ (g.ev a).ver := by
  suffices aux : ∀ y, History g n y → k < (g.ev y).val → p ≤ (g.ev y).ver →
      ∃ ptr check slot pub, Put g n .rel k ptr check slot pub ∧
        p < (g.ev pub).ver ∧ (g.ev pub).ver ≤ (g.ev y).ver by
    rcases q.bottom a x.1 x.2 with h | ⟨y,h,v,l⟩
    · exact aux a h high (by omega)
    obtain ⟨i,j,b,c,put,lo,hi⟩ := aux y h (by omega) (by omega)
    exact ⟨i,j,b,c,put,lo,by omega⟩
  intro y h
  induction h with
  | start op _ => have := op.2.2; omega
  | @push x d s w val h put _ v ih =>
    intro hi lo
    have := put.publish.2.2
    have bound : p < (g.ev w).ver := by
      rcases cut with rfl | ⟨u,t,b,m,l⟩
      · omega
      apply Classical.byContradiction; intro no
      cases eqBottom ok put.bot m.toReserve.bot (by omega)
      have := m.dec.2.2
      omega
    by_cases eq : (g.ev x).val = k
    · exact ⟨val,d,s,w,eq ▸ put,bound,Nat.le_refl _⟩
    obtain ⟨i,j,b,c,r,low,up⟩ := ih (by omega) (by omega)
    exact ⟨i,j,b,c,r,low,by omega⟩
  | @pop x w t s j h l m v ih =>
    intro hi lo
    have := m.dec.2.2
    have ne : p ≠ (g.ev w).ver := by
      rcases cut with rfl | ⟨u,_,_,fast,l⟩
      · omega
      intro eq
      cases eqBottom ok m.toReserve.bot fast.toReserve.bot (eq.symm.trans l.symm)
      have := fast.dec.2.2
      omega
    obtain ⟨i,j,b,c,r,low,up⟩ := ih (by omega) (by omega)
    exact ⟨i,j,b,c,r,low,by omega⟩
  | @undo x w z j h l m v v' ih =>
    intro hi lo
    have ne := cut_undo ok cut m (by omega)
    obtain ⟨_,_,op,_⟩ := m
    have := op.2.2
    have diff : p ≠ (g.ev z).ver := by
      rcases cut with rfl | ⟨u,_,_,fast,e⟩
      · omega
      intro eq
      cases eqBottom ok (show Bottom g z from ⟨by rw [op.1]; rfl,op.2.1⟩)
        fast.toReserve.bot (eq.symm.trans e.symm)
      have := fast.dec.2.2
      omega
    obtain ⟨i,j,b,c,r,low,up⟩ := ih (by omega) (by omega)
    exact ⟨i,j,b,c,r,low,by omega⟩

/-- Descending through k needs a *non-restoring* take. -/
private theorem fall (ok : WeakExec g) (x : Bottom g a) (high : k < (g.ev a).val)
    (h : History g n b) (low : (g.ev b).val ≤ k) (later : (g.ev a).ver ≤ (g.ev b).ver) :
    ∃ w t s, Fast g n true k w t s ∧ (g.ev a).ver < (g.ev w).ver := by
  induction h with
  | start op v =>
    cases eqBottom ok x (show Bottom g _ from ⟨by rw [op.1]; rfl,op.2.1⟩) (by omega)
    omega
  | push _ put _ v ih =>
    have ne : (g.ev a).ver ≠ _ := fun e => (Nat.not_le.mpr high)
      ((eqBottom ok x put.bot e).symm ▸ low)
    have := put.publish.2.2
    exact ih (by omega) (by omega)
  | @pop y w t s j h l m v ih =>
    have ne : (g.ev a).ver ≠ (g.ev w).ver := fun e => (Nat.not_le.mpr high)
      ((eqBottom ok x m.toReserve.bot e).symm ▸ low)
    have := m.dec.2.2
    by_cases eq : j = k
    · rw [eq] at m; exact ⟨w,t,s,m,by omega⟩
    exact ih (by omega) (by omega)
  | @undo y w z j h l m v v' ih =>
    obtain ⟨_,hd,op,_⟩ := m
    have ne : (g.ev a).ver ≠ (g.ev z).ver := fun e => (Nat.not_le.mpr high)
      ((eqBottom ok x (show Bottom g z from ⟨by rw [op.1]; rfl,op.2.1⟩) e).symm ▸ low)
    have := op.2.2
    have diff : (g.ev a).ver ≠ (g.ev w).ver := by
      intro e
      have eq := eqBottom ok x hd.toReserve.bot e
      have := hd.dec.2.2
      subst w; omega
    exact ih (by omega) (by omega)

/-- Portable two-fence proof, or the native acquire-load proof. -/
def OrderedThief (g : Graph E) (f : E) :=
  (g.ev f).kind = .sc ∨ ∃ ob, NativeOrder g ob

private theorem bottomRead (ok : WeakExec g) (h : Steal g n k t f u s r w) :
    Bottom g (g.src u) ∧ k < (g.ev (g.src u)).val ∧ (g.ev (g.src u)).ver = (g.ev u).ver := by
  obtain ⟨wr,l,v,i⟩ := ok.source u (by rw [h.second.1]; rfl)
  exact ⟨⟨wr,l.trans h.second.2.1⟩,v.symm ▸ h.live,i⟩

/-- Lemma 10's critical cycle. Both fr edges are derived from the values
observed by the participants. Only the portable branch uses the SC order. -/
theorem no_old_bottom (ok : WeakExec g) (q : Deque g n)
    (fast : Fast g n true k a b c) (steal : Steal g n k t f u s r w)
    (ord : OrderedThief g f) : (g.ev a).ver < (g.ev (g.src u)).ver := by
  obtain ⟨bot,hi,_⟩ := bottomRead ok steal
  rcases Nat.lt_trichotomy (g.ev a).ver (g.ev (g.src u)).ver with lt | eq | gt
  · exact lt
  · cases (eqBottom ok fast.toReserve.bot bot eq).symm
    have := fast.dec.2.2
    omega
  exfalso
  have rt : (g.ev t).kind.read = true := by rw [steal.first.1]; rfl
  have rb : (g.ev b).kind.read = true := by rw [fast.topRead.1]; rfl
  have fst := ok.source t rt
  have snd := ok.source b rb
  have old : (g.ev (g.src b)).ver < (g.ev (g.src t)).ver := by
    have := topRead ok q rt steal.first.2.1
    have := topRead ok q rb fast.topRead.2.1
    have := fast.many
    have := steal.first.2.2
    rw [fst.2.2.2,snd.2.2.2]; omega
  have frT : g.fr b (g.src t) := ⟨rb,snd.1,fst.1,
    (snd.2.1.trans fast.topRead.2.1).trans (fst.2.1.trans steal.first.2.1).symm,old⟩
  have frB : g.fr u a := ⟨by rw [steal.second.1]; rfl,bot.1,fast.toReserve.bot.1,
    bot.2.trans fast.dec.2.1.symm,gt⟩
  obtain ⟨d,ad,full,db⟩ := fast.barrier rfl
  rcases ord with sc | ⟨ob,hw⟩
  · obtain ⟨order,_,psc⟩ := ok.fences
    have i := psc d f full sc (.inr ⟨b,t,db.hb,.inr (.inr (.inr ⟨⟨rt,rfl⟩,.inr frT⟩)),
      steal.order₁.hb⟩)
    have j := psc f d sc full (.inr ⟨u,a,steal.order₂.hb,.inr (.inr (.inl frB)),ad.hb⟩)
    omega
  · rcases q.tops _ fst.1 (fst.2.1.trans steal.first.2.1) with ⟨e,_⟩ | ⟨y,i,cas⟩
    · omega
    have ext : g.ext u a := by
      unfold Graph.ext; rw [q.owner a fast.toReserve.bot.1 fast.dec.2.1]; exact steal.thief
    have := hw.full a d b ad full db
    have := hw.fromRead _ _ frT (.inr cas.write.1)
    have := hw.fromCas _ _ _ cas.pair cas.write.1 ⟨rt,rfl⟩ steal.first.1
    have := hw.acquire t u steal.first.1 (steal.order₁.trans steal.order₂)
    have := hw.fromRead _ _ frB (.inl ext)
    omega

private theorem published (ok : WeakExec g) (q : Deque g n)
    (steal : Steal g n k t f u s r w) {j : Nat} (put : Put g n .rel j p a b c)
    (le : (g.ev c).ver ≤ (g.ev (g.src u)).ver) : g.hb b u := by
  have bot := (bottomRead ok steal).1
  apply put.beforePub.hb.trans
  apply Graph.sw.hb
  refine ⟨put.publish.1,steal.second.1,?_⟩
  rcases Nat.eq_or_lt_of_le le with e | lt
  · exact .inl (eqBottom ok put.bot bot e).symm
  · exact .inr ⟨earlier ok q put.bot bot lt,put.bot.2.trans bot.2.symm⟩

private theorem separated (ok : WeakExec g) (fast : Fast g n true k a b c)
    (put : Put g n .rel k p t f u) (before : g.po c f)
    (read : g.atOp s .rd (.buf (k % n)) (g.ev s).val) (after : g.hb f s) :
    g.src c ≠ g.src s := by
  intro eq
  have rc : (g.ev c).kind.read = true := by rw [fast.read.1]; rfl
  have rs : (g.ev s).kind.read = true := by rw [read.1]; rfl
  have lo := ok.readBefore before.hb (fast.read.2.1.trans put.store.2.1.symm) rc
    (by rw [put.store.1]; rfl)
  have hi := ok.ordered after (put.store.2.1.trans read.2.1.symm)
  rw [← (ok.source _ rc).2.2.2,eq,(ok.source _ rs).2.2.2] at lo
  omega

theorem fast_steal (ok : WeakExec g) (q : Deque g n) (fast : Fast g n true k a b c)
    (steal : Steal g n k t f u s r w) (ord : OrderedThief g f) : g.src c ≠ g.src s := by
  have high := bottomRead ok steal
  have pos := topRead ok q (t := t) (by rw [steal.first.1]; rfl) steal.first.2.1
  have := steal.first.2.2
  obtain ⟨_,_,_,_,put,lo,hi⟩ := rise ok q (.inr ⟨a,b,c,fast,rfl⟩) (by omega)
    high.1 high.2.1 (.inl (no_old_bottom ok q fast steal ord))
  exact separated ok fast put (serial ok q fast put lo) steal.read
    ((published ok q steal put hi).trans steal.afterBottom.hb)

private theorem fast_owner (ok : WeakExec g) (q : Deque g n) (fast : Fast g n true k a b c)
    (later : TakeHead g true k w t) (slot : g.atOp s .rd (.buf (k % n)) (g.ev s).val)
    (po : g.po t s) (lt : (g.ev a).ver < (g.ev w).ver) : g.src c ≠ g.src s := by
  obtain ⟨y,op,_,v⟩ := later.load
  obtain ⟨wr,l,val,ver⟩ := ok.source y (by rw [op.1]; rfl)
  have bot : Bottom g (g.src y) := ⟨wr,l.trans op.2.1⟩
  have := op.2.2
  have ne : (g.ev a).ver ≠ (g.ev (g.src y)).ver := by
    intro e
    have d := fast.dec.2.2
    rw [eqBottom ok fast.toReserve.bot bot e] at d
    omega
  have := topRead ok q (t := b) (by rw [fast.topRead.1]; rfl) fast.topRead.2.1
  have := fast.many
  obtain ⟨_,_,_,_,put,lo,hi⟩ := rise ok q (k := k) (.inr ⟨a,b,c,fast,rfl⟩)
    (by omega) bot (by omega) (.inl (by omega))
  have pre := earlier ok q put.bot later.toReserve.bot (by omega)
  exact separated ok fast put (serial ok q fast put lo) slot
    (put.beforePub.trans (pre.trans (later.beforeTop.trans po))).hb

private theorem fast_last (ok : WeakExec g) (q : Deque g n) (fast : Fast g n true k a b c)
    (last : Last g n k w t s r u z) : g.src c ≠ g.src s := by
  rcases Nat.lt_trichotomy (g.ev a).ver (g.ev w).ver with lt | eq | gt
  · exact fast_owner ok q fast last.toTakeHead last.read last.afterTop lt
  · cases eqBottom ok fast.toReserve.bot last.toReserve.bot eq
    cases ok.pcUnique b t (fast.beforeTop.1.symm.trans last.beforeTop.1)
      ((fast.adjacent rfl).trans (last.adjacent rfl).symm)
    have := fast.many
    have := last.single
    omega
  have reset : Bottom g z := ⟨by rw [last.reset.1]; rfl,last.reset.2.1⟩
  have diff : (g.ev z).ver ≠ (g.ev a).ver := by
    intro e
    have v := last.reset.2.2
    rw [eqBottom ok reset fast.toReserve.bot e] at v
    have := fast.dec.2.2
    omega
  have := last.version
  have prec := earlier ok q reset fast.toReserve.bot (by omega)
  have := ok.ordered (last.afterCas.trans (prec.trans fast.beforeTop)).hb
    (last.cas.write.2.1.trans fast.topRead.2.1.symm)
  have := topIndex ok q _ (ok.pair _ _ last.cas.pair).2.2.1 last.cas.write.2.1
  have := topRead ok q (t := b) (by rw [fast.topRead.1]; rfl) fast.topRead.2.1
  have := last.cas.write.2.2
  have := fast.many
  omega

/-- Claim identity is the committing instruction. The generation of the
virtual index is the slot write, even when pointer values recur. -/
inductive Claim (g : Graph E) (n k : Nat) : E → E → Prop where
  | fast {a b c : E} : Fast g n true k a b c → Claim g n k a (g.src c)
  | last {w t s r u z : E} : Last g n k w t s r u z → Claim g n k u (g.src s)
  | steal {t f u s r w : E} : Steal g n k t f u s r w → OrderedThief g f → Claim g n k w (g.src s)

theorem weakChaseLev_no_double_claim (ok : WeakExec g) (q : Deque g n)
    (one : Claim g n k a c) (two : Claim g n k b d) (same : c = d) : a = b := by
  cases one with
  | @fast x y z h =>
    cases two with
    | @fast i j l m =>
      rcases Nat.lt_trichotomy (g.ev a).ver (g.ev b).ver with lt | eq | gt
      · exact (fast_owner ok q h m.toTakeHead m.read m.afterTop lt same).elim
      · exact eqBottom ok h.toReserve.bot m.toReserve.bot eq
      · exact (fast_owner ok q m h.toTakeHead h.read h.afterTop gt same.symm).elim
    | last m => exact (fast_last ok q h m same).elim
    | steal m o => exact (fast_steal ok q h m o same).elim
  | last h =>
    cases two with
    | fast m => exact (fast_last ok q m h same.symm).elim
    | last m | steal m _ => exact cas_unique ok q h.cas m.cas
  | steal h o =>
    cases two with
    | fast m => exact (fast_steal ok q m h o same.symm).elim
    | last m | steal m _ => exact cas_unique ok q h.cas m.cas

/-- An acquire of a higher top includes all intervening acqRel increments. -/
private theorem cas_chain (ok : WeakExec g) (q : Deque g n) (win : CAS g r w k)
    (read : g.atOp a .acq .top (g.ev a).val) (gt : k < (g.ev a).val) : g.hb w a := by
  induction m : (g.ev a).val using Nat.strongRecOn generalizing a with
  | ind i ih =>
    obtain ⟨wx,l,v,_⟩ := ok.source a (by rw [read.1]; rfl)
    rcases q.tops _ wx (l.trans read.2.1) with ⟨_,e⟩ | ⟨b,j,c⟩
    · have := topRead ok q (t := r) (ok.pair _ _ win.pair).2.1 win.read.2.1
      have := win.read.2.2
      omega
    have link : g.sw (g.src a) a := ⟨c.write.1,read.1,.inl rfl⟩
    have := c.write.2.2
    by_cases e : j = k
    · rw [e] at c; rw [cas_unique ok q win c]; exact link.hb
    have := c.read.2.2
    have prev := ih _ (show (g.ev b).val < i by omega) (a := b) ⟨c.read.1,c.read.2.1,rfl⟩ (by omega) rfl
    exact prev.trans ((ok.pair _ _ c.pair).1.hb.trans link.hb)

/-- A successful thief actually reads a published slot. A later refill of
the same index requires a crossing pop. A higher alias needs room, hence a
top observation past this thief's CAS. Both possibilities are ruled out. -/
theorem stolen_publication (ok : WeakExec g) (q : Deque g n) (h : Steal g n k t f u s r w)
    (ord : OrderedThief g f) :
    ∃ j check pub, Put g n .rel j (g.ev s).val check (g.src s) pub ∧ g.hb (g.src s) u := by
  obtain ⟨bot,hi,_⟩ := bottomRead ok h
  have pos := topRead ok q (t := t) (by rw [h.first.1]; rfl) h.first.2.1
  have := h.first.2.2
  obtain ⟨i,a,b,c,put,_,le⟩ := rise ok q (p := 0) (.inl rfl) (by omega) bot hi (.inr rfl)
  have lower := ok.ordered ((published ok q h put le).trans h.afterBottom.hb)
    (put.store.2.1.trans h.read.2.1.symm)
  have rd : (g.ev s).kind.read = true := by rw [h.read.1]; rfl
  obtain ⟨wr,l,v,ver⟩ := ok.source s rd
  rcases q.slots _ _ wr (l.trans h.read.2.1) with zero | ⟨x,y,z,hist,_,next,push⟩
  · have := put.fresh; omega
  rw [v] at push
  refine ⟨_,y,z,push,published ok q h push ?_⟩
  apply Classical.byContradiction
  intro later
  by_cases small : (g.ev x).val ≤ k
  · obtain ⟨_,_,_,fast,gt⟩ := fall ok bot hi hist small (by omega)
    have := no_old_bottom ok q fast h ord
    omega
  have same := Loc.buf.inj (push.store.2.1.symm.trans (l.trans h.read.2.1))
  have gap : k + n ≤ (g.ev x).val := by
    have m := Nat.mod_add_div (g.ev x).val n
    have l := Nat.mod_add_div k n
    have lt : k / n < (g.ev x).val / n := by
      apply Nat.lt_of_not_ge
      intro rev
      have := Nat.mul_le_mul_left n rev
      omega
    have := Nat.mul_le_mul_left n lt
    rw [Nat.mul_succ] at this
    omega
  have := push.room
  have chain := cas_chain ok q h.cas push.check (by omega)
  have path := h.beforeCas.hb.trans ((ok.pair _ _ h.cas.pair).1.hb.trans
    (chain.trans push.beforeSlot.hb))
  have := ok.readBefore path l.symm rd wr
  omega

/-- The initialization contract is quantified over puts, not reads.
The result also rules out *any* coherence-older field source. -/
theorem weakChaseLev_payload_initialized (ok : WeakExec g) (q : Deque g n)
    (h : Steal g n k t f u s r w) (ord : OrderedThief g f)
    {offset : Nat} (field : g.atOp d .plainR (.field (g.ev s).val offset) (g.ev d).val)
    (consume : g.po w d)
    (init : ∀ j check slot pub, Put g n .rel j (g.ev s).val check slot pub →
      ∃ x value, InitPayload g x slot (g.ev s).val offset value) :
    ∃ x value, InitPayload g x (g.src s) (g.ev s).val offset value ∧
      g.hb x d ∧ ¬g.co (g.src d) x := by
  obtain ⟨_,_,_,put,path⟩ := stolen_publication ok q h ord
  obtain ⟨x,v,i⟩ := init _ _ _ _ put
  have hb := i.2.hb.trans (path.trans (h.afterBottom.trans
    (h.beforeCas.trans ((ok.pair _ _ h.cas.pair).1.trans consume))).hb)
  exact ⟨x,v,i,hb,ok.noStale hb (i.1.2.1.trans field.2.1.symm) (by rw [field.1]; rfl)⟩

end ChaseLev
export ChaseLev (weakChaseLev_no_double_claim weakChaseLev_payload_initialized)
end Sinter.Memory.Protocol
