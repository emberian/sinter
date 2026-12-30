/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.CatRelations

/-!
Podkopaev, Lahav and Vafeiadis, POPL 2019, §3. Initialization writes are
explicit events. Byte projection replaces equality of scalar locations for
communication. A release sequence follows a single byte throughout.
`ImmCore` corresponds to Definition 3.11, `ImmConsistent` adds the stronger
RC11 no-thin-air condition discussed in §5. SC accesses carry acquire/release
semantics here. The paper's partial SC order is on SC *fences*.
-/
set_option autoImplicit false
namespace Sinter.Memory

abbrev Cell := Nat
inductive Width where
  | b1 | b2 | b4 | b8 | b16
  deriving DecidableEq, Repr

def Width.bytes : Width → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8 | .b16 => 16

inductive Mode where
  | Plain | Relaxed | Acquire | Release | AcqRel | SeqCst
  deriving DecidableEq, Repr

inductive Kind where
  | read | write | FenceAcq | FenceRel | FenceAcqRel | FenceSeqCst
  | dmbLd | dmbSt | dsb | isb | dc | ic | guard
  deriving DecidableEq, Repr

structure Event where
  tid : Nat
  kind : Kind
  mode : Mode := .Relaxed
  addr : Nat := 0
  width : Width := .b1
  value : Nat := 0

def Event.byteWidth (e : Event) : Nat := e.width.bytes
def Event.covers (e : Event) (c : Cell) : Prop := e.addr ≤ c ∧ c < e.addr + e.byteWidth
def Event.byte (e : Event) (c : Cell) : UInt8 :=
  (e.value >>> (8 * (c - e.addr))).toUInt8

/-- Serial numbers implement strict thread order. The two numeric maps
are independent per byte. `src` is used only for covered read bytes. -/
structure ImmExec (E : Type) where
  ev : E → Event
  sn : E → Nat
  src : Cell → E → E
  mo : Cell → E → Nat
  rmw : Rel E := Rel.empty
  data : Rel E := Rel.empty
  addr : Rel E := Rel.empty
  ctrl : Rel E := Rel.empty
  casdep : Rel E := Rel.empty
  strong : ESet E := fun _ => False

variable {E : Type}
namespace ImmExec
variable (g : ImmExec E)

def isK (k : Kind) : ESet E := fun i => (g.ev i).kind = k
abbrev R := g.isK .read
abbrev W := g.isK .write
abbrev SC := g.isK .FenceSeqCst
def FA : ESet E := g.isK .FenceAcq ∪ g.isK .FenceAcqRel ∪ g.SC
def FL : ESet E := g.isK .FenceRel ∪ g.isK .FenceAcqRel ∪ g.SC
def F : ESet E := g.FA ∪ g.FL
def A : ESet E := fun i => g.R i ∧ ((g.ev i).mode = .Acquire ∨
  (g.ev i).mode = .AcqRel ∨ (g.ev i).mode = .SeqCst)
def L : ESet E := fun i => g.W i ∧ ((g.ev i).mode = .Release ∨
  (g.ev i).mode = .AcqRel ∨ (g.ev i).mode = .SeqCst)
def Rex : ESet E := fun i => ∃ j, g.rmw i j
def Wex : ESet E := fun j => ∃ i, g.rmw i j
def same : Rel E := fun i j => (g.ev i).tid = (g.ev j).tid
def po : Rel E := fun i j => g.same i j ∧ g.sn i < g.sn j
def internal (r : Rel E) : Rel E := r ∩ g.same
def external (r : Rel E) : Rel E := r \ g.same
def Read (c : Cell) : ESet E := fun i => g.R i ∧ (g.ev i).covers c
def Write (c : Cell) : ESet E := fun i => g.W i ∧ (g.ev i).covers c
def touch (c : Cell) : ESet E := g.Read c ∪ g.Write c
def loc (c : Cell) : Rel E := g.touch c ×ˢ g.touch c
def rfAt (c : Cell) : Rel E := fun w r => g.Read c r ∧ g.src c r = w
def coAt (c : Cell) : Rel E := fun w v => g.Write c w ∧ g.Write c v ∧ g.mo c w < g.mo c v
def frAt (c : Cell) : Rel E := (g.rfAt c) ⁻¹ʳ ⨾ g.coAt c
def caAt (c : Cell) : Rel E := g.frAt c ∪ g.coAt c
def comAt (c : Cell) : Rel E := g.caAt c ∪ g.rfAt c
def someByte (r : Cell → Rel E) : Rel E := fun i j => ∃ c, r c i j
def rf := someByte g.rfAt
def co := someByte g.coAt
def fr := someByte g.frAt
def rfe := g.external g.rf
def rfi := g.internal g.rf
def fre := g.external g.fr
def coe := g.external g.co
def coi := g.internal g.co
def obs : Rel E := g.rfe ∪ g.fre ∪ g.coe

/-- Acyclicity is checked separately for each byte. Concatenating edges
on distinct bytes here would incorrectly exploit transitivity of overlap. -/
def localOrder (c : Cell) : Rel E := (g.po ∩ g.loc c) ∪ g.comAt c
def Internal : Prop := ∀ c, Acyclic (g.localOrder c)
def Atomic : Prop := ∀ ⦃r w⦄, g.rmw r w → ∀ c,
  ¬(g.external (g.frAt c) ⨾ g.external (g.coAt c)) r w

structure Shape : Prop where
  serial : ∀ ⦃i j⦄, g.same i j → g.sn i = g.sn j → i = j
  total : ∀ c i j, g.Write c i → g.Write c j → g.mo c i = g.mo c j → i = j
  pair : ∀ ⦃r w⦄, g.rmw r w → g.R r ∧ g.W w ∧ (g.ev r).addr = (g.ev w).addr ∧
    (g.ev r).width = (g.ev w).width ∧ g.po r w ∧ ¬(g.po ⨾ g.po) r w
  dep : ∀ ⦃i j⦄, (g.data ∪ g.addr ∪ g.ctrl ∪ g.casdep) i j → g.R i ∧ g.po i j
  strongWrite : ∀ ⦃w⦄, g.strong w → g.Wex w

structure WF : Prop extends g.Shape where
  reads : ∀ c r, g.Read c r → g.Write c (g.src c r) ∧
    (g.ev (g.src c r)).byte c = (g.ev r).byte c

def ww (c : Cell) : Rel E := g.po ∩ (g.Write c ×ˢ g.Write c)
def link (c : Cell) : Rel E := (g.ww c).opt ⨾ g.rfAt c ⨾ g.rmw
def rs (c : Cell) : Rel E := fun w v => g.Write c w ∧ g.Write c v ∧
  (g.ww c w v ∨ ((g.link c) ＊ʳ) w v)
def releaseHead : Rel E := fun x w => (x = w ∧ g.L w) ∨ (g.FL x ∧ g.po x w)
def release (c : Cell) : Rel E := g.releaseHead ⨾ g.rs c
def tailRf (c : Cell) : Rel E := g.internal (g.rfAt c) ∪
  ((g.ww c).opt ⨾ g.external (g.rfAt c))
def acquireTail : Rel E := fun r y => (r = y ∧ g.A r) ∨ (g.po r y ∧ g.FA y)
def sw := someByte fun c => g.release c ⨾ g.tailRf c ⨾ g.acquireTail
def hb : Rel E := (g.po ∪ g.sw) ⁺ʳ
def ecoAt (c : Cell) : Rel E := g.comAt c ∪ (g.caAt c ⨾ g.rfAt c)
def eco := someByte g.ecoAt

def deps : Rel E := g.data ∪ g.ctrl ∪ (g.addr ⨾ g.po.opt) ∪ g.casdep ∪ (⟦g.Rex⟧ ⨾ g.po)
def ppo : Rel E := fun i j => g.R i ∧ g.W j ∧ ((g.deps ∪ g.rfi) ⁺ʳ) i j
def bob : Rel E := fun i j => g.po i j ∧
  (g.L j ∨ g.A i ∨ g.F i ∨ g.F j ∨ (g.L i ∧ g.W j ∧ ∃ c, g.loc c i j))
def detour : Rel E := (someByte fun c => g.external (g.coAt c) ⨾ g.external (g.rfAt c)) ∩ g.po
def psc : Rel E := fun i j => g.SC i ∧ g.SC j ∧ (g.hb ⨾ g.eco ⨾ g.hb) i j
def ar : Rel E := g.rfe ∪ g.bob ∪ g.ppo ∪ g.detour ∪ g.psc ∪
  (g.po ∩ (g.strong ×ˢ g.W))
def causality : Rel E := g.po ∪ g.rf
def Coherent : Prop := Irreflexive (g.hb ⨾ g.eco.opt)

variable {g : ImmExec E} {x y z : E}
theorem po_trans (a : g.po x y) (b : g.po y z) : g.po x z :=
  ⟨Eq.trans a.1 b.1, Nat.lt_trans a.2 b.2⟩
theorem po_irrefl (a : g.po x x) : False := Nat.lt_irrefl _ a.2
theorem hb_po (a : g.po x y) : g.hb x y := .single (.inl a)
theorem hb_trans (a : g.hb x y) (b : g.hb y z) : g.hb x z := Relation.TransGen.trans a b

theorem WF.rf {c : Cell} (wf : g.WF) (h : g.rfAt c x y) :
    g.Write c x ∧ (g.ev x).byte c = (g.ev y).byte c :=
  h.2 ▸ wf.reads c y h.1

theorem WF.co_total (wf : g.WF) {c : Cell} (u : g.Write c x) (v : g.Write c y)
    (ne : x ≠ y) : g.coAt c x y ∨ g.coAt c y x := by
  rcases Nat.lt_trichotomy (g.mo c x) (g.mo c y) with l|l|l
  · exact .inl ⟨u,v,l⟩
  · exact False.elim (ne (wf.total c x y u v l))
  · exact .inr ⟨v,u,l⟩

theorem rf_unique {c : Cell} (p : g.rfAt c x z) (q : g.rfAt c y z) : x = y :=
  p.2.symm.trans q.2

theorem WF.com_loc (wf : g.WF) {c : Cell} (h : g.comAt c x y) : g.loc c x y := by
  rcases h with ((⟨w,f,e⟩|e)|e)
  · exact ⟨.inl f.1,.inr e.2.1⟩
  · exact ⟨.inr e.1,.inr e.2.1⟩
  · exact ⟨.inr (wf.rf e).1,.inl e.1⟩

theorem Internal.local_po (h : g.Internal) (wf : g.WF) {c : Cell}
    (com : g.comAt c x y) (s : g.same x y) : g.po x y := by
  refine ⟨s, ?_⟩
  rcases Nat.lt_trichotomy (g.sn x) (g.sn y) with p|p|p
  · exact p
  · obtain rfl := wf.serial s p
    exact False.elim ((h c).one (.inr com))
  · have l := wf.com_loc com
    exact False.elim ((h c).two (.inr com) (.inl ⟨⟨Eq.symm s,p⟩,l.2,l.1⟩))

theorem Internal.rfi_po (h : g.Internal) (wf : g.WF) : g.rfi.Sub g.po :=
  fun _ _ ⟨⟨_,e⟩,s⟩ => h.local_po wf (.inr e) s

theorem Internal.ww_co (h : g.Internal) (wf : g.WF) {c : Cell} (p : g.ww c x y) :
    g.coAt c x y := by
  refine ⟨p.2.1,p.2.2,?_⟩
  rcases Nat.lt_trichotomy (g.mo c x) (g.mo c y) with e|e|e
  · exact e
  · obtain rfl := wf.total c x y p.2.1 p.2.2 e
    exact False.elim (po_irrefl p.1)
  · exact False.elim ((h c).two (.inl ⟨p.1,.inr p.2.1,.inr p.2.2⟩)
      (.inr (.inl (.inr ⟨p.2.2,p.2.1,e⟩))))

theorem Internal.ppo_po (h : g.Internal) (wf : g.WF) : g.ppo.Sub g.po := by
  have step : (g.deps ∪ g.rfi).Sub g.po := by
    intro i j e
    rcases e with (((((a|a)|⟨k,b,p⟩)|a)|⟨k,⟨rfl,_⟩,p⟩)|f)
    · exact (wf.dep (.inl (.inl (.inl a)))).2
    · exact (wf.dep (.inl (.inr a))).2
    · have q := (wf.dep (.inl (.inl (.inr b)))).2
      rcases p with rfl|p
      · exact q
      · exact po_trans q p
    · exact (wf.dep (.inr a)).2
    · exact p
    · exact h.rfi_po wf f
  intro i j e
  have path := e.2.2
  clear e
  induction path with
  | single a => exact step a
  | tail _ a ih => exact po_trans ih (step a)

theorem direct_sw {c : Cell} (wf : g.WF) (l : g.L x) (a : g.A y) (f : g.rfAt c x y) :
    g.sw x y := by
  have w := (wf.rf f).1
  refine ⟨c,x,⟨x,.inl ⟨rfl,l⟩,w,w,.inr (.inl rfl)⟩,y,?_,.inl ⟨rfl,a⟩⟩
  by_cases s : g.same x y
  · exact .inl ⟨f,s⟩
  · exact .inr ⟨x,.inl rfl,f,s⟩

end ImmExec

structure ImmCore (g : ImmExec E) : Prop where
  wf : g.WF
  coherent : g.Coherent
  atomic : g.Atomic
  arbitration : Acyclic g.ar

structure ImmConsistent (g : ImmExec E) : Prop extends ImmCore g where
  noThinAir : Acyclic g.causality

/-! ## Shared hardware-to-IMM proof

An order is a strict partial order on machine events. These obligations are
local instruction orderings, visibility and SC-fence orderings. In particular
they do not assume hb, psc, arbitration, or source consistency. -/
namespace ImmExec
variable {g : ImmExec E} {o : Rel E} {x y z : E}

structure Ordered (g : ImmExec E) (o : Rel E) : Prop where
  wf : g.WF
  loc : g.Internal
  atom : g.Atomic
  trans : ∀ ⦃i j k⦄, o i j → o j k → o i k
  irrefl : Irreflexive o
  observe : g.obs.Sub o
  write : g.co.Sub o
  acq : ∀ ⦃i j⦄, g.A i → g.po i j → o i j
  rel : ∀ ⦃i j⦄, g.po i j → g.L j → o i j
  af : ∀ ⦃r f j⦄, g.R r → g.po r f → g.FA f → g.po.opt f j → o r j
  lf : ∀ ⦃i f w⦄, g.po.opt i f → g.FL f → g.po f w → g.W w → o i w
  exacq : ∀ ⦃w r⦄, g.Wex w → g.rfi w r → g.A r → o w r
  exf : ∀ ⦃w f j⦄, g.Wex w → g.po w f → g.FA f → g.po.opt f j → o w j
  fullL : ∀ ⦃i j⦄, g.SC i → g.po i j → o i j
  fullR : ∀ ⦃i j⦄, g.po i j → g.SC j → o i j

theorem co_trans {c : Cell} (p : g.coAt c x y) (q : g.coAt c y z) : g.coAt c x z :=
  ⟨p.1,q.2.1,Nat.lt_trans p.2.2 q.2.2⟩

theorem Internal.link_co (h : g.Internal) (wf : g.WF) {c : Cell} (e : g.link c x y) :
    g.coAt c x y ∧ g.Wex y := by
  obtain ⟨w,p,r,f,m⟩ := e
  obtain ⟨_,wy,a,b,t,_⟩ := wf.pair m
  have yw : g.Write c y := ⟨wy,by
    have v := f.1.2
    unfold Event.covers Event.byteWidth at *
    rw [← a, ← b]
    exact v⟩
  have ww := (wf.rf f).1
  have u : g.mo c w < g.mo c y := by
    have bad : ¬g.coAt c y w := fun q =>
      h c _ (.tail (.tail (.single (.inr (.inl (.inr q)))) (.inr (.inr f)))
        (.inl ⟨t,.inl f.1,.inr yw⟩))
    rcases Nat.lt_trichotomy (g.mo c w) (g.mo c y) with l|l|l
    · exact l
    · obtain rfl := wf.total c w y ww yw l
      exact False.elim ((h c).two (.inr (.inr f)) (.inl ⟨t,.inl f.1,.inr yw⟩))
    · exact False.elim (bad ⟨yw,ww,l⟩)
  refine ⟨?_,r,m⟩
  rcases p with rfl|p
  · exact ⟨ww,yw,u⟩
  · exact co_trans (h.ww_co wf p) ⟨ww,yw,u⟩

theorem Internal.rs_co (h : g.Internal) (wf : g.WF) {c : Cell} (e : g.rs c x y) :
    (g.coAt c).opt x y ∧ (g.same x y ∨ g.Wex y) := by
  rcases e.2.2 with p | (p|p)
  · exact ⟨.inr (h.ww_co wf p),.inl p.1.1⟩
  · subst y; exact ⟨.inl rfl,.inl rfl⟩
  · clear e
    suffices g.coAt c x y ∧ g.Wex y from ⟨.inr this.1,.inr this.2⟩
    induction p with
    | single a => exact h.link_co wf a
    | tail _ a ih =>
      have q := h.link_co wf a
      exact ⟨co_trans ih.1 q.1,q.2⟩

def bridge (g : ImmExec E) (o : Rel E) : Rel E :=
  fun x y => ∀ ⦃a b⦄, g.po.opt a x → g.po.opt y b → o a b

theorem po_pre (a : g.po.opt x y) (b : g.po y z) : g.po x z := by
  rcases a with rfl|a
  · exact b
  · exact po_trans a b

theorem po_post (a : g.po x y) (b : g.po.opt y z) : g.po x z := by
  rcases b with rfl|b
  · exact a
  · exact po_trans a b

namespace Ordered
variable (h : g.Ordered o)
include h

theorem lead {a w v : E} (p : g.po.opt a x) (l : g.releaseHead x w) (ww : g.W w)
    {c : Cell} (q : (g.coAt c).opt w v) (e : o v y) : o a y := by
  have u : o w y := by
    rcases q with rfl|q
    · exact e
    · exact h.trans (h.write ⟨c,q⟩) e
  rcases l with ⟨rfl,l⟩|⟨f,t⟩
  · rcases p with rfl|p
    · exact u
    · exact h.trans (h.rel p l) u
  · exact h.trans (h.lf p f t ww) u

theorem trail {b r : E} (p : g.po.opt y b) (a : g.acquireTail r y) (rr : g.R r)
    (e : o x r) : o x b := by
  rcases a with ⟨rfl,a⟩|⟨t,f⟩
  · rcases p with rfl|p
    · exact e
    · exact h.trans e (h.acq a p)
  · exact h.trans e (h.af rr t f p)

theorem sw_cases (s : g.sw x y) : g.po x y ∨ g.bridge o x y := by
  obtain ⟨c,v,⟨w,l,rs⟩,r,f,a⟩ := s
  obtain ⟨co,m⟩ := h.loc.rs_co h.wf rs
  rcases f with ⟨f,same⟩|⟨t,q,f,ext⟩
  · have pr := h.loc.local_po h.wf (.inr f) same
    rcases m with same'|ex
    · left
      have wv : g.po.opt w v := by
        rcases co with e|e
        · exact .inl e
        · exact .inr (h.loc.local_po h.wf (.inl (.inr e)) same')
      have u : g.po w r := po_pre wv pr
      have t : g.po x r := by
        rcases l with ⟨rfl,_⟩|⟨_,p⟩
        · exact u
        · exact po_trans p u
      rcases a with ⟨rfl,_⟩|⟨p,_⟩
      · exact t
      · exact po_trans t p
    · right
      intro i j p q
      apply h.lead p l rs.1.1 co
      rcases a with ⟨rfl,ac⟩|⟨t,fa⟩
      · exact h.trail q (.inl ⟨rfl,ac⟩) f.1.1 (h.exacq ex ⟨⟨c,f⟩,same⟩ ac)
      · exact h.exf ex (po_trans pr t) fa q
  · right
    intro i j u b
    apply h.lead u l rs.1.1 co
    have edge := h.trail b a f.1.1 (h.observe (.inl (.inl ⟨⟨c,f⟩,ext⟩)))
    rcases q with rfl|q
    · exact edge
    · exact h.trans (h.write ⟨c,h.loc.ww_co h.wf q⟩) edge

theorem hb_cases (p : g.hb x y) : g.po x y ∨ g.bridge o x y := by
  have step {i j} (e : (g.po ∪ g.sw) i j) : g.po i j ∨ g.bridge o i j :=
    e.elim Or.inl h.sw_cases
  induction p with
  | single e => exact step e
  | tail _ e ih =>
    rcases ih with u|u <;> rcases step e with v|v
    · exact .inl (po_trans u v)
    · exact .inr fun _ _ a b => v (.inr (po_pre a u)) b
    · exact .inr fun _ _ a b => u a (.inr (po_post v b))
    · exact .inr fun _ _ a b => h.trans (u a (.inl rfl)) (v (.inl rfl) b)

theorem hb_irrefl : Irreflexive g.hb := by
  intro i e
  rcases h.hb_cases e with p|b
  · exact po_irrefl p
  · exact h.irrefl i (b (.inl rfl) (.inl rfl))

theorem com_cases {c : Cell} (e : g.comAt c x y) : g.po x y ∨ o x y := by
  by_cases s : g.same x y
  · exact .inl (h.loc.local_po h.wf e s)
  right
  apply h.observe
  rcases e with ((f|f)|f)
  · exact .inl (.inr ⟨⟨c,f⟩,s⟩)
  · exact .inr ⟨⟨c,f⟩,s⟩
  · exact .inl (.inl ⟨⟨c,f⟩,s⟩)

theorem coherent : g.Coherent := by
  have one {i j c} (a : g.hb i j) (e : g.comAt c j i) : False := by
    rcases h.hb_cases a with p|b
    · have l := h.wf.com_loc e
      exact (h.loc c).two (.inl ⟨p,l.2,l.1⟩) (.inr e)
    · rcases h.com_cases e with u|u
      · exact h.irrefl i (b (.inl rfl) (.inr u))
      · exact h.irrefl i (h.trans (b (.inl rfl) (.inl rfl)) u)
  rintro i ⟨j,a,(rfl|⟨c,e|⟨k,d,f⟩⟩)⟩
  · exact h.hb_irrefl _ a
  · exact one a e
  · rcases h.com_cases (.inl d) with u|u
    · exact one (hb_trans a (hb_po u)) (.inr f)
    rcases h.com_cases (.inr f) with v|v
    · exact one (hb_trans (hb_po v) a) (.inl d)
    rcases h.hb_cases a with p|b
    · have l := h.wf.com_loc (.inl d)
      have m := h.wf.com_loc (.inr f)
      exact h.loc c _ (.tail (.tail (.single (.inl ⟨p,m.2,l.1⟩)) (.inr (.inl d))) (.inr (.inr f)))
    · exact h.irrefl i (h.trans (b (.inl rfl) (.inl rfl)) (h.trans u v))

theorem scOut (s : g.SC x) (p : g.hb x y) : o x y := by
  rcases h.hb_cases p with p|b
  · exact h.fullL s p
  · exact b (.inl rfl) (.inl rfl)
theorem scIn (s : g.SC y) (p : g.hb x y) : o x y := by
  rcases h.hb_cases p with p|b
  · exact h.fullR p s
  · exact b (.inl rfl) (.inl rfl)

theorem psc_order : g.psc.Sub o := by
  rintro i j ⟨s,t,u,p,v,⟨c,e⟩,q⟩
  have one {a b} (x : g.hb i a) (e : g.comAt c a b) (y : g.hb b j) : o i j := by
    rcases h.com_cases e with z|z
    · exact h.scOut s (hb_trans (hb_trans x (hb_po z)) y)
    · exact h.trans (h.scOut s x) (h.trans z (h.scIn t y))
  rcases e with e|⟨m,d,f⟩
  · exact one p e q
  rcases h.com_cases (.inl d) with a|a
  · exact one (hb_trans p (hb_po a)) (.inr f) q
  rcases h.com_cases (.inr f) with b|b
  · exact one p (.inl d) (hb_trans (hb_po b) q)
  exact h.trans (h.scOut s p) (h.trans a (h.trans b (h.scIn t q)))

end Ordered
/-- A cycle of po, rf and psc can be compressed to the jumps between
threads. Only read-to-write program order is needed between rf jumps. -/
def jumps (g : ImmExec E) : Rel E := g.po ∪ g.rfe ∪ g.psc
def segment (g : ImmExec E) (o : Rel E) : Rel E := fun i j =>
  ∃ a b, g.po.opt i a ∧ (g.W a ∨ g.SC a) ∧ o a b ∧ (g.R b ∨ g.SC b) ∧ g.po.opt b j

theorem Ordered.strengthen (h : g.Ordered o)
    (rw : ∀ ⦃i j⦄, g.R i → g.po i j → g.W j → o i j) : ImmConsistent g := by
  have connect {i j} (a : g.R i ∨ g.SC i) (p : g.po i j) (b : g.W j ∨ g.SC j) : o i j := by
    rcases a with a|a
    · exact b.elim (rw a p) (h.fullR p)
    · exact h.fullL a p
  have simple {i j} (e : g.jumps i j) :
      g.po i j ∨ ((g.W i ∨ g.SC i) ∧ o i j ∧ (g.R j ∨ g.SC j)) := by
    rcases e with (p|f)|s
    · exact .inl p
    · obtain ⟨c,rf⟩ := f.1
      exact .inr ⟨.inl (h.wf.rf rf).1.1,h.observe (.inl (.inl f)),.inl rf.1.1⟩
    · exact .inr ⟨.inr s.1,h.psc_order s,.inr s.2.1⟩
  have span {i j} (p : (g.jumps ⁺ʳ) i j) : g.po i j ∨ g.segment o i j := by
    induction p with
    | single e =>
      rcases simple e with a|⟨a,b,c⟩
      · exact .inl a
      · exact .inr ⟨_,_,.inl rfl,a,b,c,.inl rfl⟩
    | tail _ e ih =>
      rcases ih with p|⟨x,y,u,w,d,r,q⟩ <;> rcases simple e with v|⟨a,b,c⟩
      · exact .inl (po_trans p v)
      · exact .inr ⟨_,_,.inr p,a,b,c,.inl rfl⟩
      · exact .inr ⟨_,_,u,w,d,r,.inr (po_pre q v)⟩
      · rcases q with rfl|q
        · exact .inr ⟨_,_,u,w,h.trans d b,c,.inl rfl⟩
        · exact .inr ⟨_,_,u,w,h.trans d (h.trans (connect r q a) b),c,.inl rfl⟩
  have ac : Acyclic g.jumps := by
    intro i p
    rcases span p with q|⟨x,y,u,w,d,r,q⟩
    · exact po_irrefl q
    have back : g.po.opt y x := by
      rcases u with rfl|u
      · exact q
      · exact .inr (po_pre q u)
    rcases back with rfl|back
    · exact h.irrefl _ d
    · exact h.irrefl _ (h.trans d (connect r back w))
  refine ⟨⟨h.wf,h.coherent,h.atom,ac.mono ?_⟩,ac.mono ?_⟩
  · intro i j e
    rcases e with (((((f|b)|p)|d)|s)|a)
    · exact .inl (.inr f)
    · exact .inl (.inl b.1)
    · exact .inl (.inl (h.loc.ppo_po h.wf p))
    · exact .inl (.inl d.2)
    · exact .inr s
    · exact .inl (.inl a.1)
  · intro i j e
    rcases e with p|f
    · exact .inl (.inl p)
    by_cases s : g.same i j
    · exact .inl (.inl (h.loc.rfi_po h.wf ⟨f,s⟩))
    · exact .inl (.inr ⟨f,s⟩)

end ImmExec
end Sinter.Memory
