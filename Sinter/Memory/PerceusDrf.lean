/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.Imm

/-! Perceus payload ownership, publication and adjacent local scheduling.
A reference count describes a phase. It does not by itself certify the
absence of aliases. The ownership obligation ranges over *all* events
touching the byte, including initialization and overlapping wider stores. -/

set_option autoImplicit false
namespace Sinter.Memory
open ImmExec
variable {E : Type} {g : ImmExec E} {c : Cell} {i j : E}

def Plain (g : ImmExec E) (i : E) := (g.ev i).mode = .Plain

def Race (g : ImmExec E) (c : Cell) (i j : E) : Prop :=
  i ≠ j ∧ g.touch c i ∧ g.touch c j ∧ (g.W i ∨ g.W j) ∧
  (Plain g i ∨ Plain g j) ∧ ¬g.hb i j ∧ ¬g.hb j i

def Latest (g : ImmExec E) (c : Cell) (r w : E) : Prop :=
  g.Write c w ∧ g.hb w r ∧ ∀ v, g.Write c v → g.hb v r → v = w ∨ g.hb v w

namespace Perceus

/-- Count zero means permanently shared. A lease is the private slab case.
The phase begins at allocation or an acquiring handoff. -/
structure Owner (g : ImmExec E) (c : Cell) where
  tid : Nat
  rc : Nat
  lease : Bool
  exclusive : rc = 1 ∨ lease = true
  localAccess : ∀ ⦃e⦄, g.touch c e → (g.ev e).tid = tid

/-- The acquiring read can feed an address dependency. For an IMM hb
claim it must still acquire, directly or via an acquire fence. -/
def acquired (g : ImmExec E) (pub e : E) : Prop :=
  ∃ flag r, g.rfAt flag pub r ∧
    ((g.A r ∧ g.po r e) ∨ (∃ f, g.po r f ∧ g.FA f ∧ g.po f e))

structure Frozen (g : ImmExec E) (c : Cell) where
  rc : Nat
  shared : rc = 0 ∨ 1 < rc
  pub : E
  release : g.L pub
  constructed : ∀ ⦃w⦄, g.Write c w → g.po w pub
  readers : ∀ ⦃r⦄, g.Read c r → g.same r pub ∨ acquired g pub r

/-- A lifetime may also transfer exclusive ownership. Consecutive phases
synchronize via release and acquire, independently of the payload address. -/
inductive Phase (g : ImmExec E) (c : Cell) : Prop where
  | privateSlot (o : Owner g c)
  | immutable (o : Frozen g c)
  | handoff (pub : E) (rel : g.L pub) (owner : Nat)
      (access : ∀ ⦃i⦄, g.touch c i → g.po i pub ∨
        ((g.ev i).tid = owner ∧ acquired g pub i))

def Discipline (g : ImmExec E) : Prop :=
  ∀ c i, g.touch c i → Plain g i → Phase g c

theorem publication (wf : g.WF) (l : g.L i) (h : acquired g i j) : g.hb i j := by
  obtain ⟨flag,r,f,(⟨a,p⟩|⟨b,u,t,p⟩)⟩ := h
  · exact hb_trans (.single (.inr (direct_sw wf l a f))) (hb_po p)
  · have w := (wf.rf f).1
    have s : g.sw i b := by
      refine ⟨flag,i,⟨i,.inl ⟨rfl,l⟩,w,w,.inr (.inl rfl)⟩,r,?_,.inr ⟨u,t⟩⟩
      by_cases same : g.same i r
      · exact .inl ⟨f,same⟩
      · exact .inr ⟨_,.inl rfl,f,same⟩
    exact hb_trans (.single (.inr s)) (hb_po p)

theorem same_order (wf : g.WF) (s : g.same i j) (n : i ≠ j) : g.hb i j ∨ g.hb j i := by
  rcases Nat.lt_trichotomy (g.sn i) (g.sn j) with p|p|p
  · exact .inl (hb_po ⟨s,p⟩)
  · exact False.elim (n (wf.serial s p))
  · exact .inr (hb_po ⟨Eq.symm s,p⟩)

theorem Phase.order (d : Phase g c) (wf : g.WF) (w : g.Write c i)
    (t : g.touch c j) (n : i ≠ j) : g.hb i j ∨ g.hb j i := by
  cases d with
  | privateSlot o =>
    exact same_order wf ((o.localAccess (.inr w)).trans (o.localAccess t).symm) n
  | immutable o =>
    have p := o.constructed w
    rcases t with r|v
    · rcases o.readers r with s|a
      · exact same_order wf (Eq.trans p.1 (Eq.symm s)) n
      · exact .inl (hb_trans (hb_po p) (publication wf o.release a))
    · exact same_order wf (Eq.trans p.1 (Eq.symm (o.constructed v).1)) n
  | handoff pub rel owner access =>
    rcases access (.inr w) with p|⟨a,b⟩ <;> rcases access t with q|⟨x,y⟩
    · exact same_order wf (Eq.trans p.1 (Eq.symm q.1)) n
    · exact .inl (hb_trans (hb_po p) (publication wf rel y))
    · exact .inr (hb_trans (hb_po q) (publication wf rel b))
    · exact same_order wf (a.trans x.symm) n

theorem noRace (wf : g.WF) (d : Discipline g) : ¬Race g c i j := by
  rintro ⟨n,a,b,w,p,u,v⟩
  have phase := p.elim (d c i a) (d c j b)
  rcases w with w|w
  · exact (phase.order wf ⟨w,a.elim (fun r => r.2) (fun r => r.2)⟩ b n).elim u v
  · exact (phase.order wf ⟨w,b.elim (fun r => r.2) (fun r => r.2)⟩ a (Ne.symm n)).elim v u

theorem latest (h : ImmCore g) (phase : Phase g c) (read : g.Read c j) :
    Latest g c j (g.src c j) := by
  let w := g.src c j
  have write : g.Write c w := (h.wf.reads c j read).1
  have f : g.rfAt c w j := ⟨read,rfl⟩
  have n : w ≠ j := by
    intro e
    have a : g.R w := e.symm ▸ read.1
    have b := write.1
    unfold R isK at a
    unfold W isK at b
    simp_all
  have prior : g.hb w j := (phase.order h.wf write (.inl read) n).resolve_right
    (fun q => h.coherent _ ⟨_,q,.inr ⟨c,.inl (.inr f)⟩⟩)
  refine ⟨write,prior,?_⟩
  intro v b p
  by_cases eq : v = w
  · exact .inl eq
  right
  rcases phase.order h.wf b (.inr write) eq with l|l
  · exact l
  rcases Nat.lt_trichotomy (g.mo c v) (g.mo c w) with a|a|a
  · exact False.elim (h.coherent _ ⟨_,l,.inr ⟨c,.inl (.inl (.inr ⟨b,write,a⟩))⟩⟩)
  · exact False.elim (eq (h.wf.total c v w b write a))
  · exact False.elim (h.coherent _ ⟨_,p,.inr ⟨c,.inl (.inl (.inl ⟨w,f,write,b,a⟩))⟩⟩)

end Perceus

/-- The SC observation is per payload byte. This does not assert SC for
unrelated relaxed atomics, or collapse a wide read to one source event. -/
theorem perceus_drf (h : ImmConsistent g) (d : Perceus.Discipline g) :
    (∀ c i j, ¬Race g c i j) ∧
    ∀ c r, g.Read c r → Plain g r →
      Latest g c r (g.src c r) ∧ (g.ev (g.src c r)).byte c = (g.ev r).byte c ∧
      ∀ w, Latest g c r w → w = g.src c r := by
  refine ⟨fun _ _ _ => Perceus.noRace h.wf d,?_⟩
  intro c r read plain
  have l := Perceus.latest h.toImmCore (d c r (.inl read) plain) read
  refine ⟨l,(h.wf.reads c r read).2,?_⟩
  intro w u
  rcases l.2.2 w u.1 u.2.1 with e|p
  · exact e
  rcases u.2.2 _ l.1 l.2.1 with e|q
  · exact e.symm
  · exact False.elim (h.coherent _ ⟨_,hb_trans p q,.inl rfl⟩)

namespace Schedule

/-- The source is reconstructed by changing only serial numbers, keeping
the same events, values, rf choices, coherence and dependencies. -/
def reindex (g : ImmExec E) (n : E → Nat) := { g with sn := n }

structure Ordinary (g : ImmExec E) (x : E) : Prop where
  plain : Plain g x
  kind : g.R x ∨ g.W x ∨ g.isK .guard x
  notReadEx : ¬g.Rex x
  notWriteEx : ¬g.Wex x

theorem Ordinary.noL (h : Ordinary g i) : ¬g.L i := by
  have m := h.plain
  unfold Plain at m
  simp [L,m]
theorem Ordinary.noA (h : Ordinary g i) : ¬g.A i := by
  have m := h.plain
  unfold Plain at m
  simp [A,m]
theorem Ordinary.noF (h : Ordinary g i) : ¬g.F i := by
  intro f
  rcases h.kind with r|r|r <;> rcases f with ((e|e)|e)|((e|e)|e) <;>
    simp [R,W,SC,isK] at r e <;> simp_all

/-- Swapping x,y into y,x. The first two clauses specify an adjacent
transposition extensionally, allowing a scheduler to renumber other ops.
For load-before-store restoration a forwarded or previously ordered
source is required. Otherwise even disjoint operations can create LB. -/
structure Swap (g : ImmExec E) (n : E → Nat) (x y : E) : Prop where
  target : g.po y x
  change : ∀ i j, (reindex g n).po i j ↔ (i = x ∧ j = y) ∨
    (g.po i j ∧ ¬(i = y ∧ j = x))
  first : Ordinary g x
  second : Ordinary g y
  independent : ∀ c, ¬g.loc c x y
  noDep : ¬(g.data ∪ g.addr ∪ g.ctrl ∪ g.casdep) y x
  addrStable : ∀ a, g.addr a x → g.addr a y
  causal : ¬g.W y ∨ ∀ w, g.rf w x → (g.causality ⁺ʳ) w y

variable {x y : E} {n : E → Nat} (s : Swap g n x y)
include s

theorem Swap.forward : (reindex g n).po x y := (s.change _ _).mpr (.inl ⟨rfl,rfl⟩)
theorem Swap.old (p : (reindex g n).po i j) (ex : ¬(i = x ∧ j = y)) : g.po i j :=
  ((s.change i j).mp p |>.resolve_left ex).1

theorem Swap.wf (wf : g.WF) : (reindex g n).WF := by
  refine ⟨⟨?_,wf.total,?_,?_,wf.strongWrite⟩,wf.reads⟩
  · intro a b t e
    have ne {u v} (h : g.po u v) (eq : n u = n v) : False := by
      by_cases z : u = y ∧ v = x
      · obtain ⟨rfl,rfl⟩ := z
        exact Nat.ne_of_lt s.forward.2 eq.symm
      · exact Nat.ne_of_lt ((s.change _ _).mpr (.inr ⟨h,z⟩)).2 eq
    rcases Nat.lt_trichotomy (g.sn a) (g.sn b) with h|h|h
    · exact False.elim (ne ⟨t,h⟩ e)
    · exact wf.serial t h
    · exact False.elim (ne ⟨Eq.symm t,h⟩ (Eq.symm e))
  · intro r w m
    obtain ⟨a,b,l,t,p,q⟩ := wf.pair m
    refine ⟨a,b,l,t,(s.change _ _).mpr (.inr ⟨p,?_⟩),?_⟩
    · rintro ⟨rfl,rfl⟩; exact s.second.notReadEx ⟨_,m⟩
    · rintro ⟨k,u,v⟩
      refine q ⟨_,s.old u ?_,s.old v ?_⟩
      · rintro ⟨rfl,_⟩; exact s.first.notReadEx ⟨_,m⟩
      · rintro ⟨_,rfl⟩; exact s.second.notWriteEx ⟨_,m⟩
  · intro a b d
    have v := wf.dep d
    refine ⟨v.1,(s.change _ _).mpr (.inr ⟨v.2,?_⟩)⟩
    rintro ⟨rfl,rfl⟩
    exact s.noDep d

theorem Swap.ww (c : Cell) : ((reindex g n).ww c).Sub (g.ww c) := by
  rintro a b ⟨p,u,v⟩
  refine ⟨s.old p ?_,u,v⟩
  rintro ⟨rfl,rfl⟩
  exact s.independent c ⟨.inr u,.inr v⟩

theorem Swap.optWW (c : Cell) : ((reindex g n).ww c).opt.Sub (g.ww c).opt :=
  fun _ _ e => e.elim Or.inl (fun p => Or.inr (s.ww c p))

theorem Swap.sw : (reindex g n).sw.Sub g.sw := by
  rintro a b ⟨c,v,⟨w,l,u,t,rs⟩,r,f,z⟩
  refine ⟨c,v,⟨w,?_,u,t,?_⟩,r,?_,?_⟩
  · rcases l with l|⟨fl,p⟩
    · exact .inl l
    · refine .inr ⟨fl,s.old p ?_⟩
      rintro ⟨rfl,_⟩
      exact s.first.noF (.inr fl)
  · rcases rs with a|a|a
    · exact .inl (s.ww c a)
    · exact .inr (.inl a)
    · exact .inr (.inr (Rel.mono (r := (reindex g n).link c) (s := g.link c)
        (fun _ _ ⟨k,p,d⟩ => ⟨k,s.optWW c p,d⟩) a))
  · rcases f with a|⟨k,p,d⟩
    · exact .inl a
    · exact .inr ⟨k,s.optWW c p,d⟩
  · rcases z with z|⟨p,fa⟩
    · exact .inl z
    · refine .inr ⟨s.old p ?_,fa⟩
      rintro ⟨_,rfl⟩
      exact s.second.noF (.inl fa)

omit s in
theorem splitLast {r : Rel E} (p : (r ⁺ʳ) i j) :
    ∃ k, (r ＊ʳ) i k ∧ r k j := by
  cases p with
  | single e => exact ⟨_,.inl rfl,e⟩
  | tail a e => exact ⟨_,.inr a,e⟩

theorem Swap.hb (p : (reindex g n).hb i j) :
    g.hb i j ∨ (i = x ∧ j = y) := by
  let t := reindex g n
  let common := (t.po ∩ g.po) ∪ t.sw
  have sub : common.Sub (g.po ∪ g.sw) :=
    fun _ _ e => e.elim (fun a => .inl a.2) (fun a => .inr (s.sw a))
  have step {a b} (e : (t.po ∪ t.sw) a b) : common a b ∨ (a = x ∧ b = y) := by
    rcases e with p|u
    · rcases (s.change _ _).mp p with z|z
      · exact .inr z
      · exact .inl (.inl ⟨p,z.1⟩)
    · exact .inl (.inr u)
  have skip {a b k} (u : t.po a k) (v : t.po k b)
      (notPair : ¬(a = x ∧ b = y)) : common a b :=
    .inl ⟨po_trans u v,s.old (po_trans u v) notPair⟩
  suffices (common ⁺ʳ) i j ∨ (i = x ∧ j = y) from
    this.imp (fun q => Rel.mono sub q) id
  induction p with
  | single e => exact (step e).imp (fun a => .single a) id
  | @tail a b _ e ih =>
    rcases ih with path|⟨rfl,rfl⟩
    · rcases step e with z|⟨rfl,rfl⟩
      · exact .inl (.tail path z)
      obtain ⟨k,pre,(⟨u,_⟩|⟨_,_,_,_,_,l⟩)⟩ := splitLast (r := common) path
      · have z := skip u s.forward (fun ⟨eq,_⟩ => po_irrefl (eq ▸ u))
        exact .inl (pre.elim (fun e => e.symm ▸ Relation.TransGen.single z) (fun q => .tail q z))
      · rcases l with ⟨rfl,l⟩|⟨_,f⟩
        · exact False.elim (s.first.noA l)
        · exact False.elim (s.first.noF (.inl f))
    · rcases e with u|⟨_,_,⟨_,a,_⟩,_⟩
      · exact .inl (.single (skip s.forward u (fun ⟨_,eq⟩ => po_irrefl (eq ▸ u))))
      · rcases a with ⟨rfl,a⟩|⟨f,_⟩
        · exact False.elim (s.second.noL a)
        · exact False.elim (s.second.noF (.inr f))

theorem Swap.coherent (h : ImmCore g) : (reindex g n).Coherent := by
  rintro a ⟨b,p,q⟩
  rcases s.hb p with p|⟨rfl,rfl⟩
  · exact h.coherent a ⟨b,p,q⟩
  rcases q with rfl|⟨c,e|⟨k,d,f⟩⟩
  · exact po_irrefl s.target
  · have l := h.wf.com_loc e
    exact s.independent c ⟨l.2,l.1⟩
  · exact s.independent c ⟨.inl f.1,(h.wf.com_loc (.inl d)).1⟩

theorem Swap.ar (h : ImmCore g) : (reindex g n).ar.Sub g.ar := by
  have deps : ((reindex g n).deps ∪ (reindex g n).rfi).Sub (g.deps ∪ g.rfi) := by
    intro i j e
    rcases e with (((d|⟨k,a,q⟩)|c)|⟨k,⟨rfl,r⟩,p⟩)|f
    · exact .inl (.inl (.inl (.inl d)))
    · left; left; left; right
      rcases q with rfl|q
      · exact ⟨_,a,.inl rfl⟩
      rcases (s.change _ _).mp q with ⟨rfl,rfl⟩|u
      · exact ⟨_,s.addrStable _ a,.inl rfl⟩
      · exact ⟨_,a,.inr u.1⟩
    · exact .inl (.inl (.inr c))
    · refine .inl (.inr ⟨_,⟨rfl,r⟩,s.old p ?_⟩)
      rintro ⟨rfl,_⟩; exact s.first.notReadEx r
    · exact .inr f
  intro a b e
  rcases e with (((((f|⟨p,u⟩)|⟨r,w,d⟩)|⟨⟨c,k,z,v⟩,p⟩)|⟨l,t,i,a',j,v,b'⟩)|⟨p,st,w⟩)
  · exact .inl (.inl (.inl (.inl (.inl f))))
  · refine .inl (.inl (.inl (.inl (.inr ⟨s.old p ?_,u⟩))))
    rintro ⟨rfl,rfl⟩
    rcases u with l|a|f|f|q
    · exact s.second.noL l
    · exact s.first.noA a
    · exact s.first.noF f
    · exact s.second.noF f
    · exact s.first.noL q.1
  · exact .inl (.inl (.inl (.inr ⟨r,w,Rel.mono deps d⟩)))
  · refine .inl (.inl (.inr ⟨⟨c,k,z,v⟩,s.old p ?_⟩))
    rintro ⟨rfl,rfl⟩
    exact s.independent c ⟨.inr z.1.1,.inl v.1.1⟩
  · refine .inl (.inr ⟨l,t,i,?_,j,v,?_⟩)
    · rcases s.hb a' with a'|⟨rfl,_⟩
      · exact a'
      · exact False.elim (s.first.noF (.inl (.inr l)))
    · rcases s.hb b' with b'|⟨_,rfl⟩
      · exact b'
      · exact False.elim (s.second.noF (.inl (.inr t)))
  · refine .inr ⟨s.old p ?_,st,w⟩
    rintro ⟨rfl,_⟩; exact s.first.notWriteEx (h.wf.strongWrite st)

omit s in
private theorem insert_safe {r t : Rel E} (ac : Acyclic r)
    (back : ¬(r ＊ʳ) y x) (sub : ∀ ⦃a b⦄, t a b → r a b ∨ (a = x ∧ b = y)) :
    Acyclic t := by
  have path {a b} (p : (t ⁺ʳ) a b) :
      (r ⁺ʳ) a b ∨ ((r ＊ʳ) a x ∧ (r ＊ʳ) y b) := by
    induction p with
    | single e =>
      rcases sub e with e|⟨rfl,rfl⟩
      · exact .inl (.single e)
      · exact .inr ⟨.inl rfl,.inl rfl⟩
    | tail _ e ih =>
      rcases ih with p|⟨u,v⟩ <;> rcases sub e with e|⟨rfl,rfl⟩
      · exact .inl (.tail p e)
      · exact .inr ⟨.inr p,.inl rfl⟩
      · rcases v with rfl|v
        · exact .inr ⟨u,.inr (.single e)⟩
        · exact .inr ⟨u,.inr (.tail v e)⟩
      · exact False.elim (back v)
  intro i p
  rcases path p with u|⟨u,v⟩
  · exact ac i u
  · apply back
    rcases u with rfl|u
    · exact v
    rcases v with rfl|v
    · exact .inr u
    · exact .inr (Relation.TransGen.trans v u)

theorem Swap.noThinAir (h : ImmConsistent g) : Acyclic (reindex g n).causality := by
  let r := ((reindex g n).po ∩ g.po) ∪ g.rf
  have sub : r.Sub g.causality := fun _ _ e => e.imp And.right id
  apply insert_safe (x := x) (y := y) (h.noThinAir.mono sub)
  · rintro (rfl|path)
    · exact po_irrefl s.target
    rcases s.causal with no|prev
    · have shift {z} (p : (r ⁺ʳ) y z) : (g.causality ⁺ʳ) x z := by
        induction p with
        | single e =>
          rcases e with ⟨a,b⟩|⟨c,f⟩
          · refine .single (.inl (s.old (po_trans s.forward a) ?_))
            rintro ⟨_,rfl⟩; exact po_irrefl b
          · exact False.elim (no (h.wf.rf f).1.1)
        | tail _ e ih => exact .tail ih (sub e)
      exact h.noThinAir x (shift path)
    · obtain ⟨k,u,e⟩ := splitLast (r := r) path
      have back : (g.causality ⁺ʳ) k y := by
        rcases e with ⟨a,b⟩|f
        · refine .single (.inl (s.old (po_trans a s.forward) ?_))
          rintro ⟨rfl,_⟩; exact po_irrefl b
        · exact prev _ f
      rcases u with rfl|u
      · exact h.noThinAir _ back
      · exact h.noThinAir _ (Relation.TransGen.trans (Rel.mono sub u) back)
  · intro a b e
    rcases e with p|f
    · rcases (s.change _ _).mp p with z|z
      · exact .inr z
      · exact .inl (.inl ⟨p,z.1⟩)
    · exact .inl (.inr f)

/-- Every admitted target execution gives a source execution on exactly
the same event carrier. In particular, no store can be invented. -/
theorem local_reorder_sound (h : ImmConsistent g) : ImmConsistent (reindex g n) :=
  ⟨⟨s.wf h.wf,s.coherent h.toImmCore,h.atomic,h.arbitration.mono (s.ar h.toImmCore)⟩,
    s.noThinAir h⟩

omit s in
/-- Guard hoisting on the taken path. The TypedPtr safety obligation is
a value-independent proof of readability over the whole byte interval.
On a bypass path the local guard emits no store. -/
theorem hoist_load (h : ImmConsistent g) (guard : g.isK .guard x) (load : g.R y)
    (safe : Cell → Prop) (nontrapping : ∀ c, (g.ev y).covers c → safe c)
    (a : Ordinary g x) (b : Ordinary g y) (target : g.po y x)
    (change : ∀ i j, (reindex g n).po i j ↔ (i = x ∧ j = y) ∨
      (g.po i j ∧ ¬(i = y ∧ j = x)))
    (dep : ¬(g.data ∪ g.addr ∪ g.ctrl ∪ g.casdep) y x)
    (noAddr : ∀ i, ¬g.addr i x) :
    ImmConsistent (reindex g n) ∧ ∀ c, g.Read c y → safe c := by
  refine ⟨local_reorder_sound (x := x) (y := y)
    ⟨target,change,a,b,?_,dep,fun i e => False.elim (noAddr i e),.inl ?_⟩ h,
    fun c r => nontrapping c r.2⟩
  · unfold isK at guard
    rintro c ⟨(r|r),_⟩ <;> simp [Read,Write,R,W,isK,guard] at r
  · intro w; unfold W isK at w; unfold R isK at load; simp_all

end Schedule

namespace Schedule
/-! ### Bypass path

A load hoisted out of a branch executes on a path on which its value is
unused. Project it away on that path. The subtype removes the event itself,
including its dependencies and all its byte reads. The original event
order is simply restricted to the remaining events. -/

variable {r : E}
abbrev Kept (r : E) := {i : E // i ≠ r}

noncomputable def bypass (g : ImmExec E) (r : E) : ImmExec (Kept r) := by
  classical
  exact {
    ev := fun i => g.ev i.val
    sn := fun i => g.sn i.val
    mo := fun c i => g.mo c i.val
    src := fun c i => if h : g.src c i.val ≠ r then ⟨_,h⟩ else i
    rmw := fun i j => g.rmw i.val j.val
    data := fun i j => g.data i.val j.val
    addr := fun i j => g.addr i.val j.val
    ctrl := fun i j => g.ctrl i.val j.val
    casdep := fun i j => g.casdep i.val j.val
    strong := fun i => g.strong i.val }

def embeds (r : E) (p : Rel (Kept r)) (q : Rel E) :=
  ∀ ⦃i j⦄, p i j → q i.val j.val

theorem embeds.plus {p : Rel (Kept r)} {q : Rel E} (f : embeds r p q) :
    embeds r (p ⁺ʳ) (q ⁺ʳ) := by
  intro i j path
  induction path with
  | single a => exact .single (f a)
  | tail _ a ih => exact .tail ih (f a)

theorem embeds.acyclic {p : Rel (Kept r)} {q : Rel E} (f : embeds r p q) (h : Acyclic q) :
    Acyclic p := fun _ a => h _ (f.plus a)

/-- A scheduler can discard a speculative plain load on a bypass path.
This transformation never projects a write, an exclusive or a fence. -/
theorem bypass_sound (h : ImmConsistent g) (a : Ordinary g r) (read : g.R r) :
    ImmConsistent (bypass g r) := by
  let t := bypass g r
  have src {c i} (u : t.Read c i) : (t.src c i).val = g.src c i.val := by
    have ne : g.src c i.val ≠ r := by
      intro e
      have w := (h.wf.reads c i.val u).1.1
      rw [e] at w
      unfold W isK at w
      unfold R isK at read
      simp_all
    simp [t,bypass,ne]
  have rf (c) : embeds r (t.rfAt c) (g.rfAt c) := by
    rintro i j ⟨u,e⟩
    exact ⟨u,(src u).symm.trans (congrArg Subtype.val e)⟩
  have fr (c) : embeds r (t.frAt c) (g.frAt c) :=
    fun _ _ ⟨w,f,v⟩ => ⟨w.val,rf c f,v⟩
  have wf : t.WF := by
    refine ⟨⟨fun _ _ s e => Subtype.ext (h.wf.serial s e),
      fun c _ _ u v e => Subtype.ext (h.wf.total c _ _ u v e),?_,
      fun _ _ d => h.wf.dep d,?_⟩,?_⟩
    · intro i j rm
      obtain ⟨u,v,b,c,p,z⟩ := h.wf.pair (r := i.val) (w := j.val) rm
      exact ⟨u,v,b,c,p,fun ⟨k,d,e⟩ => z ⟨k.val,d,e⟩⟩
    · intro j s
      obtain ⟨i,m⟩ := h.wf.strongWrite (w := j.val) s
      have n : i ≠ r := by
        rintro rfl
        exact a.notReadEx ⟨_,m⟩
      exact ⟨⟨i,n⟩,m⟩
    · intro c i u
      change g.Write c (t.src c i).val ∧ (g.ev (t.src c i).val).byte c = _
      rw [src u]
      exact h.wf.reads c i.val u
  have hb : embeds r t.hb g.hb := by
    have step : embeds r (t.po ∪ t.sw) (g.po ∪ g.sw) := by
      rintro i j (p|⟨c,v,⟨w,l,b,d,z⟩,k,f,u⟩)
      · exact .inl p
      have link : embeds r (t.link c) (g.link c) := by
        rintro i j ⟨x,(e|p),y,f,m⟩
        · exact ⟨x.val,.inl (congrArg Subtype.val e),y.val,rf c f,m⟩
        · exact ⟨x.val,.inr p,y.val,rf c f,m⟩
      refine .inr ⟨c,v.val,⟨w.val,?_,b,d,?_⟩,k.val,?_,?_⟩
      · exact l.imp (fun q => ⟨congrArg Subtype.val q.1,q.2⟩) id
      · rcases z with p|e|e
        · exact .inl p
        · exact .inr (.inl (congrArg Subtype.val e))
        · exact .inr (.inr (link.plus e))
      · rcases f with ⟨f,s⟩|⟨x,q,f,s⟩
        · exact .inl ⟨rf c f,s⟩
        · exact .inr ⟨x.val,q.imp (congrArg Subtype.val) id,rf c f,s⟩
      · exact u.imp (fun q => ⟨congrArg Subtype.val q.1,q.2⟩) id
    exact step.plus
  have eco : embeds r t.eco g.eco := by
    rintro i j ⟨c,f|⟨x,d,f⟩⟩
    · exact ⟨c,.inl (f.imp (fun q => q.imp (fun e => fr c e) id) (fun e => rf c e))⟩
    · exact ⟨c,.inr ⟨x.val,d.imp (fun e => fr c e) id,rf c f⟩⟩
  have ar : embeds r t.ar g.ar := by
    have dep : embeds r (t.deps ∪ t.rfi) (g.deps ∪ g.rfi) := by
      rintro i j ((((d|⟨k,b,p⟩)|c)|⟨k,⟨e,w,m⟩,p⟩)|f)
      · exact .inl (.inl (.inl (.inl d)))
      · exact .inl (.inl (.inl (.inr ⟨k.val,b,p.imp (congrArg Subtype.val) id⟩)))
      · exact .inl (.inl (.inr c))
      · exact .inl (.inr ⟨k.val,⟨congrArg Subtype.val e,w.val,m⟩,p⟩)
      · obtain ⟨⟨c,u⟩,s⟩ := f
        exact .inr ⟨⟨c,rf c u⟩,s⟩
    rintro i j (((((⟨⟨c,f⟩,s⟩|b)|⟨u,v,d⟩)|⟨⟨c,k,z,f,s⟩,p⟩)|⟨u,v,x,p,y,l,q⟩)|d)
    · exact .inl (.inl (.inl (.inl (.inl ⟨⟨c,rf c f⟩,s⟩))))
    · exact .inl (.inl (.inl (.inl (.inr b))))
    · exact .inl (.inl (.inl (.inr ⟨u,v,dep.plus d⟩)))
    · exact .inl (.inl (.inr ⟨⟨c,k.val,z,rf c f,s⟩,p⟩))
    · exact .inl (.inr ⟨u,v,x.val,hb p,y.val,eco l,hb q⟩)
    · exact .inr d
  have causal : embeds r t.causality g.causality := by
    rintro i j (p|⟨c,e⟩)
    · exact .inl p
    · exact .inr ⟨c,rf c e⟩
  refine ⟨⟨wf,?_,?_,ar.acyclic h.arbitration⟩,causal.acyclic h.noThinAir⟩
  · rintro i ⟨j,p,q⟩
    exact h.coherent _ ⟨_,hb p,q.imp (congrArg Subtype.val) (fun e => eco e)⟩
  · rintro i j m c ⟨w,⟨f,s⟩,v⟩
    exact h.atomic (r := i.val) (w := j.val) m c ⟨w.val,⟨fr c f,s⟩,v⟩

/-- Both control-flow outcomes of moving a readable plain load above
a local guard. The result includes a witness for every byte it touches. -/
theorem hoist_paths (h : ImmConsistent g) {x y : E} {n : E → Nat}
    (guard : g.isK .guard x) (load : g.R y)
    (safe : Cell → Prop) (nontrapping : ∀ c, (g.ev y).covers c → safe c)
    (a : Ordinary g x) (b : Ordinary g y) (target : g.po y x)
    (change : ∀ i j, (reindex g n).po i j ↔ (i = x ∧ j = y) ∨
      (g.po i j ∧ ¬(i = y ∧ j = x)))
    (dep : ¬(g.data ∪ g.addr ∪ g.ctrl ∪ g.casdep) y x)
    (noAddr : ∀ i, ¬g.addr i x) :
    ImmConsistent (reindex g n) ∧ ImmConsistent (bypass g y) ∧
    ∀ c, g.Read c y → safe c := by
  have taken := hoist_load h guard load safe nontrapping a b target change dep noAddr
  exact ⟨taken.1,bypass_sound h b load,taken.2⟩

theorem hb_causal (wf : g.WF) : g.hb.Sub (g.causality ⁺ʳ) := by
  have pre {a b z} (p : g.po.opt a b) (q : (g.causality ⁺ʳ) b z) :
      (g.causality ⁺ʳ) a z := by
    rcases p with rfl|p
    · exact q
    · exact Relation.TransGen.trans (.single (.inl p)) q
  apply Rel.lift
  rintro x y (p|⟨c,v,⟨w,l,_,_,z⟩,r,f,a⟩)
  · exact .single (.inl p)
  have vr : (g.causality ⁺ʳ) v r := by
    rcases f with ⟨e,_⟩|⟨k,p,e,_⟩
    · exact .single (.inr ⟨c,e⟩)
    · exact pre (p.imp id And.left) (.single (.inr ⟨c,e⟩))
  have wr : (g.causality ⁺ʳ) w r := by
    rcases z with p|e|path
    · exact pre (.inr p.1) vr
    · exact pre (.inl e) vr
    have edge : (g.link c).Sub (g.causality ⁺ʳ) := by
      rintro i j ⟨k,p,b,d,m⟩
      exact pre (p.imp id And.left)
        (.tail (.single (.inr ⟨c,d⟩)) (.inl (wf.pair m).2.2.2.2.1))
    exact Relation.TransGen.trans (Rel.lift edge path) vr
  have xr := pre (a := x) (l.imp And.left And.right) wr
  rcases a with ⟨rfl,_⟩|⟨p,_⟩
  · exact xr
  · exact .tail xr (.inl p)

/-- The last hop of hb into a plain read must be program order.
Adjacency lets us move that hop to before the other operation. Thus
the causal side condition needs no extra oracle for Perceus payloads. -/
theorem causal_of_drf (h : ImmConsistent g) (d : Perceus.Discipline g)
    {x y : E} {n : E → Nat} (a : Ordinary g x)
    (independent : ∀ c, ¬g.loc c x y)
    (change : ∀ i j, (reindex g n).po i j ↔ (i = x ∧ j = y) ∨
      (g.po i j ∧ ¬(i = y ∧ j = x))) :
    ∀ w, g.rf w x → (g.causality ⁺ʳ) w y := by
  rintro w ⟨c,u,rfl⟩
  have latest := ((perceus_drf h d).2 c x u a.plain).1
  have ne : g.src c x ≠ y := by
    intro e
    exact independent c ⟨.inl u,.inr (e ▸ latest.1)⟩
  apply hb_causal h.wf
  obtain ⟨k,p,(v|⟨_,_,_,_,_,tail⟩)⟩ := splitLast (r := g.po ∪ g.sw) latest.2.1
  · by_cases e : k = y
    · subst k
      exact p.resolve_left ne
    have q := (change k x).mpr (.inr ⟨v,fun z => e z.1⟩)
    have t := (change x y).mpr (.inl ⟨rfl,rfl⟩)
    have ky := ((change k y).mp (po_trans q t)).resolve_left
      (fun z => po_irrefl (show g.po x x from z.1 ▸ v))
    rcases p with p|p
    · exact p.symm ▸ hb_po ky.1
    · exact .tail p (.inl ky.1)
  · rcases tail with ⟨rfl,b⟩|⟨_,f⟩
    · exact False.elim (a.noA b)
    · exact False.elim (a.noF (.inl f))

theorem perceus_swap (h : ImmConsistent g) (d : Perceus.Discipline g) {x y : E}
    {n : E → Nat} (a : Ordinary g x) (b : Ordinary g y) (target : g.po y x)
    (change : ∀ i j, (reindex g n).po i j ↔ (i = x ∧ j = y) ∨
      (g.po i j ∧ ¬(i = y ∧ j = x)))
    (independent : ∀ c, ¬g.loc c x y)
    (dep : ¬(g.data ∪ g.addr ∪ g.ctrl ∪ g.casdep) y x)
    (stable : ∀ i, g.addr i x → g.addr i y) : ImmConsistent (reindex g n) :=
  local_reorder_sound (x := x) (y := y)
    ⟨target,change,a,b,independent,dep,stable,.inr (causal_of_drf h d a independent change)⟩ h

end Schedule
end Sinter.Memory
