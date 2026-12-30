/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.Imm
import Sinter.Backend.Arm64

/-! Pulte et al., POPL 2018, §7. Barrier nodes split both sides of a
full barrier. This retains the fence itself as an endpoint for IMM psc.
The graph represents one successful iteration of an exclusive loop. -/

set_option autoImplicit false
namespace Sinter.Memory

inductive ArmInst where
  | ldr | str | ldar | stlr | ldxr | ldaxr | stxr | stlxr
  | cas | casa | casl | casal | ldaddal | ldsetal | swpal
  | dmbIsh | dmbIshld | dmbIshst | dsbIsh | isb | dcCvau | icIvau
  deriving DecidableEq, Repr

/-- For the memory forms, size is log2(bytes). Rs is the status operand
of STXR or the first source of an LSE instruction. LDSETAL is the A64
mnemonic for atomic OR with acquire and release. -/
structure ArmDecoded where
  op : ArmInst
  size : UInt32 := 0
  rn : UInt32 := 0
  rt : UInt32 := 0
  rs : UInt32 := 0
  deriving DecidableEq, Repr

def decodeArmV8AtomicOrBarrier (x : UInt32) : Option ArmDecoded :=
  let mem := fun (op : ArmInst) (rs : UInt32) =>
    some (ArmDecoded.mk op (x >>> 30) ((x >>> 5) &&& 31) (x &&& 31) rs)
  let src := (x >>> 16) &&& 31
  if x == 0xd5033bbf then some { op := .dmbIsh }
  else if x == 0xd50339bf then some { op := .dmbIshld }
  else if x == 0xd5033abf then some { op := .dmbIshst }
  else if x == 0xd5033b9f then some { op := .dsbIsh }
  else if x == 0xd5033fdf then some { op := .isb }
  else if x &&& 0xffffffe0 == 0xd50b7b20 then some { op := .dcCvau, rt := x &&& 31 }
  else if x &&& 0xffffffe0 == 0xd50b7520 then some { op := .icIvau, rt := x &&& 31 }
  else
    let two := x &&& 0x3ffffc00
    let three := x &&& 0x3fe0fc00
    if two == 0x08dffc00 then mem .ldar 0
    else if two == 0x089ffc00 then mem .stlr 0
    else if two == 0x085f7c00 then mem .ldxr 0
    else if two == 0x085ffc00 then mem .ldaxr 0
    else if three == 0x08007c00 then mem .stxr src
    else if three == 0x0800fc00 then mem .stlxr src
    else if three == 0x08a07c00 then mem .cas src
    else if three == 0x08e07c00 then mem .casa src
    else if three == 0x08a0fc00 then mem .casl src
    else if three == 0x08e0fc00 then mem .casal src
    else if three == 0x38e00000 then mem .ldaddal src
    else if three == 0x38e03000 then mem .ldsetal src
    else if three == 0x38e08000 then mem .swpal src
    else none

open Sinter.Ir Sinter.Backend.Arm64

def exclusiveReadOp : MemOrder → ArmInst
  | .acquire | .acqRel | .seqCst => .ldaxr
  | _ => .ldxr
def exclusiveWriteOp : MemOrder → ArmInst
  | .release | .acqRel | .seqCst => .stlxr
  | _ => .stxr

theorem exclusiveLoad_decode (o : MemOrder) :
    decodeArmV8AtomicOrBarrier (exclusiveLoad o) = some ⟨exclusiveReadOp o,3,13,0,0⟩ := by
  cases o <;> decide +kernel

theorem exclusiveStore_decode (o : MemOrder) (rt : AReg) :
    decodeArmV8AtomicOrBarrier (exclusiveStore o rt) =
      some ⟨exclusiveWriteOp o,3,13,(rt &&& 31).toUInt32,17⟩ := by
  have all : ∀ (i : Fin 32), decodeArmV8AtomicOrBarrier (exclusiveStore o i.val.toUInt8) =
      some ⟨exclusiveWriteOp o,3,13,i.val.toUInt32,17⟩ := by
    cases o <;> decide +kernel
  have bound : (rt &&& 31).toNat < 32 := by
    rw [UInt8.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have m := all ⟨_,bound⟩
  have masked (x : UInt8) : exclusiveStore o (x &&& 31) = exclusiveStore o x := by
    unfold exclusiveStore
    dsimp only
    congr 1
    change ((x &&& 31) &&& 31).toUInt32 = _
    rw [UInt8.and_assoc]
    rfl
  change decodeArmV8AtomicOrBarrier (exclusiveStore o (rt &&& 31).toNat.toUInt8) =
      some ⟨_,3,13,(rt &&& 31).toNat.toUInt32,17⟩ at m
  rw [show (rt &&& 31).toNat.toUInt8 = rt &&& 31 by simp, masked] at m
  simpa using m

variable {E : Type}
namespace ImmExec
variable (g : ImmExec E)

def dob : Rel E := g.addr ∪ g.data ∪ (g.ctrl ⨾ ⟦g.W⟧) ∪
  ((g.ctrl ∪ (g.addr ⨾ g.po)) ⨾ ⟦g.isK .isb⟧ ⨾ g.po ⨾ ⟦g.R⟧) ∪
  (g.addr ⨾ g.po ⨾ ⟦g.W⟧) ∪ ((g.ctrl ∪ g.data) ⨾ g.coi) ∪
  ((g.addr ∪ g.data) ⨾ g.rfi)

def aob : Rel E := g.rmw ∪ (⟦g.Wex⟧ ⨾ g.rfi ⨾ ⟦g.A⟧)

def armBob : Rel E := fun i j => g.po i j ∧
  (g.F i ∨ g.F j ∨ g.isK .dsb i ∨ g.isK .dsb j ∨ (g.L i ∧ g.A j) ∨ g.A i ∨
   g.L j ∨ (g.R i ∧ ∃ b, g.po i b ∧ g.isK .dmbLd b ∧ g.po b j) ∨
   (g.W i ∧ g.W j ∧ ∃ b, g.po i b ∧ g.isK .dmbSt b ∧ g.po b j) ∨
   (∃ w, g.po i w ∧ g.L w ∧ g.coi w j))

def obStep : Rel E := g.obs ∪ g.dob ∪ g.aob ∪ g.armBob
def ob : Rel E := g.obStep ⁺ʳ

end ImmExec

structure ArmV8Consistent (g : ImmExec E) : Prop where
  wf : g.WF
  internal : g.Internal
  external : Acyclic g.obStep
  atomic : g.Atomic

namespace Arm
open ImmExec
variable {g : ImmExec E} {i j k : E}

/-- Mapping on labels. All source fences use the full ISH instruction
as in the backend. DMB LD/ST are also available as target-only forms. -/
def lower (e : Event) (exclusive : Bool := false) : Option ArmInst :=
  let a := e.mode == .Acquire || e.mode == .AcqRel || e.mode == .SeqCst
  let l := e.mode == .Release || e.mode == .AcqRel || e.mode == .SeqCst
  match e.kind with
  | .read => some (if exclusive then (if a then .ldaxr else .ldxr) else if a then .ldar else .ldr)
  | .write => some (if exclusive then (if l then .stlxr else .stxr) else if l then .stlr else .str)
  | .FenceAcq | .FenceRel | .FenceAcqRel | .FenceSeqCst => some .dmbIsh
  | .dmbLd => some .dmbIshld | .dmbSt => some .dmbIshst
  | .dsb => some .dsbIsh | .isb => some .isb | .dc => some .dcCvau | .ic => some .icIvau
  | _ => none

def mode : MemOrder → Mode
  | .relaxed => .Relaxed | .acquire => .Acquire | .release => .Release
  | .acqRel => .AcqRel | .seqCst => .SeqCst

/-- The backend's two actual words carry the read and write projections
of the source order. Acquire-release and SC have the same encoding. -/
theorem exclusive_mapping (o : MemOrder) (rt : AReg) :
    (decodeArmV8AtomicOrBarrier (exclusiveLoad o)).map ArmDecoded.op =
      lower { tid := 0, kind := .read, mode := mode o } true ∧
    (decodeArmV8AtomicOrBarrier (exclusiveStore o rt)).map ArmDecoded.op =
      lower { tid := 0, kind := .write, mode := mode o } true := by
  rw [exclusiveLoad_decode,exclusiveStore_decode]
  cases o <;> exact ⟨rfl,rfl⟩

/-- Successful CAS can use either an exclusive loop or a single LSE
instruction. The latter still generates the two adjacent graph events. -/
def lowerCAS : MemOrder → ArmInst
  | .relaxed => .cas | .acquire => .casa | .release => .casl
  | .acqRel | .seqCst => .casal

def hasAcquire : Option ArmInst → Prop
  | some .ldar | some .ldaxr | some .casa | some .casal | some .ldaddal
  | some .ldsetal | some .swpal => True
  | _ => False
def hasRelease : Option ArmInst → Prop
  | some .stlr | some .stlxr | some .casl | some .casal | some .ldaddal
  | some .ldsetal | some .swpal => True
  | _ => False

theorem cas_orders (o : MemOrder) :
    (hasAcquire (some (lowerCAS o)) ↔ exclusiveReadOp o = .ldaxr) ∧
    (hasRelease (some (lowerCAS o)) ↔ exclusiveWriteOp o = .stlxr) := by
  cases o <;> simp [hasAcquire,hasRelease,lowerCAS,exclusiveReadOp,exclusiveWriteOp]

/-- Exactly the instruction classes used as A, L and full DMB in bob. -/
theorem lower_orders (g : ImmExec E) (i : E) (exclusive : Bool) :
    (g.A i ↔ hasAcquire (lower (g.ev i) exclusive)) ∧
    (g.L i ↔ hasRelease (lower (g.ev i) exclusive)) ∧
    (g.F i ↔ lower (g.ev i) exclusive = some .dmbIsh) := by
  have union (p q : ESet E) (x : E) : (p ∪ q) x ↔ p x ∨ q x := Iff.rfl
  simp only [A,L,R,W,F,FA,FL,SC,union,isK]
  generalize g.ev i = e
  cases e with
  | mk t k m a w v =>
    cases k <;> simp [lower,hasAcquire,hasRelease]
    all_goals cases m <;> cases exclusive <;> simp <;> trivial

/-- Graph correspondence for the normal-RMW mapping (§4.2). Additional
control dependencies introduced by the backend remain in the graph.
A same-thread overwrite may be contracted when it covers the preceding
write. For partial overwrites the target must order the two stores
(e.g. by DMB ISHST). No uniform word size is imposed on other accesses. -/
structure Compiled (g : ImmExec E) : Prop where
  overwrite : ∀ ⦃x y⦄, g.coi x y →
    (∀ c, g.Write c x → g.Write c y) ∨ g.ob x y
  ctrl : ∀ ⦃x y z⦄, g.ctrl x y → g.po y z → g.W z → g.ctrl x z
  exclusive : ∀ ⦃r w⦄, g.Rex r → g.po r w → g.W w → g.rmw r w ∨ g.ctrl r w
  compare : ∀ ⦃r t w⦄, g.casdep r t → g.po t w → g.W w → g.ctrl r w
  casRead : ∀ ⦃r t⦄, g.casdep r t → g.R t
  strong : ∀ ⦃x y⦄, g.strong x → g.po x y → g.W y →
    ∃ f, g.po x f ∧ g.F f ∧ g.po f y

theorem notRW (r : g.R i) (w : g.W i) : False := by
  unfold R W isK at *
  simp_all

theorem notFW (r : g.F i) (w : g.W i) : False := by
  rcases r with ((r|r)|r)|((r|r)|r) <;> unfold W isK at w <;> simp [SC,isK,w] at r

def covered (g : ImmExec E) : Rel E := fun i j => g.coi i j ∧ ∀ c, g.Write c i → g.Write c j
def order (g : ImmExec E) : Rel E := (g.obStep ∪ covered g) ⁺ʳ
theorem base (h : g.obStep i j) : order g i j := .single (.inl h)
theorem barrier (h : g.armBob i j) : order g i j := base (.inr h)
theorem dep (h : g.dob i j) : order g i j := base (.inl (.inl (.inr h)))
theorem control (e : g.ctrl i j) (w : g.W j) : g.dob i j :=
  .inl (.inl (.inl (.inl (.inr ⟨j,e,rfl,w⟩))))

variable (h : ArmV8Consistent g) (m : Compiled g)
include h

theorem after_coi {k : Cell} (p : covered g i j) (e : g.Write k i) :
    g.coAt k i j := by
  obtain ⟨⟨⟨c,co⟩,s⟩,cover⟩ := p
  exact h.internal.ww_co h.wf ⟨h.internal.local_po h.wf (.inl (.inr co)) s,e,
    cover k e⟩

theorem coi_trans (p : g.coi i j) (q : covered g j k) : g.coi i k := by
  obtain ⟨c,e⟩ := p.1
  exact ⟨⟨c,co_trans e (after_coi h q e.2.1)⟩,Eq.trans p.2 q.1.2⟩

include m
theorem absorb (e : g.obStep i j) (edge : covered g j k) : g.obStep i k := by
  have q := edge.1
  obtain ⟨c,v⟩ := q.1
  have w := v.1.1
  have t := v.2.1.1
  have p := h.internal.local_po h.wf (.inl (.inr v)) q.2
  rcases e with (((obs|d)|a)|⟨u,b⟩)
  · left; left; left
    rcases obs with (⟨⟨_,f⟩,_⟩|⟨⟨b,r,f,l⟩,s⟩)|⟨⟨b,l⟩,s⟩
    · exact False.elim (notRW f.1.1 w)
    · exact .inl (.inr ⟨⟨b,r,f,co_trans l (after_coi h edge l.2.1)⟩,
        fun z => s (Eq.trans z (Eq.symm q.2))⟩)
    · exact .inr ⟨⟨b,co_trans l (after_coi h edge l.2.1)⟩,
        fun z => s (Eq.trans z (Eq.symm q.2))⟩
  · left; left; right
    simp only [dob,Rel.unionAt,Rel.compAt,Rel.restrictAt] at d
    rcases d with ((((((x|x)|⟨_,x,rfl,_⟩)|⟨_,_,_,_,_,_,rfl,r⟩)|⟨b,x,_,u,rfl,_⟩)|⟨b,x,u⟩)|⟨_,_,⟨_,f⟩,_⟩)
    · exact .inl (.inl (.inr ⟨_,x,_,p,rfl,t⟩))
    · exact .inl (.inr ⟨_,.inr x,q⟩)
    · exact .inl (.inr ⟨_,.inl x,q⟩)
    · exact False.elim (notRW r w)
    · exact .inl (.inl (.inr ⟨_,x,_,po_trans u p,rfl,t⟩))
    · exact .inl (.inr ⟨_,x,coi_trans h u edge⟩)
    · exact False.elim (notRW f.1.1 w)
  · rcases a with rm|⟨_,_,_,_,rfl,ac⟩
    · rcases m.exclusive ⟨_,rm⟩ (po_trans (h.wf.pair rm).2.2.2.2.1 p) t with rm'|ct
      · exact .inl (.inr (.inl rm'))
      · exact .inl (.inl (.inr (control ct t)))
    · exact False.elim (notRW ac.1 w)
  · right
    refine ⟨po_trans u p,?_⟩
    rcases b with f|f|f|f|l|a|l|⟨r,b,x,z,y⟩|⟨r,_,b,x,z,y⟩|⟨b,x,z,y⟩
    · exact .inl f
    · exact False.elim (notFW f w)
    · exact .inr (.inr (.inl f))
    · exact False.elim (by unfold isK at f; unfold W isK at w; simp_all)
    · exact False.elim (notRW l.2.1 w)
    · exact .inr (.inr (.inr (.inr (.inr (.inl a)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,u,l,q⟩))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r,b,x,z,po_trans y p⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r,t,b,x,z,po_trans y p⟩))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨b,x,z,coi_trans h y edge⟩))))))))

theorem order_irrefl : Irreflexive (order g) := by
  have normal {x y} (p : order g x y) : covered g x y ∨
      ∃ a b, (covered g).opt x a ∧ g.ob.opt a b ∧ g.obStep b y := by
    induction p with
    | single e =>
      rcases e with e|e
      · exact .inr ⟨_,_,.inl rfl,.inl rfl,e⟩
      · exact .inl e
    | tail _ e ih =>
      rcases ih with u|⟨a,b,v,z,d⟩ <;> rcases e with e|e
      · exact .inr ⟨_,_,.inr u,.inl rfl,e⟩
      · exact .inl ⟨coi_trans h u.1 e,fun c a => e.2 c (u.2 c a)⟩
      · rcases z with rfl|z
        · exact .inr ⟨_,_,v,.inr (.single d),e⟩
        · exact .inr ⟨_,_,v,.inr (.tail z d),e⟩
      · exact .inr ⟨_,_,v,z,absorb h m d e⟩
  intro x p
  rcases normal p with ⟨⟨⟨_,v⟩,_⟩,_⟩|⟨a,b,v,z,d⟩
  · exact Nat.lt_irrefl _ v.2.2
  have last : g.obStep b a := by
    rcases v with rfl|v
    · exact d
    · exact absorb h m d v
  rcases z with rfl|z
  · exact h.external.one last
  · exact h.external _ (.tail z last)

theorem ordered : g.Ordered (order g) := by
  have after {x y} (f : g.F x) (p : g.po x y) := barrier ⟨p,.inl f⟩
  have before {x y} (p : g.po x y) (f : g.F y) := barrier ⟨p,.inr (.inl f)⟩
  have af {x f y} (p : g.po x f) (a : g.FA f) (q : g.po.opt f y) : order g x y := by
    have v := before p (.inl a)
    rcases q with rfl|q
    · exact v
    · exact Relation.TransGen.trans v (after (.inl a) q)
  refine ⟨h.wf,h.internal,h.atomic,fun _ _ _ => Relation.TransGen.trans,order_irrefl h m,
    fun _ _ e => base (.inl (.inl (.inl e))),?_,?_,?_,fun _ _ _ _ => af,?_,?_,
    fun _ _ _ _ => af,fun _ _ s => after (.inl (.inr s)),fun _ _ p s => before p (.inl (.inr s))⟩
  · intro x y e
    by_cases s : g.same x y
    · rcases m.overwrite ⟨e,s⟩ with cov|path
      · exact .single (.inr ⟨⟨e,s⟩,cov⟩)
      · exact Rel.mono (r := g.obStep) (s := g.obStep ∪ covered g) (fun _ _ a => .inl a) path
    · exact base (.inl (.inl (.inl (.inr ⟨e,s⟩))))
  · exact fun _ _ a p => barrier ⟨p,.inr (.inr (.inr (.inr (.inr (.inl a)))))⟩
  · exact fun _ _ p l => barrier ⟨p,.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))⟩
  · intro x f y u l p _
    have v := after (.inr l) p
    rcases u with rfl|u
    · exact v
    · exact Relation.TransGen.trans (before u (.inr l)) v
  · exact fun x y ex f a => base (.inl (.inr (.inr ⟨x,⟨rfl,ex⟩,y,f,rfl,a⟩)))

/-- RC11-strength lowering. A conditional dependency on the load into the
store or an intervening full DMB supplies the additional §5 requirement. -/
theorem imm_to_arm
    (rw : ∀ ⦃x y⦄, g.R x → g.po x y → g.W y →
      g.ctrl x y ∨ g.data x y ∨ g.addr x y ∨ (∃ f, g.po x f ∧ g.F f ∧ g.po f y)) :
    ImmConsistent g := by
  apply (ordered h m).strengthen
  intro x y r p w
  rcases rw r p w with a|a|a|⟨f,u,b,v⟩
  · exact dep (control a w)
  · exact dep (.inl (.inl (.inl (.inl (.inl (.inr a))))))
  · exact dep (.inl (.inl (.inl (.inl (.inl (.inl a))))))
  · exact Relation.TransGen.trans (barrier ⟨u,.inr (.inl b)⟩) (barrier ⟨v,.inl b⟩)
omit h m in
private theorem head_steps {s : Rel E} {P : E → Prop} (e : (s ⁺ʳ) i j)
    (start : P j) (step : ∀ ⦃a b⦄, s a b → P b → P a) : P i := by
  induction e with
  | single e => exact step e start
  | tail _ e ih => exact ih (step e start)

theorem ppo_order : g.ppo.Sub (order g) := by
  rintro x w ⟨rx,ww,path⟩
  let P := fun a => g.po.opt a w ∧ (g.R a → order g a w) ∧
    ∀ ⦃b⦄, g.data b a → order g b w
  have data {b a} (d : g.data b a) : order g b a :=
    dep (.inl (.inl (.inl (.inl (.inl (.inr d))))))
  have start : P w := ⟨.inl rfl,fun r => False.elim (notRW r ww),fun _ => data⟩
  have step : ∀ ⦃a b⦄, (g.deps ∪ g.rfi) a b → P b → P a := by
    rintro a b (e|f) ⟨q,read,prev⟩
    · have info : g.po a w ∧ order g a w := by
        rcases e with ((((d|ct)|⟨k,ad,p⟩)|c)|⟨_,⟨rfl,ex⟩,p⟩)
        · exact ⟨po_post (h.wf.dep (.inl (.inl (.inl d)))).2 q,prev d⟩
        · refine ⟨po_post (h.wf.dep (.inl (.inr ct))).2 q,dep (control ?_ ww)⟩
          rcases q with rfl|q
          · exact ct
          · exact m.ctrl ct q ww
        · have u := (h.wf.dep (.inl (.inl (.inr ad)))).2
          have y : g.po.opt k w := by
            rcases p with rfl|p
            · exact q
            · exact .inr (po_post p q)
          refine ⟨po_post u y,dep ?_⟩
          rcases y with rfl|y
          · exact .inl (.inl (.inl (.inl (.inl (.inl ad)))))
          · exact .inl (.inl (.inr ⟨_,ad,_,y,rfl,ww⟩))
        · refine ⟨po_post (h.wf.dep (.inr c)).2 q,?_⟩
          rcases q with rfl|q
          · exact False.elim (notRW (m.casRead c) ww)
          · exact dep (control (m.compare c q ww) ww)
        · have pw := po_post p q
          refine ⟨pw,?_⟩
          rcases m.exclusive ex pw ww with rm|ct
          · exact base (.inl (.inr (.inl rm)))
          · exact dep (control ct ww)
      exact ⟨.inr info.1,fun _ => info.2,fun _ d => Relation.TransGen.trans (data d) info.2⟩
    · obtain ⟨_,v⟩ := f.1
      refine ⟨.inr (po_post (h.internal.rfi_po h.wf f) q),
        fun r => False.elim (notRW r (h.wf.rf v).1.1),?_⟩
      intro t d
      exact Relation.TransGen.trans (dep (.inr ⟨a,.inr d,f⟩)) (read v.1.1)
  exact (head_steps path start step).2.1 rx

/-- Published IMM arbitration does not need the additional read-to-write
ordering used by the strengthened result. -/
theorem immCore_to_arm : ImmCore g := by
  have o := ordered h m
  refine ⟨h.wf,o.coherent,h.atomic,?_⟩
  have edges : g.ar.Sub (order g) := by
    intro x y e
    rcases e with (((((f|⟨p,b⟩)|d)|⟨⟨byte,z,c,r⟩,_⟩)|s)|⟨p,a,w⟩)
    · exact o.observe (.inl (.inl f))
    · rcases b with l|a|f|f|⟨l,w,c,u,v⟩
      · exact o.rel p l
      · exact o.acq a p
      · exact barrier ⟨p,.inl f⟩
      · exact barrier ⟨p,.inr (.inl f)⟩
      · have wr {t} (wt : g.W t) (touch : g.touch c t) : g.Write c t :=
          touch.elim (fun r => False.elim (notRW r.1 wt)) id
        exact o.write ⟨c,h.internal.ww_co h.wf ⟨p,wr l.1 u,wr w v⟩⟩
    · exact ppo_order h m d
    · exact o.trans (o.observe (.inr ⟨⟨byte,c.1⟩,c.2⟩)) (o.observe (.inl (.inl ⟨⟨byte,r.1⟩,r.2⟩)))
    · exact o.psc_order s
    · obtain ⟨_,u,b,v⟩ := m.strong a p w
      exact o.trans (barrier ⟨u,.inr (.inl b)⟩) (barrier ⟨v,.inl b⟩)
  intro x e
  apply o.irrefl x
  exact Rel.lift (s := g.obStep ∪ covered g) edges e

end Arm
end Sinter.Memory
