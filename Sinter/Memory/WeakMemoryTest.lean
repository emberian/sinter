/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.X86Tso
import Sinter.Memory.ArmV8Ifetch
import Sinter.Memory.PerceusDrf

/-!
Kernel-checked litmus tests. Small numerical certificates supply orders
for *all* edges. No reachability oracle or enumeration of paths is used.
The tables here use non-overlapping locations and unpaired actions.
The mixed-size test below uses a separate byte-dependent source map.
-/
set_option autoImplicit false
namespace Sinter.Memory.Litmus
open ImmExec
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {E : Type}

structure Table (E : Type) where
  ev : E → Event
  sn : E → Nat
  src : E → E
  time : E → Nat
  control : E → E → Bool := fun _ _ => false

namespace Table
variable (t : Table E)
def graph : ImmExec E where
  ev := t.ev
  sn := t.sn
  src := fun _ => t.src
  mo := fun _ => t.time
  ctrl := fun i j => t.control i j = true

abbrev rw (i : E) := (t.ev i).kind = .read ∨ (t.ev i).kind = .write
abbrev st (i : E) := (t.ev i).kind = .write
abbrev rd (i : E) := (t.ev i).kind = .read
abbrev thread (i j : E) := (t.ev i).tid = (t.ev j).tid
abbrev before (i j : E) := t.thread i j ∧ t.sn i < t.sn j
abbrev overlap (i j : E) :=
  (t.ev i).addr < (t.ev j).addr + (t.ev j).byteWidth ∧
  (t.ev j).addr < (t.ev i).addr + (t.ev i).byteWidth

abbrev valid :=
  (∀ i j, t.thread i j → t.sn i = t.sn j → i = j) ∧
  (∀ i, t.rd i → t.st (t.src i) ∧ (t.ev (t.src i)).addr = (t.ev i).addr ∧
    (t.ev (t.src i)).width = (t.ev i).width ∧ (t.ev (t.src i)).value = (t.ev i).value) ∧
  (∀ i j, t.time i = t.time j → i = j) ∧
  (∀ i j, t.control i j = true → t.rd i ∧ t.before i j)

abbrev comm (i j : E) :=
  (t.rd j ∧ t.src j = i) ∨
  (t.st j ∧ t.overlap i j ∧
    ((t.st i ∧ t.time i < t.time j) ∨ (t.rd i ∧ t.time (t.src i) < t.time j)))

abbrev ranks (rank : E → Nat) := ∀ i j, t.comm i j → rank i < rank j

theorem wf (v : t.valid) : t.graph.WF := by
  refine ⟨⟨fun i j => v.1 i j,fun _ i j _ _ => v.2.2.1 i j,fun _ _ e => False.elim e,?_,
    fun _ e => False.elim e⟩,?_⟩
  rotate_left
  · rintro c i ⟨r,u⟩
    obtain ⟨w,a,b,l⟩ := v.2.1 i r
    change (t.ev i).covers c at u
    change (_ ∧ (t.ev (t.src i)).covers c) ∧
      (t.ev (t.src i)).byte c = (t.ev i).byte c
    exact ⟨⟨w,by simpa [Event.covers,Event.byteWidth,a,b] using u⟩,
      by simp [Event.byte,a,l]⟩
  · rintro x y (((d|d)|d)|d)
    · exact False.elim d
    · exact False.elim d
    · exact v.2.2.2 x y d
    · exact False.elim d

theorem atomic : t.graph.Atomic := fun _ _ m => False.elim m

theorem loc {i j : E} {c : Cell} (l : t.graph.loc c i j) :
    t.rw i ∧ t.rw j ∧ t.overlap i j := by
  have touch {x} (u : t.graph.touch c x) : t.rw x ∧ (t.ev x).covers c :=
    u.elim (fun a => ⟨.inl a.1,a.2⟩) (fun a => ⟨.inr a.1,a.2⟩)
  obtain ⟨a,b,d⟩ := touch l.1
  obtain ⟨e,f,x⟩ := touch l.2
  exact ⟨a,e,Nat.lt_of_le_of_lt b x,Nat.lt_of_le_of_lt f d⟩

theorem com {i j : E} {c : Cell} (v : t.valid) (e : t.graph.comAt c i j) : t.comm i j := by
  have l := (t.loc ((t.wf v).com_loc e)).2.2
  rcases e with ((⟨w,⟨r,rfl⟩,q⟩|q)|q)
  · exact .inr ⟨q.2.1.1,l,.inr ⟨r.1,q.2.2⟩⟩
  · exact .inr ⟨q.2.1.1,l,.inl ⟨q.1.1,q.2.2⟩⟩
  · exact .inl ⟨q.1.1,q.2⟩

theorem internal (v : t.valid) {rank : E → Nat} (r : t.ranks rank)
    (p : ∀ i j, t.before i j → t.rw i → t.rw j → t.overlap i j → rank i < rank j) :
    t.graph.Internal := by
  intro c
  apply acyclic_of_rank rank
  rintro i j (⟨e,l⟩|e)
  · obtain ⟨a,b,d⟩ := t.loc l
    exact p i j e a b d
  · exact r _ _ (t.com v e)

/-- With relaxed instructions and no dependencies the external order
contains just the communication edges. -/
theorem relaxedArm (v : t.valid) {rank : E → Nat} (r : t.ranks rank)
    (p : ∀ i j, t.before i j → t.rw i → t.rw j → t.overlap i j → rank i < rank j)
    (ordinary : ∀ i, t.rw i ∧ (t.ev i).mode = .Relaxed)
    (noCtrl : ∀ i j, t.control i j = false) : ArmV8Consistent t.graph := by
  refine ⟨t.wf v,t.internal v r p,?_,t.atomic⟩
  apply acyclic_of_rank rank
  intro i j e
  have ctrl {x y} (d : t.graph.ctrl x y) : False := Bool.noConfusion ((noCtrl x y).symm.trans d)
  rcases e with (((o|d)|a)|⟨_,b⟩)
  · apply r
    rcases o with (⟨⟨c,f⟩,_⟩|⟨⟨c,f⟩,_⟩)|⟨⟨c,f⟩,_⟩
    · exact t.com v (.inr f)
    · exact t.com v (.inl (.inl f))
    · exact t.com v (.inl (.inr f))
  · rcases d with ((((((d|d)|⟨_,d,_⟩)|⟨_,(d|⟨_,d,_⟩),_⟩)|⟨_,d,_⟩)|⟨_,(d|d),_⟩)|⟨_,(d|d),_⟩) <;>
      first | exact False.elim (ctrl d) | exact False.elim d
  · rcases a with a|⟨_,⟨_,_,m⟩,_⟩
    · exact False.elim a
    · exact False.elim m
  · have noA (x) : ¬t.graph.A x := by simp [A,graph,(ordinary x).2]
    have noL (x) : ¬t.graph.L x := by simp [L,graph,(ordinary x).2]
    have no {x k} (nk : k ≠ Kind.read) (nw : k ≠ Kind.write) (a : t.graph.isK k x) : False :=
      (ordinary x).1.elim (fun e => nk (Eq.trans (Eq.symm a) e)) (fun e => nw (Eq.trans (Eq.symm a) e))
    have noF {x} (a : t.graph.F x) : False := by
      rcases a with ((f|f)|f)|((f|f)|f) <;> exact no (by decide) (by decide) f
    exfalso
    rcases b with f|f|f|f|⟨l,_⟩|a|l|⟨_,_,_,f,_⟩|⟨_,_,_,_,f,_⟩|⟨_,_,l,_⟩ <;>
      first | exact noF f | exact no (by decide) (by decide) f | exact noL _ l | exact noA _ a

end Table

def store (tid a v : Nat) (m := Mode.Relaxed) : Event :=
  { tid, kind := .write, addr := a, value := v, mode := m }
def load (tid a v : Nat) (m := Mode.Relaxed) : Event :=
  { tid, kind := .read, addr := a, value := v, mode := m }

/-- Data initialization, data write, flag write, flag read, data read. -/
def mp (sync : Bool) : Table (Fin 5) where
  ev i := match i.val with
    | 0 => store 2 0 0
    | 1 => store 0 0 42
    | 2 => store 0 8 1 (if sync then .Release else .Relaxed)
    | 3 => load 1 8 1 (if sync then .Acquire else .Relaxed)
    | _ => load 1 0 0
  sn := Fin.val
  time := Fin.val
  src i := if i.val = 3 then 2 else 0

def mpRank (i : Fin 5) := if i.val = 1 then 6 else i.val

/-- #tooth MP permits flag=1 and stale data=0. -/
theorem mp_allowed : ArmV8Consistent (mp false).graph := by
  apply Table.relaxedArm _ (rank := mpRank) <;> decide +kernel

theorem mp_forbidden {g : ImmExec E} (h : ArmV8Consistent g)
    {d flag r v : E} (p : g.po d flag) (l : g.L flag) (f : g.rfe flag r)
    (a : g.A r) (q : g.po r v) (stale : g.fre v d) : False :=
  h.external.square (.inr ⟨p,.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))⟩)
    (.inl (.inl (.inl (.inl (.inl f)))))
    (.inr ⟨q,.inr (.inr (.inr (.inr (.inr (.inl a)))))⟩)
    (.inl (.inl (.inl (.inl (.inr stale)))))

/-- #tooth STLR and LDAR close the MP cycle. -/
theorem mp_release_acquire : ¬ArmV8Consistent (mp true).graph := by
  intro h
  exact mp_forbidden h (d := 1) (flag := 2) (r := 3) (v := 4)
    ⟨rfl,by decide⟩ ⟨rfl,.inl rfl⟩ ⟨⟨8,⟨rfl,by constructor <;> decide⟩,rfl⟩,by intro e; cases e⟩
    ⟨rfl,.inl rfl⟩ ⟨rfl,by decide⟩
    ⟨⟨0,0,⟨⟨rfl,by constructor <;> decide⟩,rfl⟩,⟨rfl,by constructor <;> decide⟩,
      ⟨rfl,by constructor <;> decide⟩,by decide⟩,by intro e; cases e⟩

def lb : Table (Fin 4) where
  ev i := match i.val with
    | 0 => load 0 0 1
    | 1 => store 0 8 1
    | 2 => load 1 8 1
    | _ => store 1 0 1
  sn := Fin.val
  time := Fin.val
  src i := if i.val = 0 then 3 else 1

/-- #tooth Relaxed LB with constant stores is allowed on ARM and
violates the requested extra no-thin-air condition. -/
theorem lb_allowed : ArmV8Consistent lb.graph := by
  apply Table.relaxedArm _ (rank := fun i => 4 - i.val + (if i.val = 2 then 5 else 0)) <;>
    decide +kernel

theorem lb_not_strengthened : ¬ImmConsistent lb.graph := by
  intro h
  exact h.noThinAir.square (i := 0) (j := 1) (k := 2) (l := 3)
    (.inl ⟨rfl,by decide⟩) (.inr ⟨8,⟨rfl,by constructor <;> decide⟩,rfl⟩)
    (.inl ⟨rfl,by decide⟩) (.inr ⟨0,⟨rfl,by constructor <;> decide⟩,rfl⟩)

namespace Table

variable (t : Table E)
abbrev visible (w r : E) := t.time w < t.sn r ∨ t.before w r
abbrev full (i : E) := (t.ev i).kind = .FenceSeqCst ∨ (t.st i ∧ (t.ev i).mode = .SeqCst)

def timed (v : t.valid) (issue : ∀ i, t.sn i ≤ t.time i)
    (immediate : ∀ i, ¬t.st i → t.time i = t.sn i)
    (fifo : ∀ i j, t.st i → t.before i j → t.st j ∨ t.full j → t.time i < t.time j)
    (after : ∀ i j, t.full i → t.before i j → t.time i < t.sn j)
    (forward : ∀ r, t.rd r → t.visible (t.src r) r ∧
      ∀ w, t.st w → t.overlap w r → t.visible w r → t.time w ≤ t.time (t.src r)) :
    TsoMachine.Trace t.graph := by
  have full' {i} (e : t.graph.full i) : t.full i := by
    rcases e with a|((⟨_,a⟩|⟨_,a⟩)|b)
    · exact .inl a
    · exact False.elim a
    · exact False.elim a
    · exact .inr b
  refine ⟨⟨t.time,issue,immediate,v.2.2.1,
    fun i j w p u => fifo i j w p (.inl u),
    fun i j w p u => fifo i j w p (.inr (full' u)),
    fun i j u => after i j (full' u),fun _ _ m => False.elim m,
    fun _ _ _ => rfl⟩,t.wf v,?_⟩
  intro c r read
  have a := forward r read.1
  exact ⟨a.1,fun w b => a.2 w b.1 (t.loc ⟨.inr b,.inl read⟩).2.2⟩

end Table

def sb : Table (Fin 6) where
  ev i := match i.val with
    | 0 => store 2 0 0
    | 1 => store 2 8 0
    | 2 => store 0 0 1
    | 3 => store 1 8 1
    | 4 => load 0 8 0
    | _ => load 1 0 0
  sn := Fin.val
  src i := if i.val = 4 then 1 else 0
  time i := if i.val = 2 || i.val = 3 then i.val + 4 else i.val

def sb_trace : TsoMachine.Trace sb.graph := by
  apply Table.timed <;> decide +kernel

theorem sb_tso : TsoConsistent sb.graph := sb_trace.consistent
theorem sb_imm : ImmConsistent sb.graph := sb_trace.compiled

/-- #tooth Simultaneously forwarded, partially overlapping byte writes. -/
theorem forwarding :
    let s := (({} : TsoMachine).enqueue 3 16 ⟨#[1,2,3,4]⟩).enqueue 3 17 ⟨#[9,8]⟩
    s.readMem 3 16 = 1 ∧ s.readMem 3 17 = 9 ∧ s.readMem 3 18 = 8 ∧
      s.readMem 3 19 = 4 ∧ (s.drain 3).readMem 2 17 = 2 := by decide +kernel

def frozen : Table (Fin 4) where
  ev i := match i.val with
    | 0 => store 0 0 42 .Plain
    | 1 => store 0 8 1 .Release
    | 2 => load 1 8 1 .Acquire
    | _ => load 1 0 42 .Plain
  sn := Fin.val
  src i := if i.val = 2 then 1 else 0
  time := Fin.val

def frozen_trace : TsoMachine.Trace frozen.graph := by
  apply Table.timed <;> decide +kernel

theorem frozen_discipline : Perceus.Discipline frozen.graph := by
  intro c i touch plain
  have key : c = 0 := by
    have locations : ∀ x, (frozen.ev x).mode = .Plain →
        (frozen.ev x).addr = 0 ∧ (frozen.ev x).width = .b1 := by decide +kernel
    have u : (frozen.ev i).covers c := touch.elim (fun e => e.2) (fun e => e.2)
    obtain ⟨a,b⟩ := locations i plain
    simp [Event.covers,Event.byteWidth,a,b,Width.bytes] at u
    omega
  subst c
  apply Perceus.Phase.immutable
  refine ⟨2,.inr (by decide),1,⟨rfl,.inl rfl⟩,?_,?_⟩
  · simp only [Write,W,isK,Event.covers,po,same,Table.graph]
    decide +kernel
  · intro r read
    have only : ∀ r, (frozen.ev r).kind = .read →
        (frozen.ev r).addr ≤ 0 → r = 3 := by decide +kernel
    obtain rfl := only _ read.1 read.2.1
    exact .inr ⟨8,2,⟨⟨rfl,by constructor <;> decide⟩,rfl⟩,
      .inl ⟨⟨rfl,.inl rfl⟩,rfl,by decide⟩⟩

/-- #tooth A published immutable object yields the constructor's byte. -/
theorem frozen_read : Latest frozen.graph 0 3 0 ∧ (frozen.ev 3).byte 0 = 42 :=
  ⟨((perceus_drf frozen_trace.compiled frozen_discipline).2 0 3
    ⟨rfl,by constructor <;> decide⟩ rfl).1,by decide⟩

def mutation : Table (Fin 2) where
  ev i := store i.val 0 (i.val + 1) .Plain
  sn := Fin.val
  src := id
  time := Fin.val

def mutation_trace : TsoMachine.Trace mutation.graph := by
  apply Table.timed <;> decide +kernel

/-- #tooth A consistent execution is not enough to discharge ownership. -/
theorem racy_mutation : ImmConsistent mutation.graph ∧ Race mutation.graph 0 0 1 := by
  have no : ∀ i j, ¬mutation.graph.hb i j := by
    intro i j p
    obtain ⟨k,_,(v|⟨_,_,⟨w,l,_⟩,_⟩)⟩ := Schedule.splitLast (r := mutation.graph.po ∪ mutation.graph.sw) p
    · exact Nat.lt_irrefl _ (show k.val < k.val from
        Nat.lt_of_lt_of_eq v.2 (Eq.symm v.1))
    · rcases l with ⟨_,a⟩|⟨a,_⟩
      · simp [L,Table.graph,mutation,store] at a
      · rcases a with (a|a)|a <;> cases a
  have touch (i) : mutation.graph.touch 0 i := .inr ⟨rfl,⟨Nat.le_refl _,Nat.lt_succ_self _⟩⟩
  exact ⟨mutation_trace.compiled,by decide,touch _,touch _,.inl rfl,.inl rfl,no _ _,no _ _⟩

/-! ## Instruction replacement

0 is an initial branch, 1 the new NOP. The writer occupies 1 through 7
and the reader 8 through 10. In variant 3 the reader can prefetch the
target before invalidation. In 1 and 2 even a late fetch can be stale. -/
abbrev Variant := Fin 4
abbrev Ins := Fin 11
def patchTable (variant : Variant) : Table Ins where
  ev i := match i.val with
    | 0 => { store 2 0 0x14000001 with width := .b4 }
    | 1 => { store 0 0 0xd503201f with width := .b4 }
    | 2 => { tid := 0, kind := if variant = 1 then .guard else .dc }
    | 3 => { tid := 0, kind := .dsb }
    | 4 => { tid := 0, kind := if variant = 2 then .guard else .ic }
    | 5 => { tid := 0, kind := .dsb }
    | 6 => { tid := 0, kind := .isb }
    | 7 => store 0 128 1 .Release
    | 8 => load 1 128 1 .Acquire
    | 9 => { tid := 1, kind := if variant = 3 then .guard else .isb }
    | _ => { tid := 1, kind := .guard }
  sn := Fin.val
  src := fun _ => 7
  time := Fin.val
  control i j := i == 8 && j == 9

def splice (v : Variant) : FetchExec Ins where
  g := (patchTable v).graph
  pc i := if i = 10 then 0 else 4096
  fromCode i := if i = 10 then some (if v = 0 then 1 else 0) else none
  lineBits := 6
  cacheTime := Fin.val

def runRank (i : Ins) : Nat := 3 * i.val + 3
def fetchRank (v : Variant) (i : Ins) : Nat :=
  if v = 3 ∧ 8 ≤ i.val then i.val - 3 else 3 * i.val + 2

open FetchExec

theorem splice_valid (v : Variant) : (patchTable v).valid := by
  revert v
  decide +kernel

theorem splice_rank (v : Variant) : (patchTable v).ranks Fin.val := by
  revert v
  decide +kernel

theorem exec_rank (v : Variant) (i j : Ins) (e : (splice v).execute i j) :
    runRank i < runRank j := by
  have valid := splice_valid v
  have wf := (patchTable v).wf valid
  suffices i.val < j.val by unfold runRank; omega
  have rank {c} (e : (splice v).g.comAt c i j) :=
    splice_rank v i j ((patchTable v).com valid e)
  rcases e with ((((((⟨⟨c,f⟩,_⟩|⟨c,f⟩)|t)|d)|a)|b)|k)
  · exact rank (.inr f)
  · exact rank (.inl (.inl f))
  · exact t.2.2.2
  · rcases d with (((((d|d)|⟨_,d,rfl,_⟩)|⟨_,(d|⟨_,d,_⟩),rfl,_⟩)|⟨_,d,_⟩)|⟨_,(d|d),_⟩) <;>
      first | exact (wf.dep (.inl (.inr d))).2.2 | exact False.elim d
  · rcases a with m|⟨_,⟨_,_,m⟩,_⟩ <;> exact False.elim m
  · exact b.1.2
  · exact k.1.2

theorem splice_sync : ∀ v i w j, (splice v).ifr i w → (splice v).iseq w j →
    fetchRank v i < runRank j := by
  have stale : ∀ (v : Variant) (i w old : Ins), (splice v).irf old i →
      (splice v).g.W w → (splice v).cmo old w → v ≠ 0 ∧ i = 10 := by
    simp only [irf,cmo,cache,scl,W,isK]
    decide +kernel
  have valid : ∀ (v : Variant) (d j : Ins), (splice v).g.isK .dc d →
      (splice v).g.isK .ic j → (v = 0 ∨ v = 3) ∧ j = 4 := by
    unfold isK
    decide +kernel
  rintro v i w j ⟨old,f,s,_,c⟩ ⟨_,ic,d,dc,_⟩
  obtain ⟨ne,rfl⟩ := stale v i w old f s c
  obtain ⟨q,rfl⟩ := valid v d j dc ic
  obtain rfl := q.resolve_left ne
  decide +kernel

theorem splice_consistent (v : Variant) : IfetchConsistent (splice v) := by
  have valid := splice_valid v
  refine ⟨(patchTable v).wf valid,
    (patchTable v).internal valid (splice_rank v) (fun _ _ p _ _ _ => p.2),
    (patchTable v).atomic,?_,?_,?_,by change 2 ≤ 6; decide,?_,?_,?_⟩
  · revert v
    simp only [ValidText,irf,W,isK]
    decide +kernel
  · revert v
    decide +kernel
  · revert v
    simp only [W,isK]
    decide +kernel
  · exact fun _ _ _ _ _ e => Fin.ext e
  · rintro i j ⟨c,u,l,b⟩
    have ov := ((patchTable v).loc ⟨.inr u,.inr l⟩).2.2
    have aligned : ∀ v i j, (patchTable v).st i → (patchTable v).st j →
        (patchTable v).overlap i j → (splice v).scl i j := by
      unfold scl
      decide +kernel
    exact ⟨.inl u.1,.inl l.1,aligned v i j u.1 l.1 ov,b⟩
  · apply byRank _ runRank (fetchRank v) (exec_rank v)
    · revert v
      decide +kernel
    · revert v
      simp only [fpo,po,same]
      decide +kernel
    · revert v
      simp only [isK,fpo,po,same]
      decide +kernel
    · revert v
      unfold irf
      decide +kernel
    · exact splice_sync v

def synchronized : (splice 0).HotSplice 1 10 :=
  ⟨2,3,4,5,6,7,8,9,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,.inl rfl⟩,
    ⟨rfl,.inl rfl⟩,rfl,rfl,rfl,⟨rfl,by decide⟩,⟨rfl,by decide⟩,⟨rfl,by decide⟩,
    ⟨rfl,by decide⟩,⟨rfl,by decide⟩,⟨rfl,by decide⟩,
    ⟨⟨128,⟨rfl,by constructor <;> decide⟩,rfl⟩,by intro e; cases e⟩,rfl,⟨rfl,by decide⟩⟩

theorem fresh_splice : IfetchConsistent (splice 0) ∧ (splice 0).irf 1 10 ∧
    ¬(splice 0).irf 0 10 :=
  ⟨splice_consistent _,rfl,hotSplice_ifetch_coherent (splice_consistent _) synchronized
    ⟨0,⟨rfl,by constructor <;> decide⟩,⟨rfl,by constructor <;> decide⟩,by decide⟩⟩

/-- #tooth Omit the clean. -/
theorem stale_without_dc : IfetchConsistent (splice 1) ∧ (splice 1).irf 0 10 :=
  ⟨splice_consistent _,rfl⟩
/-- #tooth Omit the broadcast invalidation. -/
theorem stale_without_ic : IfetchConsistent (splice 2) ∧ (splice 2).irf 0 10 :=
  ⟨splice_consistent _,rfl⟩
/-- #tooth An acquiring reader with only a branch can fetch stale code. -/
theorem stale_without_isb : IfetchConsistent (splice 3) ∧ (splice 3).irf 0 10 :=
  ⟨splice_consistent _,rfl⟩

/-! ## Connecting the executable FIFO to the timed witness -/
namespace SBuffer
open TsoMachine
abbrev Idx := Fin 6

def shared (r : Idx) : List Idx :=
  if r = 0 then [] else if r = 1 then [0] else [1,0]
def pending (r : Idx) : List Idx :=
  if r = 4 then [2] else if r = 5 then [3] else []
def packet (w : Idx) : Packet :=
  ((sb.ev w).addr.toUInt64,⟨#[(sb.ev w).value.toUInt8]⟩)

theorem readCases {c : Cell} {r : Idx} (hr : sb.graph.Read c r) :
    (r = 4 ∧ c = 8) ∨ (r = 5 ∧ c = 0) := by
  have z : ∀ i, (sb.ev i).kind = .read → i = 4 ∨ i = 5 := by decide +kernel
  have a := hr.2
  rcases z r hr.1 with rfl|rfl
  · change 8 ≤ c ∧ c < 8+1 at a
    exact .inl ⟨rfl,Nat.le_antisymm (Nat.le_of_lt_succ a.2) a.1⟩
  · change 0 ≤ c ∧ c < 0+1 at a
    exact .inr ⟨rfl,Nat.le_antisymm (Nat.le_of_lt_succ a.2) a.1⟩

def replaySB : Replay sb.graph := by
  refine ⟨sb_trace.toTimeline,sb_trace.labels.toShape,packet,fun _ => 0,
    shared,pending,?_,?_,?_,?_,?_,?_⟩
  · intro c r hr
    rcases readCases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold W isK <;> decide +kernel
  · simp only [W,isK]
    decide +kernel
  · simp only [W,isK,po,same]
    decide +kernel
  · decide +kernel
  · intro c r hr
    rcases readCases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  · intro c r hr
    rcases readCases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

open ZellicX86

/-- #tooth Invoke the real scalar Prog primitives on the same machine.
The local interpreter is arbitrary since neither program asks it for a
register or system service. -/
theorem runSB (other : Unit → (op : Op) → Req (op.Ret × Unit)) :
    (do
      let some (_,_,s) ← TsoMachine.run other 0 {} () (Prog.write ⟨0,false⟩ 8 1)
        | return none
      let some (_,_,t) ← TsoMachine.run other 1 s () (Prog.write ⟨8,false⟩ 8 1)
        | return none
      let some (a,_,u) ← TsoMachine.run other 0 t () (Prog.read ⟨8,false⟩ 8)
        | return none
      let some (b,_,_) ← TsoMachine.run other 1 u () (Prog.read ⟨0,false⟩ 8)
        | return none
      return some (a,b) : Req (Option (BitVec 8 × BitVec 8))) = .pure (some (0,0)) := by
  simp only [run_store,run_read, Bind.bind, Req.bind, enqueue, setBuffer]
  rfl

theorem runLock (other : Unit → (op : Op) → Req (op.Ret × Unit)) :
    let s := ({} : TsoMachine).enqueue 0 0 ⟨#[7]⟩
    (do
      let some (old,_,t) ← TsoMachine.run other 0 s ()
          (Prog.lockedRmw ⟨0,false⟩ 8 (fun x => x + 1)) | return none
      return some (old,t.readMem 1 0,t.buffer 0) :
        Req (Option (BitVec 8 × UInt8 × StoreBuffer))) = .pure (some (7,8,[])) := by
  dsimp only
  rw [run_locked _ _ _ _ _ _ _ rfl]
  rfl

end SBuffer

theorem compiled_relaxed (t : Table E)
    (ctrl : ∀ i j, t.control i j = false)
    (writes : ∀ i j, t.st i → t.st j → t.thread i j → t.overlap i j → i = j) :
    Arm.Compiled t.graph := by
  refine ⟨?_,?_,fun _ _ ⟨_,r⟩ => False.elim r,fun _ _ _ d => False.elim d,
    fun _ _ d => False.elim d,fun _ _ s => False.elim s⟩
  · rintro i j ⟨⟨_,a,b,_⟩,same⟩
    have e := writes i j a.1 b.1 same (t.loc ⟨.inr a,.inr b⟩).2.2
    subst j
    exact .inl fun _ u => u
  · intro i j k d
    exact False.elim (Bool.noConfusion ((ctrl i j).symm.trans d))

theorem lb_core : ImmCore lb.graph :=
  Arm.immCore_to_arm lb_allowed (compiled_relaxed lb (by decide +kernel) (by decide +kernel))

theorem mp_imm : ImmConsistent (mp false).graph := by
  apply Arm.imm_to_arm mp_allowed (compiled_relaxed _ (by decide +kernel) (by decide +kernel))
  intro x y a p b
  have no : ∀ i j, (mp false).rd i → (mp false).before i j → ¬(mp false).st j := by decide +kernel
  exact False.elim (no x y a p b)

/-- #tooth A dependency on each read closes LB in the ARM model. -/
theorem lb_dependency {g : ImmExec E} (h : ArmV8Consistent g)
    {x y u v : E} (a : g.ctrl x y) (b : g.rfe y u) (c : g.ctrl u v)
    (d : g.rfe v x) : False := by
  obtain ⟨_,p⟩ := b.1
  obtain ⟨_,q⟩ := d.1
  exact h.external.square (.inl (.inl (.inr (Arm.control a (h.wf.rf p).1.1))))
    (.inl (.inl (.inl (.inl (.inl b)))))
    (.inl (.inl (.inr (Arm.control c (h.wf.rf q).1.1))))
    (.inl (.inl (.inl (.inl (.inl d)))))

/-! ## Local scheduling and overlapping accesses -/

def guardTable : Table (Fin 3) where
  ev i := match i.val with
    | 0 => store 0 8 42 .Plain
    | 1 => load 0 8 42 .Plain
    | _ => { tid := 0, kind := .guard, mode := .Plain }
  sn := Fin.val
  src := fun _ => 0
  time := Fin.val

def guard_trace : TsoMachine.Trace guardTable.graph := by
  apply Table.timed <;> decide +kernel

def unhoist (i : Fin 3) := if i.val = 0 then 0 else 3 - i.val

theorem guard_hoisted :
    ImmConsistent (Schedule.reindex guardTable.graph unhoist) ∧
    ∀ c, guardTable.graph.Read c 1 → 8 ≤ c ∧ c < 9 := by
  have a : Schedule.Ordinary guardTable.graph 2 :=
    ⟨rfl,.inr (.inr rfl),fun ⟨_,e⟩ => e,fun ⟨_,e⟩ => e⟩
  have b : Schedule.Ordinary guardTable.graph 1 :=
    ⟨rfl,.inl rfl,fun ⟨_,e⟩ => e,fun ⟨_,e⟩ => e⟩
  apply Schedule.hoist_load (x := 2) (y := 1) (n := unhoist) guard_trace.compiled rfl rfl
    (fun c => 8 ≤ c ∧ c < 9) (fun _ e => e) a b ⟨rfl,by decide⟩
  · simp only [Schedule.reindex,po,same]
    decide +kernel
  · rintro (((e|e)|e)|e) <;> cases e
  · exact fun _ e => e

/-- The tag overwrites bytes 4 and 5 of the original header. The payload
at offset 8 is disjoint. A wide read reconstructs the updated header. -/
def header : ImmExec (Fin 4) where
  ev i := match i.val with
    | 0 => { store 0 0 0x0807123400000001 .Plain with width := .b8 }
    | 1 => { store 0 4 0x5678 .Plain with width := .b2 }
    | 2 => { store 0 8 0xabcdef .Plain with width := .b8 }
    | _ => { load 0 0 0x0807567800000001 .Plain with width := .b8 }
  sn := Fin.val
  src c _ := if c = 4 ∨ c = 5 then 1 else 0
  mo _ := Fin.val

theorem header_read : ∀ c, header.Read c 3 →
    header.Write c (header.src c 3) ∧ (header.ev (header.src c 3)).byte c = (header.ev 3).byte c := by
  have all : ∀ c : Fin 8, (header.ev (header.src c.val 3)).kind = .write ∧
      ((header.ev (header.src c.val 3)).addr ≤ c.val ∧ c.val <
        (header.ev (header.src c.val 3)).addr + (header.ev (header.src c.val 3)).byteWidth) ∧
      (header.ev (header.src c.val 3)).byte c.val = (header.ev 3).byte c.val := by decide +kernel
  intro c r
  have a := all ⟨c,r.2.2⟩
  exact ⟨⟨a.1,a.2.1⟩,a.2.2⟩

theorem header_disjoint : ¬∃ c, header.loc c 2 3 := by
  rintro ⟨c,u,v⟩
  have lo : 8 ≤ c := u.elim (fun a => a.2.1) (fun a => a.2.1)
  have hi : c < 8 := v.elim (fun a => a.2.2) (fun a => a.2.2)
  exact Nat.not_le_of_lt hi lo

/-- #tooth Encoding checks with nonzero register fields and a near miss.
The architectural alias for OR is LDSETAL. -/
theorem decode_examples :
    decodeArmV8AtomicOrBarrier 0xc8dffda0 = some ⟨.ldar,3,13,0,0⟩ ∧
    decodeArmV8AtomicOrBarrier 0xc89ffda0 = some ⟨.stlr,3,13,0,0⟩ ∧
    decodeArmV8AtomicOrBarrier 0xc8a17c62 = some ⟨.cas,3,3,2,1⟩ ∧
    decodeArmV8AtomicOrBarrier 0xc8e17c62 = some ⟨.casa,3,3,2,1⟩ ∧
    decodeArmV8AtomicOrBarrier 0xc8a1fc62 = some ⟨.casl,3,3,2,1⟩ ∧
    decodeArmV8AtomicOrBarrier 0xc8e1fc62 = some ⟨.casal,3,3,2,1⟩ ∧
    decodeArmV8AtomicOrBarrier 0xf8e10062 = some ⟨.ldaddal,3,3,2,1⟩ ∧
    decodeArmV8AtomicOrBarrier 0xf8e13062 = some ⟨.ldsetal,3,3,2,1⟩ ∧
    decodeArmV8AtomicOrBarrier 0xf8e18062 = some ⟨.swpal,3,3,2,1⟩ ∧
    decodeArmV8AtomicOrBarrier 0xd5033bbf = some { op := .dmbIsh } ∧
    decodeArmV8AtomicOrBarrier 0xd50339bf = some { op := .dmbIshld } ∧
    decodeArmV8AtomicOrBarrier 0xd5033abf = some { op := .dmbIshst } ∧
    decodeArmV8AtomicOrBarrier 0xd5033b9f = some { op := .dsbIsh } ∧
    decodeArmV8AtomicOrBarrier 0xd5033fdf = some { op := .isb } ∧
    decodeArmV8AtomicOrBarrier 0xd50b7b2c = some { op := .dcCvau, rt := 12 } ∧
    decodeArmV8AtomicOrBarrier 0xd50b752d = some { op := .icIvau, rt := 13 } ∧
    decodeArmV8AtomicOrBarrier 0xd503201f = none := by decide +kernel

/-! ## RMW and limits of unsynchronized transformations -/

def releaseTable : Table (Fin 4) where
  ev i := match i.val with
    | 0 => store 0 0 5 .Release
    | 1 => load 1 0 5
    | 2 => store 1 0 6
    | _ => load 2 0 6 .Acquire
  sn := Fin.val
  time := Fin.val
  src i := if i.val = 3 then 2 else 0

def releaseGraph : ImmExec (Fin 4) :=
  { releaseTable.graph with rmw := fun i j => i = 1 ∧ j = 2 }

def releaseTrace : TsoMachine.Trace releaseGraph := by
  let t : TsoMachine.Trace releaseTable.graph := by apply Table.timed <;> decide +kernel
  have pair : ∀ ⦃i j⦄, releaseGraph.rmw i j →
      releaseGraph.po i j ∧ ¬(releaseGraph.po ⨾ releaseGraph.po) i j := by
    rintro i j ⟨rfl,rfl⟩
    refine ⟨⟨rfl,by decide⟩,?_⟩
    rintro ⟨k,a,b⟩
    have u : 1 < k.val := a.2
    have v : k.val < 2 := b.2
    omega
  have wf := t.labels
  refine ⟨⟨Fin.val,fun _ => Nat.le_refl _,fun _ _ => rfl,fun _ _ => Fin.ext,
      fun _ _ _ p _ => p.2, fun _ _ _ p _ => p.2, fun _ _ _ p => p.2,
      ?_,fun _ _ _ => rfl⟩,⟨⟨wf.serial,wf.total,?_,wf.dep,?_⟩,wf.reads⟩,?_⟩
  · rintro i j ⟨rfl,rfl⟩; decide
  · rintro i j ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,pair ⟨rfl,rfl⟩⟩
  · exact fun _ h => False.elim h
  · exact t.forward

/-- #tooth An acquiring load reads from a relaxed RMW and synchronizes
with the release at the head, across three distinct threads. -/
theorem release_sequence : ImmConsistent releaseGraph ∧ releaseGraph.sw 0 3 := by
  have f : releaseGraph.rfAt 0 0 1 := ⟨⟨rfl,by constructor <;> decide⟩,rfl⟩
  have v : releaseGraph.rfAt 0 2 3 := ⟨⟨rfl,by constructor <;> decide⟩,rfl⟩
  have link : releaseGraph.link 0 0 2 := ⟨_,.inl rfl,_,f,rfl,rfl⟩
  exact ⟨releaseTrace.compiled,0,2,⟨0,.inl ⟨rfl,rfl,.inl rfl⟩,
    (releaseTrace.labels.rf f).1,(releaseTrace.labels.rf v).1,.inr (.inr (.single link))⟩,
    3,.inr ⟨_,.inl rfl,v,by intro e; cases e⟩,.inl ⟨rfl,rfl,.inl rfl⟩⟩

def unguarded : Table (Fin 4) :=
  { lb with
    ev := fun i => { lb.ev i with mode := .Plain }
    sn := fun i => (i.val + 3) % 4
    time := fun i => (i.val + 3) % 4 }

/-- #tooth Even when the addresses are disjoint and the store is
constant, restoring load-before-store in a racing program can introduce
a causality cycle. This is the reason for Swap.causal. -/
theorem unguarded_swap :
    ImmConsistent unguarded.graph ∧
    ¬ImmConsistent (Schedule.reindex unguarded.graph Fin.val) := by
  have t : TsoMachine.Trace unguarded.graph := by apply Table.timed <;> decide +kernel
  refine ⟨t.compiled,?_⟩
  intro h
  exact h.noThinAir.square (i := 0) (j := 1) (k := 2) (l := 3)
    (.inl ⟨rfl,by decide⟩) (.inr ⟨8,⟨rfl,by constructor <;> decide⟩,rfl⟩)
    (.inl ⟨rfl,by decide⟩) (.inr ⟨0,⟨rfl,by constructor <;> decide⟩,rfl⟩)

def consumeTable : Table (Fin 4) :=
  { frozen with ev := fun i => if i = 2 then load 1 8 1 else frozen.ev i }

def consumeGraph : ImmExec (Fin 4) :=
  { consumeTable.graph with addr := fun i j => i = 2 ∧ j = 3 }

/-- #tooth Address order alone does not give IMM synchronizes-with. -/
theorem dependency_only :
    ImmConsistent consumeGraph ∧ consumeGraph.addr 2 3 ∧ ¬consumeGraph.hb 0 3 := by
  let t : TsoMachine.Trace consumeTable.graph := by apply Table.timed <;> decide +kernel
  have wf := t.labels
  have trace : TsoMachine.Trace consumeGraph := by
    refine ⟨⟨Fin.val,fun _ => Nat.le_refl _,fun _ _ => rfl,fun _ _ => Fin.ext,
      fun _ _ _ p _ => p.2,fun _ _ _ p _ => p.2,fun _ _ _ p => p.2,
      fun _ _ e => False.elim e,fun _ _ _ => rfl⟩,
      ⟨⟨wf.serial,wf.total,wf.pair,?_,wf.strongWrite⟩,wf.reads⟩,t.forward⟩
    rintro i j (((d|⟨rfl,rfl⟩)|d)|d)
    · exact False.elim d
    · exact ⟨rfl,rfl,by decide⟩
    · cases d
    · exact False.elim d
  have none (x y) : ¬consumeGraph.sw x y := by
    rintro ⟨_,_,_,r,_,(⟨_,a⟩|⟨_,f⟩)⟩
    · have no : ∀ i, ¬consumeGraph.A i := by
        simp only [A,R,isK]
        decide +kernel
      exact no _ a
    · have no : ∀ i, ¬consumeGraph.FA i := by
        intro i
        have t : ∀ i, consumeTable.rw i := by decide +kernel
        rcases t i with k|k <;> change (consumeGraph.ev i).kind = _ at k <;>
          rintro ((a|a)|a) <;> simp [SC,isK,k] at a
      exact no _ f
  have localOnly {x y} (p : consumeGraph.hb x y) : consumeGraph.po x y := by
    induction p with
    | single e => exact e.resolve_right (none _ _)
    | tail _ e ih => exact po_trans ih (e.resolve_right (none _ _))
  exact ⟨trace.compiled,⟨rfl,rfl⟩,fun p => by have q := (localOnly p).1; cases q⟩

def header_trace : TsoMachine.Trace header := by
  have only : ∀ i, header.R i → i = 3 := by unfold R isK; decide +kernel
  refine ⟨⟨Fin.val,fun _ => Nat.le_refl _,fun _ _ => rfl,fun _ _ => Fin.ext,
    fun _ _ _ p _ => p.2,fun _ _ _ p _ => p.2,fun _ _ _ p => p.2,
    fun _ _ e => False.elim e,fun _ _ _ => rfl⟩,
    ⟨⟨fun _ _ _ => Fin.ext,fun _ _ _ _ _ => Fin.ext,fun _ _ e => False.elim e,
      ?_,fun _ e => False.elim e⟩,?_⟩,?_⟩
  · rintro i j (((e|e)|e)|e) <;> exact False.elim e
  · intro c i u
    obtain rfl := only _ u.1
    exact header_read _ u
  · intro c i u
    obtain rfl := only _ u.1
    have ok : ∀ b : Fin 8,
        TsoMachine.visible header Fin.val (header.src b.val 3) 3 ∧
        ∀ w, header.Write b.val w → TsoMachine.visible header Fin.val w 3 →
          w.val ≤ (header.src b.val 3).val := by
      simp only [TsoMachine.visible,po,same,Write,W,isK,Event.covers]
      decide +kernel
    exact ok ⟨c,u.2.2⟩

theorem header_owner (rc : Nat) (lease : Bool) (privatePhase : rc = 1 ∨ lease = true) :
    Perceus.Discipline header := by
  intro c _ _ _
  have owner : ∀ i, (header.ev i).tid = 0 := by decide +kernel
  exact .privateSlot ⟨0,rc,lease,privatePhase,fun i _ => owner i⟩

def original (i : Fin 4) := if i.val < 2 then i.val else 5 - i.val

/-- #tooth Move the header read before a disjoint payload store. Its tag
bytes still come from the narrow write. -/
theorem header_swap : ImmConsistent (Schedule.reindex header original) ∧
    Latest header 4 3 1 ∧ Latest header 6 3 0 := by
  have owned := header_owner 1 false (.inl rfl)
  have leased := header_owner 2 true (.inr rfl)
  have drf := (perceus_drf header_trace.compiled leased).2
  refine ⟨?_,(drf 4 3 ⟨rfl,by constructor <;> decide⟩ rfl).1,
    (drf 6 3 ⟨rfl,by constructor <;> decide⟩ rfl).1⟩
  apply Schedule.perceus_swap header_trace.compiled owned (x := 3) (y := 2)
    ⟨rfl,.inl rfl,fun ⟨_,e⟩ => e,fun ⟨_,e⟩ => e⟩
    ⟨rfl,.inr (.inl rfl),fun ⟨_,e⟩ => e,fun ⟨_,e⟩ => e⟩ ⟨rfl,by decide⟩
  · simp only [Schedule.reindex,po,same]
    decide +kernel
  · exact fun c l => header_disjoint ⟨c,l.2,l.1⟩
  · rintro (((e|e)|e)|e) <;> exact e
  · exact fun _ e => e

theorem guard_bypass : ImmConsistent (Schedule.bypass guardTable.graph 1) :=
  Schedule.bypass_sound guard_trace.compiled
    ⟨rfl,.inl rfl,fun ⟨_,e⟩ => e,fun ⟨_,e⟩ => e⟩ rfl

end Sinter.Memory.Litmus

open Sinter.Memory Sinter.Memory.Litmus

#print axioms ImmExec.Ordered.strengthen
#print axioms perceus_drf
#print axioms Schedule.local_reorder_sound
#print axioms Schedule.hoist_load
#print axioms TsoMachine.Replay.consistent
#print axioms TsoMachine.Trace.consistent
#print axioms Tso.imm_to_x86
#print axioms sb_allowed
#print axioms sb_mfence_impossible
#print axioms SBuffer.runSB
#print axioms SBuffer.runLock
#print axioms SBuffer.replaySB
#print axioms sb_imm
#print axioms exclusiveLoad_decode
#print axioms exclusiveStore_decode
#print axioms Arm.immCore_to_arm
#print axioms Arm.imm_to_arm
#print axioms mp_allowed
#print axioms mp_release_acquire
#print axioms mp_imm
#print axioms lb_core
#print axioms lb_not_strengthened
#print axioms lb_dependency
#print axioms hotSplice_ifetch_coherent
#print axioms fresh_splice
#print axioms stale_without_dc
#print axioms stale_without_ic
#print axioms stale_without_isb
#print axioms frozen_read
#print axioms racy_mutation
#print axioms guard_hoisted
#print axioms header_read
#print axioms decode_examples

#print axioms release_sequence
#print axioms unguarded_swap
#print axioms dependency_only
#print axioms Tso.lower_full
#print axioms fenced_zero_impossible
#print axioms TsoMachine.run_mfence
#print axioms Arm.exclusive_mapping
#print axioms Arm.cas_orders
#print axioms Arm.lower_orders
#print axioms Schedule.hoist_paths
#print axioms Schedule.perceus_swap
#print axioms guard_bypass
#print axioms header_swap
#print axioms hotSplice_fetches_patch
