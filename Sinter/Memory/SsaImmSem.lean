/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.PerceusDrf
import Sinter.Core.SuperblockSched
import Sinter.Backend.SsaFlow

/-! Finite candidate executions. A tick retires one decoded slot. Before
executing it the reader can receive different bytes in its read footprint.
All other effects, including calls, traps and snapshots, use Ir.stepState.
The enumeration is a linear extension of hb, not a visibility order.
Slot zero is reserved for explicit initial writes. -/

set_option autoImplicit false
namespace Sinter.Memory
open Sinter.Ir ImmExec

namespace Ssa

def mode : MemOrder → Mode
  | .relaxed => .Relaxed | .acquire => .Acquire | .release => .Release
  | .acqRel => .AcqRel | .seqCst => .SeqCst

def width : MemWidth → Width
  | .w8 => .b1 | .w16 => .b2 | .w32 => .b4 | .w64 => .b8 | .w128 => .b16

theorem width_bytes (w : MemWidth) : (width w).bytes = w.bytes := by cases w <;> rfl

/-- A relaxed fence is a marker without FA or FL edges. -/
def fenceKind : MemOrder → Kind
  | .relaxed => .guard | .acquire => .FenceAcq | .release => .FenceRel
  | .acqRel => .FenceAcqRel | .seqCst => .FenceSeqCst

def access (t : Nat) (k : Kind) (o : Mode) (a : Nat) (w : Width) (v : Nat) : Event :=
  ⟨t,k,o,a,w,v % (2 ^ (8 * w.bytes))⟩

def slice (t : Nat) (v : ArenaView) (i : UInt64) (d : UInt32) (w : MemWidth)
    (store : Option (UInt64 × UInt64)) : Event :=
  let a := v.basePtr.toNat + v.maskedOff i d
  let (lo,hi) := store.getD (v.readMasked128 i d)
  access t (if store.isSome then .write else .read) .Plain a (width w)
    (if w == .w128 then lo.toNat + (hi.toNat <<< 64)
     else (if store.isSome then lo else v.readMasked w true i d).toNat)

open Sinter.Core.SuperblockSched in
theorem typed_load {L : Layout} (t : Nat) (b : Heap L) (p : TypedPtr L) :
    slice t (arena0 b) (rdReg L.roots p.base) p.disp .w64 none =
      access t .read .Plain (L.zero.basePtr.toNat + p.offset) .b8 (load b p).toNat := by
  rw [(load_arena0 b p).2]
  have e : (arena0 b).maskedOff (rdReg L.roots p.base) p.disp = p.offset := p.exactOff
  simp only [slice,e]
  rfl

open Sinter.Core.SuperblockSched in
theorem typed_store {L : Layout} (t : Nat) (b : Heap L) (p : TypedPtr L) (x hi : UInt64) :
    slice t (arena0 b) (rdReg L.roots p.base) p.disp .w64 (some (x,hi)) =
      access t .write .Plain (L.zero.basePtr.toNat + p.offset) .b8 x.toNat ∧
    arena0 (store b p x) = (arena0 b).writeMasked .w64 (rdReg L.roots p.base) p.disp x := by
  refine ⟨?_,store_arena0 b p x⟩
  have e : (arena0 b).maskedOff (rdReg L.roots p.base) p.disp = p.offset := p.exactOff
  simp only [slice,e]
  rfl

def atomic (t : Nat) (v : ArenaView) (i : UInt64) (d : UInt32) (o : MemOrder)
    (read : Bool) (update : UInt64 → Option UInt64) : List Event :=
  let j := ArenaView.atomicIndex i d
  let a := v.basePtr.toNat + v.maskedOff j 0
  let old := v.readMasked .w64 true j 0
  (if read then [access t .read (mode o) a .b8 old.toNat] else []) ++
    ((update old).toList.map fun x => access t .write (mode o) a .b8 x.toNat)

/-- A missing view traps before issuing a memory access. viewLen reads
immutable descriptor metadata. Shape operations must first be lowered. -/
def events (t : Nat) (s : ExecState) (sl : SinterSlot) : List Event :=
  let r := rdReg s.regs
  let atView := fun (v : UInt16) (f : ArenaView → List Event) =>
    ((s.arenas[v.toNat]?).map f).getD []
  match sl with
  | .sliceLoad w _ _ v i _ d => atView v fun b => [slice t b (r i) d w none]
  | .sliceStore w _ v i x _ d =>
    atView v fun b => [slice t b (r i) d w (some (r x,rdReg s.regsHi x))]
  | .atomicLoad64 _ _ o v i _ d => atView v fun b => atomic t b (r i) d o true (fun _ => none)
  | .atomicStore64 _ o v i x _ d => atView v fun b => atomic t b (r i) d o false (fun _ => some (r x))
  | .atomicCas64 _ _ o v i x y _ d => atView v fun b =>
    atomic t b (r i) d o true (fun old => if old == r x then some (r y) else none)
  | .atomicRmw64 op _ _ o v i x _ d => atView v fun b =>
    atomic t b (r i) d o true (fun old => some (op.apply old (r x)))
  | .atomicOr64 _ v x _ => atView v fun b => atomic t b 0 0 .acqRel true (fun old => some (old ||| r x))
  | .atomicFence _ o _ => [{tid := t, kind := fenceKind o, mode := mode o}]
  | _ => []

/-- Jump argument lists are assigned simultaneously. Origins are dynamic
read identities, so a loop iteration never reuses the previous definition. -/
abbrev Bank (E : Type) := VReg → ESet E
structure Flow (E : Type) where
  bank : Bank E := fun _ _ => False
  stack : List (VReg × Bank E) := []
  branch : ESet E := fun _ => False

variable {E : Type}
namespace Flow
def uses (b : Bank E) (xs : List VReg) : ESet E := fun e => ∃ r, r ∈ xs ∧ b r e

def bind (src dst : Bank E) (xs ys : List VReg) : Bank E :=
  (xs.zip ys).foldl (fun acc (x,y) r => if r = y then src x else acc r) dst

def index : SinterSlot → List VReg
  | .sliceLoad _ _ _ _ i .. | .sliceStore _ _ _ i .. | .atomicLoad64 _ _ _ _ i ..
  | .atomicStore64 _ _ _ i .. | .atomicCas64 _ _ _ _ i .. | .atomicRmw64 _ _ _ _ _ i .. => [i]
  | _ => []

def value : SinterSlot → List VReg
  | .sliceStore _ _ _ _ x .. | .atomicStore64 _ _ _ _ x .. | .atomicOr64 _ _ x ..
  | .atomicRmw64 _ _ _ _ _ _ x .. | .atomicCas64 _ _ _ _ _ _ x .. => [x]
  | _ => []

def expected : SinterSlot → List VReg
  | .atomicCas64 _ _ _ _ _ x .. => [x]
  | _ => []

def test : SinterSlot → List VReg
  | .brCond c .. | .brTable c .. => [c]
  | _ => []

def update (f : Flow E) (m : SinterModule) (fn : SinterFunc) (s : ExecState)
    (sl : SinterSlot) (read : ESet E) : Flow E :=
  let args := fun (off : UInt16) (n : UInt8) => (fn.getArgs off n).getD []
  let move := fun (dest : SinterFunc) (block : UInt16) (base : Bank E) (off : UInt16) (n : UInt8) =>
    let b := dest.blocks[block.toNat]!
    bind f.bank base (args off n) ((dest.getArgs b.paramsOff b.paramsCnt).getD [])
  let branch := f.branch ∪ uses f.bank (test sl)
  let blank : Bank E := fun _ _ => False
  match sl with
  | .br b a n _ => {f with bank := move fn b f.bank a n}
  | .brCond c y a n z b k _ =>
    {f with branch, bank := if rdReg s.regs c != 0 then move fn y f.bank a n else move fn z f.bank b k}
  | .brTable .. => {f with branch}
  | .call _ d _ callee a n _ =>
    {f with bank := move m.funcs[callee.toNat]! 0 blank a n, stack := (d,f.bank) :: f.stack}
  | .tailCall callee a n _ => {f with bank := move m.funcs[callee.toNat]! 0 blank a n}
  | .ret _ x _ => match f.stack with
    | [] => f
    | (d,b) :: rest => {f with bank := fun r => if r = d then f.bank x else b r, stack := rest}
  | _ =>
    let parents := match sl with
      | .sliceLoad .. | .atomicLoad64 .. | .atomicCas64 .. | .atomicRmw64 .. => read
      | _ => uses f.bank (Backend.slotUses fn sl)
    {f with bank := fun r => if r ∈ Backend.slotDefs sl then parents else f.bank r}

end Flow

def entry (m : SinterModule) (args : List UInt64) (a : Array ArenaView) : Option ExecState :=
  if hf : m.entryFunc.toNat < m.funcs.size then
    let fn := m.funcs[m.entryFunc.toNat]
    if hb : 0 < fn.blocks.size then
      let b := fn.blocks[0]
      match fn.getArgs b.paramsOff b.paramsCnt with
      | some xs => if xs.length == args.length then
          some { funcId := m.entryFunc, blkId := 0, pc := b.startOp,
                 regs := bindParams (Array.replicate fn.numRegs.toNat 0) xs args,
                 frames := [], arenas := a, snaps := [] }
        else none
      | none => none
    else none
  else none

theorem eval_entry (fuel : Nat) (m : SinterModule) (args : List UInt64) (a : Array ArenaView) :
    evalModule fuel m args a = (entry m args a).bind (runSteps fuel m) := by
  unfold evalModule entry
  split
  · dsimp only
    split
    · split
      · rename_i e
        rw [e]
        dsimp only
        split <;> rfl
      · rename_i e
        rw [e]
        rfl
    · rfl
  · rfl

structure World where
  threads : Nat → Option StepOutcome
  arenas : Array ArenaView

def memory : StepOutcome → Array ArenaView
  | .next s => s.arenas
  | .returned _ a _ | .trapped _ a _ => a

def World.commit (w : World) (t : Nat) (out : StepOutcome) : World :=
  ⟨fun u => if u = t then some out else w.threads u,memory out⟩

def World.step (w : World) (m : SinterModule) (t : Nat) : Option World := do
  let some (.next s) := w.threads t | none
  return w.commit t (← stepState m {s with arenas := w.arenas})

/-- Byte projection on a non-aliasing view table. -/
def byte (a : Array ArenaView) (c : Cell) : UInt8 :=
  match a.find? (fun v => decide (v.basePtr.toNat ≤ c ∧ c < v.basePtr.toNat + v.bytes.size)) with
  | some v => v.bytes.get! (c - v.basePtr.toNat)
  | none => 0

def Mapped (a : Array ArenaView) : Prop :=
  ∀ v ∈ a, ∀ j, j < v.bytes.size → v.bytes.data[j]! = byte a (v.basePtr.toNat + j)

structure LayoutEq (a b : Array ArenaView) : Prop where
  size : a.size = b.size
  shape : ∀ (v w : ArenaView) (i : Nat), a[i]? = some v → b[i]? = some w →
    v.basePtr = w.basePtr ∧ v.maskPow2Minus1 = w.maskPow2Minus1 ∧
    v.byteLen = w.byteLen ∧ v.bytes.size = w.bytes.size
  left : Mapped a
  right : Mapped b

theorem LayoutEq.ext {a b : Array ArenaView} (h : LayoutEq a b)
    (eq : ∀ c, byte a c = byte b c) : a = b := by
  apply Array.ext h.size
  intro i ha hb
  have same (v w : ArenaView) (u : a[i]? = some v) (z : b[i]? = some w) : v = w := by
    obtain ⟨base,mask,len,sz⟩ := h.shape _ _ _ u z
    have bs : v.bytes = w.bytes := by
      apply ByteArray.ext
      apply Array.ext sz
      intro j hv hw
      have left := h.left v (Array.mem_of_getElem? u) j hv
      have right := h.right w (Array.mem_of_getElem? z) j hw
      rw [base,eq,← right,getElem!_pos v.bytes.data j hv,getElem!_pos w.bytes.data j hw] at left
      exact left
    cases v; cases w
    simp_all only
  exact same _ _ (Array.getElem?_eq_getElem ha) (Array.getElem?_eq_getElem hb)

structure Tick where
  tid : Nat
  state : ExecState
  seen : Array ArenaView
  fn : SinterFunc
  slot : SinterSlot
  out : StepOutcome

def Tick.input (x : Tick) := {x.state with arenas := x.seen}
def Tick.labels (x : Tick) := events x.tid x.input x.slot

/-- Each real event is identified by a dynamic slot and a half within
that slot. sn remains the hardware issue stamp, independent of the cut. -/
structure Sites (g : ImmExec E) where
  atSlot : E → Nat
  half : E → Nat
  tick : Nat → Tick
  count : Nat
  bound : ∀ i, atSlot i ≤ count
  serial : ∀ ⦃i j⦄, g.same i j →
    (g.po i j ↔ atSlot i < atSlot j ∨ (atSlot i = atSlot j ∧ half i < half j))
  sorted : ∀ ⦃i j⦄, g.hb i j → atSlot i ≤ atSlot j
  exactLabel : ∀ i, 0 < atSlot i → (tick (atSlot i)).labels[half i]? = some (g.ev i)
  complete : ∀ k, 0 < k → k ≤ count → ∀ p e, (tick k).labels[p]? = some e →
    ∃ i, atSlot i = k ∧ half i = p ∧ g.ev i = e
  pair : ∀ i j, g.rmw i j ↔ 0 < atSlot i ∧ atSlot i = atSlot j ∧ half i = 0 ∧ half j = 1
  reader : ∀ i, g.R i → 0 < atSlot i ∧ half i = 0
  issuer : ∀ i, 0 < atSlot i → (g.ev i).tid = (tick (atSlot i)).tid

namespace Sites
variable {g : ImmExec E} (p : Sites g)
def readAt (k : Nat) : ESet E := fun i => p.atSlot i = k ∧ g.R i

def flow (m : SinterModule) : Nat → Nat → Flow E
  | 0, _ => {}
  | k+1, t =>
    let x := p.tick (k+1)
    let f := flow m k t
    if x.tid = t then f.update m x.fn x.input x.slot (p.readAt (k+1)) else f

def prior (m : SinterModule) (j : E) := p.flow m (p.atSlot j - 1) (g.ev j).tid
def operand (m : SinterModule) (pick : SinterSlot → List VReg) : Rel E :=
  fun i j => g.po i j ∧ Flow.uses (p.prior m j).bank (pick (p.tick (p.atSlot j)).slot) i

structure Dependencies (m : SinterModule) : Prop where
  addr : ∀ i j, g.addr i j ↔ p.operand m Flow.index i j
  data : ∀ i j, g.data i j ↔ g.W j ∧ (p.operand m Flow.value i j ∨
    (g.rmw i j ∧ match (p.tick (p.atSlot j)).slot with
      | .atomicRmw64 .xchg64 .. | .atomicCas64 .. => False | _ => True))
  cas : ∀ i j, g.casdep i j ↔ g.R j ∧ p.operand m Flow.expected i j
  ctrl : ∀ i j, g.ctrl i j ↔ g.po i j ∧ ((p.prior m j).branch i ∨
    (g.W j ∧ (g.Rex i ∨ (∃ r, g.casdep i r ∧ g.po r j) ∨
      (g.R i ∧ Flow.expected (p.tick (p.atSlot i)).slot ≠ []))))
  normal : ∀ i, ¬g.strong i

/-- A refresh can change only bytes of the actual read. The interpreter
sees those bytes privately. The shared arena receives only the writes,
so a stale load cannot roll back a store. These are local transfer rules
that do not refer to coherence or a sequential execution. -/
structure Retire (m : SinterModule) (k : Nat) (w w' : World) : Prop where
  running : w.threads (p.tick k).tid = some (.next (p.tick k).state)
  func : m.funcs[(p.tick k).state.funcId.toNat]? = some (p.tick k).fn
  fetch : (p.tick k).fn.getSlot? (p.tick k).state.pc.toNat = some (p.tick k).slot
  layout : LayoutEq w.arenas (p.tick k).seen
  refresh : ∀ c, byte w.arenas c ≠ byte (p.tick k).seen c →
    ∃ r, p.atSlot r = k ∧ g.Read c r
  reads : ∀ c r, p.atSlot r = k → g.Read c r → byte (p.tick k).seen c = (g.ev r).byte c
  execute : stepState m (p.tick k).input = some (p.tick k).out
  commit : w'.threads = (w.commit (p.tick k).tid (p.tick k).out).threads
  post : LayoutEq w'.arenas (memory (p.tick k).out)
  writes : ∀ c i, p.atSlot i = k → g.Write c i →
    byte w'.arenas c = (g.ev i).byte c ∧ byte (memory (p.tick k).out) c = (g.ev i).byte c
  frame : ∀ c, (∀ i, p.atSlot i = k → ¬g.Write c i) →
    byte w'.arenas c = byte w.arenas c ∧ byte (memory (p.tick k).out) c = byte (p.tick k).seen c

theorem Retire.clean {m : SinterModule} {k : Nat} {w w' : World}
    (h : p.Retire m k w w') (eq : w.arenas = (p.tick k).seen) :
    w' = w.commit (p.tick k).tid (p.tick k).out := by
  have a := h.commit
  have b : w'.arenas = memory (p.tick k).out := by
    apply h.post.ext
    intro c
    by_cases store : ∃ i, p.atSlot i = k ∧ g.Write c i
    · obtain ⟨i,s,t⟩ := store
      have pair := h.writes c i s t
      exact pair.1.trans pair.2.symm
    · have pair := h.frame c fun i s t => store ⟨i,s,t⟩
      rw [pair.1,pair.2,eq]
  exact congr (congrArg World.mk a) b

end Sites
end Ssa

open Ssa
variable {E : Type} {m : SinterModule}

/-- One module entry per worker. Invalid entries cannot retire a tick.
The finite schedule can also describe a prefix of a nonterminating run. -/
structure SsaConcurrentExec (m : SinterModule) (E : Type) where
  g : ImmExec E
  p : Sites g
  deps : p.Dependencies m
  args : Nat → Option (List UInt64)
  world : Nat → World
  start : ∀ t, (world 0).threads t =
    ((args t).bind fun xs => entry m xs (world 0).arenas).map StepOutcome.next
  init : ∀ i, p.atSlot i = 0 → g.W i ∧
    ∀ c, (g.ev i).covers c → byte (world 0).arenas c = (g.ev i).byte c
  minimal : ∀ c i j, p.atSlot i = 0 → g.Write c i → g.Write c j → i ≠ j → g.coAt c i j
  retire : ∀ k, k < p.count → p.Retire m (k+1) (world k) (world (k+1))

namespace SsaConcurrentExec
variable (x : SsaConcurrentExec m E)

/-- Plain-byte ownership leaves atomics unconstrained. For a reduction of
the entire module, conflicting accesses on the remaining bytes must also
be ordered, e.g. by the publication read observing its release. -/
def OrderedAt (c : Cell) : Prop := ∀ w i, x.g.Write c w → x.g.touch c i → w ≠ i →
  0 < x.p.atSlot w → 0 < x.p.atSlot i → x.g.hb w i ∨ x.g.hb i w

def OrderedConflicts : Prop := ∀ c, x.OrderedAt c

def Single : Prop := ∀ i j, 0 < x.p.atSlot i → 0 < x.p.atSlot j → x.g.same i j

def AtomicOrder : Prop := ∀ c w i, x.g.Write c w → x.g.touch c i → w ≠ i →
  0 < x.p.atSlot w → 0 < x.p.atSlot i → ¬Plain x.g w → ¬Plain x.g i → x.g.hb w i ∨ x.g.hb i w

/-- An atomic byte can be private or serve as a publication flag. In
the second case the producer may initialize the flag before its release.
Other workers have acquired that publication. Initial writes are separate. -/
def Handoffs : Prop := ∀ c, (∀ i j, x.g.touch c i → x.g.touch c j →
    0 < x.p.atSlot i → 0 < x.p.atSlot j → ¬Plain x.g i → ¬Plain x.g j → x.g.same i j) ∨
  ∃ p, x.g.Write c p ∧ x.g.L p ∧
    (∀ w, x.g.Write c w → 0 < x.p.atSlot w → ¬Plain x.g w → w = p ∨ x.g.po w p) ∧
    (∀ r, x.g.Read c r → 0 < x.p.atSlot r → ¬Plain x.g r →
      x.g.same r p ∨ (x.g.A r ∧ x.g.rfAt c p r))

theorem handoffs_order (wf : x.g.WF) (flags : x.Handoffs) : x.AtomicOrder := by
  intro c w i write touch ne pw pi aw ai
  rcases flags c with localOnly|⟨p,_,release,writes,reads⟩
  · exact Perceus.same_order wf (localOnly w i (.inr write) touch pw pi aw ai) ne
  have owner : ∀ v, x.g.Write c v → 0 < x.p.atSlot v → ¬Plain x.g v → x.g.same v p := by
    intro v a b d
    rcases writes v a b d with rfl|e
    · rfl
    · exact e.1
  have localPair (same : x.g.same i p) :=
    Perceus.same_order wf (Eq.trans (owner w write pw aw) (Eq.symm same)) ne
  rcases touch with read|store
  · rcases reads i read pi ai with same|⟨acq,rf⟩
    · exact localPair same
    have sw : x.g.hb p i := .single (.inr (direct_sw wf release acq rf))
    rcases writes w write pw aw with rfl|before
    · exact .inl sw
    · exact .inl (hb_trans (hb_po before) sw)
  · exact localPair (owner i store pi ai)

theorem conflicts (wf : x.g.WF)
    (d : x.Single ∨ (Perceus.Discipline x.g ∧ x.AtomicOrder)) :
    x.OrderedConflicts := by
  intro c w i a b ne aw ai
  rcases d with localOnly|⟨phase,atomic⟩
  · exact Perceus.same_order wf (localOnly w i aw ai) ne
  by_cases pw : Plain x.g w
  · exact (phase c w (.inr a) pw).order wf a b ne
  by_cases pi : Plain x.g i
  · exact (phase c i b pi).order wf a b ne
  exact atomic c w i a b ne aw ai pw pi

/-- Snapshot before tick k+1. Only the most recent write to a byte
constrains its content. No statement about future reads is built in. -/
def Frontier (c : Cell) (k : Nat) : Prop :=
  ∀ w, x.g.Write c w → x.p.atSlot w ≤ k →
    (∀ i, x.g.Write c i → x.p.atSlot i ≤ k → x.p.atSlot i ≤ x.p.atSlot w) →
    byte (x.world k).arenas c = (x.g.ev w).byte c

theorem initial (c : Cell) : x.Frontier c 0 :=
  fun w a b _ => (x.init w (Nat.eq_zero_of_le_zero b)).2 c a.2

theorem strictlyBefore {w r : E} (a : x.g.W w) (b : x.g.R r) (p : x.g.hb w r)
    (h : ImmCore x.g) : x.p.atSlot w < x.p.atSlot r := by
  have le := x.p.sorted p
  by_cases eq : x.p.atSlot w = x.p.atSlot r
  · obtain ⟨pos,z⟩ := x.p.reader r b
    have same : x.g.same w r := by
      unfold same
      rw [x.p.issuer w (eq.symm ▸ pos),x.p.issuer r pos,eq]
    have ne : w ≠ r := by
      intro e
      subst w
      exact Kind.noConfusion (Eq.trans (Eq.symm a) b)
    have q : x.g.po r w := (x.p.serial (Eq.symm same)).mpr (.inr ⟨eq.symm,by
      have diff : x.p.half w ≠ 0 := by
        intro e
        have no : ¬ x.g.po w r := by rw [x.p.serial same,eq,z,e]; simp
        have back : ¬ x.g.po r w := by rw [x.p.serial (Eq.symm same),eq,z,e]; simp
        exact ne (h.wf.serial same (Nat.le_antisymm
          (Nat.le_of_not_gt fun l => back ⟨Eq.symm same,l⟩) (Nat.le_of_not_gt fun l => no ⟨same,l⟩)))
      omega⟩)
    exact False.elim (h.coherent _ ⟨_,hb_trans p (hb_po q),.inl rfl⟩)
  exact Nat.lt_of_le_of_ne le eq

theorem nextRead (h : ImmCore x.g) {c : Cell} (ord : x.OrderedAt c) {k : Nat}
    (front : x.Frontier c k) {r : E} (atR : x.p.atSlot r = k+1)
    (read : x.g.Read c r) : byte (x.world k).arenas c = (x.g.ev r).byte c := by
  let w := x.g.src c r
  obtain ⟨wr,eq⟩ := h.wf.reads c r read
  have rf : x.g.rfAt c w r := ⟨read,rfl⟩
  have ne : w ≠ r := fun e => Kind.noConfusion (Eq.trans (Eq.symm wr.1) (e.symm ▸ read.1))
  have pos := (x.p.reader r read.1).1
  have lt : x.p.atSlot w < x.p.atSlot r := by
    by_cases z : x.p.atSlot w = 0
    · rw [z]; exact pos
    have prior := (ord w r wr (.inl read) ne (Nat.pos_of_ne_zero z) pos).resolve_right
      (fun q => h.coherent _ ⟨_,q,.inr ⟨c,.inl (.inr rf)⟩⟩)
    exact x.strictlyBefore wr.1 read.1 prior h
  rw [atR] at lt
  refine Eq.trans (front w wr (Nat.le_of_lt_succ lt) ?_) eq
  intro i b cut
  by_cases same : i = w
  · exact Nat.le_of_eq (congrArg x.p.atSlot same)
  by_cases init : x.p.atSlot i = 0
  · omega
  have ip := Nat.pos_of_ne_zero init
  have diff : i ≠ r := fun e => Kind.noConfusion (Eq.trans (Eq.symm b.1) (e.symm ▸ read.1))
  have ir := (ord i r b (.inl read) diff ip pos).resolve_right (fun q => by
    have u := x.p.sorted q
    omega)
  have bad (co : x.g.coAt c w i) : False :=
    h.coherent _ ⟨_,ir,.inr ⟨c,.inl (.inl (.inl ⟨w,rf,co⟩))⟩⟩
  by_cases z : x.p.atSlot w = 0
  · exact False.elim (bad (x.minimal c w i z wr b (Ne.symm same)))
  rcases ord i w b (.inr wr) same ip (Nat.pos_of_ne_zero z) with p|p
  · exact x.p.sorted p
  rcases h.wf.co_total b wr same with co|co
  · exact False.elim (h.coherent _ ⟨_,p,.inr ⟨c,.inl (.inl (.inr co))⟩⟩)
  · exact False.elim (bad co)

theorem cleanByte (h : ImmCore x.g) {c : Cell} (ord : x.OrderedAt c) {k : Nat}
    (hk : k < x.p.count) (front : x.Frontier c k) :
    byte (x.world k).arenas c = byte (x.p.tick (k+1)).seen c := by
  have u := x.retire k hk
  by_cases eq : byte (x.world k).arenas c = byte (x.p.tick (k+1)).seen c
  · exact eq
  obtain ⟨r,a,b⟩ := u.refresh c eq
  exact (x.nextRead h ord front a b).trans (u.reads c r a b).symm

theorem frontier (c : Cell) (k : Nat) (hk : k ≤ x.p.count) : x.Frontier c k := by
  induction k with
  | zero => exact x.initial c
  | succ k ih =>
    have a := ih (Nat.le_of_succ_le hk)
    have u := x.retire k hk
    intro w b cut last
    by_cases e : x.p.atSlot w = k+1
    · exact (u.writes c w e b).1
    have no : ∀ i, x.p.atSlot i = k+1 → ¬x.g.Write c i := by
      intro i t v
      have l := last i v (Nat.le_of_eq t)
      omega
    rw [(u.frame c no).1]
    exact a w b (by omega) (fun i hi p => last i hi (Nat.le.step p))

/-- No extra ordering of atomics is needed to replay plain payload
observations. Every byte agrees with the actual interpreter arena at
this cut, even if the same execution contains relaxed SB elsewhere. -/
theorem plain_read (h : ImmCore x.g) (d : Perceus.Discipline x.g) {c : Cell} {k : Nat}
    {r : E} (atR : x.p.atSlot r = k+1) (read : x.g.Read c r) (plain : Plain x.g r) :
    byte (x.world k).arenas c = (x.g.ev r).byte c := by
  have ord : x.OrderedAt c := fun _ _ w t ne _ _ =>
    (d c r (.inl read) plain).order h.wf w t ne
  have bound := x.p.bound r
  exact x.nextRead h ord (x.frontier c k (by omega)) atR read

def Sequential : Prop :=
  ∀ k, k < x.p.count → (x.world k).step m (x.p.tick (k+1)).tid = some (x.world (k+1))

theorem replay (h : ImmCore x.g) (ord : x.OrderedConflicts) : x.Sequential := by
  intro k hk
  have u := x.retire k hk
  have e := u.execute
  unfold Tick.input at e
  have clean := u.layout.ext fun c =>
    x.cleanByte h (ord c) hk (x.frontier c k (Nat.le_of_lt hk))
  simp only [World.step,u.running,clean,e,Sites.Retire.clean x.p u clean]
  rfl

def Terminal : StepOutcome → Prop
  | .next _ => False
  | _ => True

theorem run {t : Nat} (sc : x.Sequential)
    (solo : ∀ k, k < x.p.count → (x.p.tick (k+1)).tid = t)
    {out : StepOutcome} (done : (x.world x.p.count).threads t = some out)
    (term : Terminal out) (n k : Nat) (size : k+n = x.p.count) (s : ExecState)
    (pc : (x.world k).threads t = some (.next s)) (mem : s.arenas = (x.world k).arenas) :
    runSteps n m s = some out := by
  induction n generalizing k s with
  | zero =>
    have e : k = x.p.count := by omega
    rw [e,done] at pc
    cases pc
    contradiction
  | succ n ih =>
    have hk : k < x.p.count := by omega
    have next := sc k hk
    rw [solo k hk] at next
    simp only [World.step,pc,← mem] at next
    rw [runSteps]
    cases e : stepState m s with
    | none => simp [e] at next
    | some v =>
      have step : (x.world k).commit t v = x.world (k+1) := by simpa [e] using next
      have here : (x.world (k+1)).threads t = some v := by simp [← step,World.commit]
      have heaps : memory v = (x.world (k+1)).arenas := by rw [← step]; rfl
      have final (hv : Terminal v) : v = out := by
        by_cases last : k+1 = x.p.count
        · rw [last,done] at here
          exact (Option.some.inj here).symm
        have more : k+1 < x.p.count := by omega
        have start := (x.retire (k+1) more).running
        rw [solo _ more,here] at start
        cases start
        contradiction
      cases v with
      | next s' => exact ih (k+1) (by omega) s' here heaps
      | returned => exact congrArg some (final trivial)
      | trapped => exact congrArg some (final trivial)

theorem eval (sc : x.Sequential) {t : Nat} {xs : List UInt64}
    (args : x.args t = some xs)
    (solo : ∀ k, k < x.p.count → (x.p.tick (k+1)).tid = t)
    {out : StepOutcome} (done : (x.world x.p.count).threads t = some out) (term : Terminal out) :
    evalModule x.p.count m xs (x.world 0).arenas = some out := by
  have first := x.start t
  rw [args] at first
  have nonzero : 0 < x.p.count := by
    apply Classical.byContradiction
    intro no
    have h : x.p.count = 0 := by omega
    rw [h,first] at done
    simp only [Option.bind_some,Option.map_eq_some_iff] at done
    obtain ⟨_,_,rfl⟩ := done
    contradiction
  have u := (x.retire 0 nonzero).running
  rw [solo _ nonzero,first] at u
  simp only [Option.bind_some,Option.map_eq_some_iff] at u
  obtain ⟨s,init,eq⟩ := u
  rw [eval_entry,init]
  refine x.run sc solo done term x.p.count 0 (Nat.zero_add _) s ?_ ?_
  · simp [first,init]
  · unfold entry at init
    split at init <;> try contradiction
    try dsimp only at init
    split at init <;> try contradiction
    try dsimp only at init
    split at init <;> try contradiction
    split at init <;> try contradiction
    cases init
    rfl

/-- An initialization thread need not share the worker id. -/
theorem single_eval (h : ImmCore x.g) {t : Nat} {xs : List UInt64}
    (args : x.args t = some xs)
    (solo : ∀ k, k < x.p.count → (x.p.tick (k+1)).tid = t)
    {out : StepOutcome} (done : (x.world x.p.count).threads t = some out) (term : Terminal out) :
    evalModule x.p.count m xs (x.world 0).arenas = some out := by
  have worker (i : E) (pos : 0 < x.p.atSlot i) : (x.g.ev i).tid = t := by
    rw [x.p.issuer i pos]
    have limit := x.p.bound i
    have u := solo (x.p.atSlot i - 1) (by omega)
    rwa [Nat.sub_add_cancel pos] at u
  have single : x.Single := fun i j a b => (worker i a).trans (worker j b).symm
  exact x.eval (x.replay h (x.conflicts h.wf (.inl single))) args solo done term

end SsaConcurrentExec

/-- SC means the same scheduled Ir.stepState transitions for multiple
workers, and literally evalModule for a completed isolated invocation. -/
theorem ssa_drf_reduces_to_sc (x : SsaConcurrentExec m E) (h : ImmCore x.g)
    (d : x.Single ∨ (Perceus.Discipline x.g ∧ x.AtomicOrder)) :
    x.Sequential ∧ ∀ t xs out, x.args t = some xs →
      (∀ k, k < x.p.count → (x.p.tick (k+1)).tid = t) →
      (x.world x.p.count).threads t = some out → SsaConcurrentExec.Terminal out →
      evalModule x.p.count m xs (x.world 0).arenas = some out := by
  have sc := x.replay h (x.conflicts h.wf d)
  exact ⟨sc,fun _ _ _ args solo done term => x.eval sc args solo done term⟩

end Sinter.Memory
