/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CompositionalLink
import Sinter.Cert.HeapInjection
import Sinter.Cert.Satb

/-!
# A logical interface to the Sinter heap

The index is external to the resource world. This lets the same physical heap
be observed at different indices. The public order preserves descriptions,
including the addresses of shared cells. A call can additionally *consume*
private roots. Its order therefore preserves just the caller's reachable
subgraph, outstanding loans and the published shared graph.

Ahmed (ESOP 2006, Fig. 3) motivates quantification over **all** smaller
indices at arrows. We use the guarded unfolding of Dreyer, Ahmed and
Birkedal (LMCS 2011, §4.3) and take the double orthogonal at computations.
Observations here are fuel-sensitive, and include the final arena state.
-/

set_option autoImplicit false
namespace Sinter.Cert.LogicalRelation
open Sinter.Ir Sinter.Perceus Sinter.Cert.CompositionalLink Sinter.Ir.Slab
open Sinter.Runtime.IncineratorGc

/-! ## The resource algebra

One count per owned root. At depth d a loan is one dyadic part out of
2^d of a retained root. Splitting loans has no effect on the header.
The partial operation below is addition restricted to a fixed capacity.
-/

abbrev Shares := UInt64 → Nat

def plus (a b : Shares) : Shares := fun p => a p + b p
def empty : Shares := fun _ => 0
def token (p : UInt64) : Shares := fun q => if p = q then 1 else 0

def Fits (a cap : Shares) := ∀ p, a p ≤ cap p
def Join (cap a b c : Shares) := plus a b = c ∧ Fits c cap

theorem join_comm {a b c cap : Shares} (h : Join cap a b c) : Join cap b a c := by
  refine ⟨?_, h.2⟩
  rw [← h.1]
  exact funext fun _ => Nat.add_comm _ _

theorem join_assoc {a b c ab abc cap : Shares} (h : Join cap a b ab)
    (g : Join cap ab c abc) : ∃ bc, Join cap b c bc ∧ Join cap a bc abc := by
  refine ⟨plus b c, ⟨rfl, ?_⟩, ?_, g.2⟩
  · intro p
    have hp := g.2 p
    rw [← g.1, ← h.1] at hp
    unfold plus at *
    omega
  · rw [← g.1, ← h.1]
    exact funext fun _ => (Nat.add_assoc _ _ _).symm

theorem join_unit {a cap : Shares} (h : Fits a cap) : Join cap a empty a := ⟨rfl, h⟩

theorem split_loan (d n r : Nat) (h : n ≤ r * 2^d) :
    n + n ≤ r * 2^(d+1) := by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

/-- #tooth A single reference cannot pay for two owned parameters. -/
theorem tooth_linear (p : UInt64) : ¬ ∃ c, Join (token p) (token p) (token p) c := by
  rintro ⟨_, rfl, h⟩
  have := h p
  simp [plus, token] at this

/-- Both local and shared cells occupy arena zero. Arena one is the drop
worklist. Only the scanned prefix contributes edges. A shared slot names
the associated Incinerator bitmap entry. -/
structure Block where
  tag : UInt16
  scan : List UInt64
  raw : List UInt64
  slot : Option Nat := none
  rank : Nat := 0
  /-- Width in words of a row in a dynamic raw array. -/
  stride : UInt8 := 0

def Block.fields (b : Block) := b.scan ++ b.raw
def Block.bytes (b : Block) := 8 * (1 + b.fields.length)

structure World where
  cells : List (UInt64 × Block)
  owners : Shares
  gc : GC
  heap : ArenaView
  views : Array ArenaView

def World.At (W : World) (p : UInt64) (b : Block) := (p,b) ∈ W.cells
def World.Local (W : World) (p : UInt64) := ∃ b, W.At p b ∧ b.slot = none
def World.incoming (W : World) (p : UInt64) :=
  (W.cells.flatMap fun d => d.2.scan).count p

def World.rc (W : World) (p : UInt64) (b : Block) : Nat :=
  if b.slot.isSome then 0 else W.owners p + W.incoming p

/-- Only a raw array with no static fields uses its high count byte for a stride. -/
def Block.headerRaw (b : Block) :=
  if b.raw.isEmpty && b.scan.isEmpty then
    if b.stride == 0 then 0 else if b.tag == rawArrayObjTag then b.stride else 0
  else b.raw.length.toUInt8

def Block.words (b : Block) (rc : Nat) :=
  packSplitObjHdr rc.toUInt32 b.tag b.scan.length.toUInt8 b.headerRaw :: b.fields

/-- Byte and word views of the same little-endian record. The byte clause
also covers unaligned foreign reads and the header, including its count. -/
def Stored (v : ArenaView) (p : UInt64) (ws : List UInt64) :=
  ∀ i w, ws[i]? = some w →
    baReadU64LE v.bytes (p.toNat + 8*i) = w ∧
    ∀ j : Fin 8, v.bytes[p.toNat + 8*i + j.val]? =
      some ((w >>> (8*j.val).toUInt64).toUInt8)

def Isolated (vs : Array ArenaView) :=
  ∀ (i : Nat) (v : ArenaView), vs[i]? = some v → v.wf = true ∧ v.basePtr.toNat + v.bytes.size ≤ 2^64 ∧
    ∀ (j : Nat) (u : ArenaView), vs[j]? = some u → i ≠ j →
      v.basePtr.toNat + v.bytes.size ≤ u.basePtr.toNat ∨
      u.basePtr.toNat + u.bytes.size ≤ v.basePtr.toNat

structure HeapOK (W : World) : Prop where
  arena : W.views[0]? = some W.heap
  mask : ∃ n : Nat, W.heap.maskPow2Minus1.toNat = 2^n - 1
  spatial : Isolated W.views
  roots : ∀ p, 0 < W.owners p → W.Local p
  unique : ∀ p a b, W.At p a → W.At p b → a = b
  nodup : (W.cells.map Prod.fst).Nodup
  sep : ∀ p a q b, W.At p a → W.At q b → p ≠ q →
    p.toNat + a.bytes ≤ q.toNat ∨ q.toNat + b.bytes ≤ p.toNat
  bounds : ∀ p b, W.At p b → 128 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧
    p.toNat + b.bytes ≤ W.heap.byteLen.toNat ∧ b.scan.length < 256 ∧ b.raw.length < 256
  count : ∀ p b, W.At p b → b.slot = none → 0 < W.rc p b ∧ W.rc p b < 2^32
  image : ∀ p b, W.At p b → Stored W.heap p (b.words (W.rc p b))
  edges : ∀ p b q, W.At p b → q ∈ b.scan → isTaggedScalar q = false →
    ∃ c, W.At q c ∧ ∀ i, b.slot = some i →
      ∃ j, c.slot = some j ∧ j ∈ W.gc.heap.refs i
  shared : ∀ p b i, W.At p b → b.slot = some i →
    W.gc.heap.seg.isAllocated i = true ∧ W.gc.heap.seg.isOwned i = false ∧
    W.gc.heap.rc i = 0 ∧ W.gc.heap.tag i = b.tag
  slots : ∀ p b q c i, W.At p b → W.At q c → b.slot = some i → c.slot = some i → p = q

variable {W U V : World} {p q : UInt64} {b : Block}

/-- In particular a raw word equal to a pointer cannot inflate its count. -/
theorem exact_rc (h : HeapOK W) (atP : W.At p b) (loc : b.slot = none) :
    (unpackObjRc (baReadU64LE W.heap.bytes p.toNat)).toNat =
      W.owners p + W.incoming p ∧ 0 < W.owners p + W.incoming p := by
  have hc := h.count p b atP loc
  have hdr := (h.image p b atP 0 _ rfl).1
  simp only [Nat.mul_zero, Nat.add_zero] at hdr
  rw [hdr, (unpack_packSplitObjHdr ..).1]
  have he : W.rc p b = W.owners p + W.incoming p := by simp [World.rc, loc]
  exact ⟨(Nat.mod_eq_of_lt hc.2).trans he, he ▸ hc.1⟩

/-! ## Future worlds, frames, and handshake cuts -/

/-- A checked epoch beginning at the Sync2 snapshot. The external roots
must already be covered by the mutator graph. An unrooted C pointer on its
own provides no such guarantee. -/
structure Epoch (W U : World) : Prop where
  schedule : ∃ before snap roots events last,
    enterSync2 before roots = some snap ∧
    snap.heap.seg.allocWords = W.gc.heap.seg.allocWords ∧
    snap.heap.seg.perceusOwnedWords = W.gc.heap.seg.perceusOwnedWords ∧
    snap.heap.refs = W.gc.heap.refs ∧
    (∀ x, Reachable snap.heap roots x → snap.heap.seg.isAllocated x = true) ∧
    run snap events = some last ∧ enterSweep last = some U.gc ∧
    ∀ p b i, W.At p b → b.slot = some i → Reachable snap.heap roots i

/-- This part of the postcondition follows from the collector transition
alone, without assuming a valid output world. -/
theorem satb_live {i : Nat} (ok : HeapOK W) (a : W.At p b) (s : b.slot = some i)
    (h : Epoch W U) : U.gc.heap.seg.isAllocated i = true := by
  obtain ⟨_, snap, _, _, _, start, _, owned, _, valid, trace, cut, path⟩ := h.schedule
  have hown : snap.heap.seg.isOwned i = false := by
    unfold Segment.isOwned
    rw [owned]
    exact (ok.shared p b i a s).2.1
  exact incinerator_satb_never_reclaims_live start valid trace cut
    (.inl ⟨path p b i a s, .inl hown⟩)

/-- A public extension may cross any finite number of SATB cuts.
Every cut must describe the *same* snapshot graph as its input world. -/
inductive History : World → World → Prop where
  | quiet {W U : World} : W.gc = U.gc → History W U
  | collect {W U : World} : HeapOK W → Epoch W U → History W U
  | seq {W U V : World} : (∀ p b, W.At p b → U.At p b) →
      History W U → History U V → History W V

structure Future (W U : World) : Prop where
  stable : W.heap.basePtr = U.heap.basePtr
  grows : ∀ p b, W.At p b → U.At p b
  epochs : History W U

instance : LE World := ⟨Future⟩

theorem future_refl (W : World) : W ≤ W := ⟨rfl, fun _ _ h => h, .quiet rfl⟩
theorem future_trans (a : W ≤ U) (b : U ≤ V) : W ≤ V :=
  ⟨a.stable.trans b.stable, fun p c h => b.grows p c (a.grows p c h), .seq a.grows a.epochs b.epochs⟩

/-- Every published slot remains allocated at every reachable cut,
including the last one, without relying on an output heap assumption. -/
theorem history_live {i : Nat} (h : History W U) (atP : W.At p b)
    (sl : b.slot = some i) (live : W.gc.heap.seg.isAllocated i = true)
    : U.gc.heap.seg.isAllocated i = true := by
  induction h with
  | quiet eq => rw [←eq]; exact live
  | collect ok epoch => exact satb_live ok atP sl epoch
  | seq grow _ _ ih jh => exact jh (grow _ _ atP) (ih atP live)

structure Frame where
  kept : Shares
  loans : Shares
  depth : Nat

def Frame.Valid (F : Frame) (W : World) :=
  Fits F.kept W.owners ∧ ∀ p, F.loans p ≤ F.kept p * 2^F.depth

/-- Include children of the frame even when the only direct root is a
parent. Shared objects are published for the duration of this interface. -/
inductive Protected (F : Frame) (W : World) : UInt64 → Prop where
  | root {p : UInt64} : 0 < F.kept p → Protected F W p
  | shared {p : UInt64} {b : Block} {i : Nat} : W.At p b → b.slot = some i → Protected F W p
  | edge {p : UInt64} {b : Block} {q : UInt64} : Protected F W p → W.At p b → q ∈ b.scan → Protected F W q

def Pinned (F : Frame) (p : UInt64) (b : Block) :=
  b.slot.isSome = true ∨ 0 < F.loans p

structure Preserves (F : Frame) (W U : World) : Prop where
  base : W.heap.basePtr = U.heap.basePtr
  frame : ∀ p b, W.At p b → Protected F W p → U.At p b
  freeze : ∀ p b, W.At p b → Pinned F p b → W.rc p b = U.rc p b

variable {F : Frame}

theorem Preserves.refl (F : Frame) (W : World) : Preserves F W W :=
  ⟨rfl, fun _ _ h _ => h, fun _ _ _ _ => rfl⟩

theorem Preserves.protectedAt (h : Preserves F W U) (hp : Protected F W p) :
    Protected F U p := by
  induction hp with
  | root pos => exact .root pos
  | shared atP sl => exact .shared (h.frame _ _ atP (.shared atP sl)) sl
  | edge prev atP next ih => exact .edge ih (h.frame _ _ atP prev) next

theorem pinned_protected (ok : F.Valid W) (atP : W.At p b) (pin : Pinned F p b) :
    Protected F W p := by
  rcases pin with sl | loan
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp sl
    exact .shared atP hi
  · apply Protected.root
    have := ok.2 p
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at this
    omega

theorem Preserves.trans (h : Preserves F W U) (g : Preserves F U V) (ok : F.Valid W) :
    Preserves F W V :=
  ⟨h.base.trans g.base, fun p b a t => g.frame p b (h.frame p b a t) (h.protectedAt t),
   fun p b a t => (h.freeze p b a t).trans
     (g.freeze p b (h.frame p b a (pinned_protected ok a t)) t)⟩

structure Transition (F : Frame) (W U : World) : Prop where
  old : HeapOK W
  new : HeapOK U
  valid : F.Valid W
  returned : F.Valid U
  keep : Preserves F W U
  handshake : W.gc = U.gc ∨ Epoch W U
  /-- No change of a local ownership ledger on a silent machine step. -/
  silent : W.heap.bytes = U.heap.bytes → W.cells = U.cells ∧ W.owners = U.owners
  /-- The last local release clears the physical count. -/
  clear : ∀ p, W.Local p → ¬ U.Local p → unpackObjRc (baReadU64LE U.heap.bytes p.toNat) = 0

inductive Path (F : Frame) : World → World → Prop where
  | stop (W : World) : HeapOK W → F.Valid W → Path F W W
  | more {W U V : World} : Transition F W U → Path F U V → Path F W V

theorem Path.summary (h : Path F W U) :
    HeapOK W ∧ F.Valid W ∧ HeapOK U ∧ F.Valid U ∧ Preserves F W U := by
  induction h with
  | stop _ ok hv => exact ⟨ok, hv, ok, hv, .refl ..⟩
  | more step _ ih =>
    exact ⟨step.old, step.valid, ih.2.2.1, ih.2.2.2.1, step.keep.trans ih.2.2.2.2 step.valid⟩

theorem Path.survives {i : Nat} (h : Path F W U) (a : W.At p b) (s : b.slot = some i) :
    U.gc.heap.seg.isAllocated i = true := by
  have carry : W.gc.heap.seg.isAllocated i = true → U.gc.heap.seg.isAllocated i = true := by
    induction h with
    | stop => exact id
    | more step _ ih =>
      intro live
      apply ih (step.keep.frame p b a (.shared a s))
      rcases step.handshake with eq | epoch
      · rw [← eq]; exact live
      · exact satb_live step.old a s epoch
  exact carry (h.summary.1.shared p b i a s).1

/-- Physical byte address in the ArenaView model, with no handle lookup. -/
def address (W : World) (p : UInt64) (off : Nat) := W.heap.basePtr.toNat + p.toNat + off

theorem nonmoving_ffi_borrow_sound (path : Path F W U) (a : W.At p b) (pin : Pinned F p b) :
    U.At p b ∧ U.rc p b = W.rc p b ∧
    (∀ i, b.slot = some i → U.gc.heap.seg.isAllocated i = true) ∧
    ∀ off, off < b.bytes →
      address W p off = address U p off ∧ address U p off < 2^64 ∧
      ∃ byte, W.heap.bytes[p.toNat + off]? = some byte ∧
        U.heap.bytes[p.toNat + off]? = some byte := by
  obtain ⟨old, hv, new, _, same⟩ := path.summary
  have a' := same.frame p b a (pinned_protected hv a pin)
  have eq := same.freeze p b a pin
  refine ⟨a', eq.symm, fun _ s => path.survives a s, ?_⟩
  intro off ho
  have cap := (new.spatial 0 U.heap new.arena).2.1
  have bound := (new.bounds p b a').2.2.1
  have wf := (new.spatial 0 U.heap new.arena).1
  simp only [ArenaView.wf, Bool.and_eq_true, decide_eq_true_eq] at wf
  refine ⟨by rw [address, address, same.base], by unfold address; omega, ?_⟩
  have len : off / 8 < (b.words (W.rc p b)).length := by
    simp only [Block.words, List.length_cons]
    unfold Block.bytes at ho
    omega
  have hw := getElem?_pos (b.words (W.rc p b)) (off / 8) len
  have bytes := new.image _ _ a'
  rw [← eq] at bytes
  let j : Fin 8 := ⟨off % 8, by omega⟩
  have first := (old.image _ _ a _ _ hw).2 j
  have second := (bytes _ _ hw).2 j
  have add : p.toNat + 8*(off/8) + j.val = p.toNat + off := by dsimp [j]; omega
  rw [add] at first second
  exact ⟨_, first, second⟩

/-! ## Foreign arena authority

A guessed number can equal any word. Authority comes from the immediate
view id and the checked, non-overlapping placement, never from the word.
The guard tail is part of the protected extent on both sides. -/

theorem guest_address {vid : Nat} {v : ArenaView} (ok : HeapOK W) (foreign : 2 ≤ vid)
    (view : W.views[vid]? = some v) (idx : UInt64) (disp : UInt32) (width : MemWidth) :
    let a := v.basePtr.toNat + v.maskedOff idx disp
    a + width.bytes ≤ 2^64 ∧
    (a + width.bytes ≤ W.heap.basePtr.toNat ∨
      W.heap.basePtr.toNat + W.heap.bytes.size ≤ a) := by
  obtain ⟨wf, limit, sep⟩ := ok.spatial _ _ view
  have h := v.maskedOff_in_bounds wf idx disp width
  have := sep 0 W.heap ok.arena (by omega)
  dsimp only
  omega

/-- Even a forged index equal to the host address cannot designate a
single byte of a published or private cell through a guest slice. -/
theorem guest_cannot_address {vid : Nat} {v : ArenaView} (ok : HeapOK W) (guest : 2 ≤ vid)
    (view : W.views[vid]? = some v) (idx : UInt64) (disp : UInt32) (width : MemWidth)
    {off lane : Nat} (a : W.At p b) (inside : off < b.bytes) (byte : lane < width.bytes) :
    v.basePtr.toNat + v.maskedOff idx disp + lane ≠ address W p off := by
  have sep := (guest_address ok guest view idx disp width).2
  have bound := (ok.bounds p b a).2.2.1
  have wf := (ok.spatial _ _ ok.arena).1
  simp only [ArenaView.wf,Bool.and_eq_true,decide_eq_true_eq] at wf
  unfold address
  omega

theorem guest_store_frame {vs : Array ArenaView} {i j : Nat} (guest : 2 ≤ i)
    (host : j < 2) (v : ArenaView) :
    (vs.set! i v)[j]? = vs[j]? := by
  change (vs.setIfInBounds i v)[j]? = _
  by_cases hj : j < vs.size
  · rw [getElem?_pos (vs.setIfInBounds i v) j (by simpa using hj), getElem?_pos vs j hj,
      Array.getElem_setIfInBounds_ne hj (by omega)]
  · rw [getElem?_neg (vs.setIfInBounds i v) j (by simpa using hj), getElem?_neg vs j hj]

theorem sliceStore_isolated {m : SinterModule} {s t : ExecState}
    {w : MemWidth} {dst vid idx val tok : UInt16} {disp : UInt32}
    (hf : s.funcId.toNat < m.funcs.size)
    (hb : s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size)
    (slot : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat =
      some (.sliceStore w dst vid idx val tok disp))
    (guest : 2 ≤ vid.toNat) (step : stepState m s = some (.next t)) :
    ∀ j, j < 2 → t.arenas[j]? = s.arenas[j]? := by
  unfold stepState stepWith at step
  simp only [hf, hb, ↓reduceDIte, slot] at step
  split at step
  · injection step with eq
    injection eq with eq'
    subst t
    exact fun _ h => guest_store_frame guest h _
  · nomatch step

theorem sliceLoad_isolated {m : SinterModule} {s t : ExecState}
    {w : MemWidth} {z : Bool} {dst vid idx tok : UInt16} {disp : UInt32}
    (hf : s.funcId.toNat < m.funcs.size)
    (hb : s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size)
    (slot : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat =
      some (.sliceLoad w z dst vid idx tok disp))
    (step : stepState m s = some (.next t)) : t.arenas = s.arenas := by
  unfold stepState stepWith at step
  simp only [hf, hb, ↓reduceDIte, slot] at step
  split at step
  · split at step <;> (injection step with eq; injection eq with eq'; subst t; rfl)
  · nomatch step

/-! ## Safe prefixes of real executions

Timeout has a derivation only at zero remaining fuel. A missing instruction,
a failed dispatch, or a trap cannot be proved safe by returning `none`.
A dereference into the object area must land entirely in a live extent.
An allocating store may initialize a fresh extent. Releases are removals
from the live domain. They require an existing, unframed local cell.
-/

def current (e : Environment) (s : ExecState) : Option SinterSlot :=
  e.code.funcs[s.funcId.toNat]?.bind fun f => f.getSlot? s.pc.toNat

def Covers (W : World) (off bytes : Nat) :=
  off + bytes ≤ 128 ∨
    ∃ p b, W.At p b ∧ p.toNat ≤ off ∧ off + bytes ≤ p.toNat + b.bytes

def Access (W U : World) (s : ExecState) (w : MemWidth) (vid idx : UInt16)
    (disp : UInt32) (write : Bool) :=
  ∃ v, W.views[vid.toNat]? = some v ∧
    let off := v.maskedOff (rdReg s.regs idx) disp
    if vid = 0 then Covers W off w.bytes ∨ (write = true ∧ Covers U off w.bytes)
    else if vid = 1 then True
    else ∀ j, j < 2 → U.views[j]? = W.views[j]?

def AtomicAccess (W U : World) (s : ExecState) (vid idx : UInt16)
    (disp : UInt32) (write : Bool) :=
  ∃ v, W.views[vid.toNat]? = some v ∧
    let off := v.maskedOff (ArenaView.atomicIndex (rdReg s.regs idx) disp) 0
    if vid = 0 then Covers W off 8 ∨ (write = true ∧ Covers U off 8)
    else if vid = 1 then True
    else ∀ j, j < 2 → U.views[j]? = W.views[j]?

def Allowed (W U : World) (e : Environment) (s : ExecState) : Prop :=
  match current e s with
  | some (.sliceLoad w _ _ vid idx _ d) => Access W U s w vid idx d false
  | some (.sliceStore w _ vid idx _ _ d) => Access W U s w vid idx d true
  | some (.atomicLoad64 _ _ _ vid idx _ d) => AtomicAccess W U s vid idx d false
  | some (.atomicStore64 _ _ vid idx _ _ d) => AtomicAccess W U s vid idx d true
  | some (.atomicCas64 _ _ _ vid idx _ _ _ d) => AtomicAccess W U s vid idx d true
  | some (.atomicRmw64 _ _ _ _ vid idx _ _ d) => AtomicAccess W U s vid idx d true
  | some (.atomicOr64 _ vid ..) =>
    (vid = 0 → Covers W 0 8) ∧ (2 ≤ vid.toNat → ∀ j, j < 2 → U.views[j]? = W.views[j]?)
  | _ => True

/-- ObservePt is the only place the GC may change underneath an SSA step. -/
def Handshake (W U : World) (e : Environment) (s : ExecState) :=
  W.gc = U.gc ∨ ∃ id tok, current e s = some (.observePt id tok)

inductive Trace (e : Environment) (F : Frame) :
    Nat → ExecState → World → World → Option StepOutcome → Prop where
  | timeout {s : ExecState} {W : World} : s.arenas = W.views → HeapOK W → F.Valid W → Trace e F 0 s W W none
  | ret {s : ExecState} {W : World} {k : Nat} {w : UInt64} : s.arenas = W.views → HeapOK W → F.Valid W →
      e.tick s = some (.returned w W.views s.snaps) →
      Trace e F (k+1) s W W (some (.returned w W.views s.snaps))
  | next {k : Nat} {s t : ExecState} {W U V : World} {out : Option StepOutcome} : s.arenas = W.views → e.tick s = some (.next t) →
      Allowed W U e s → Handshake W U e s → Transition F W U →
      Trace e F k t U V out → Trace e F (k+1) s W V out

variable {e : Environment} {k : Nat} {s : ExecState} {out : Option StepOutcome}

theorem Trace.run (h : Trace e F k s W U out) : e.run k s = out := by
  induction h with
  | timeout => rfl
  | ret _ _ _ tick => rw [Environment.run, tick]
  | next _ tick _ _ _ _ ih => rw [Environment.run, tick]; exact ih

theorem Trace.path (h : Trace e F k s W U out) : Path F W U := by
  induction h with
  | timeout _ ok hv | ret _ ok hv _ => exact .stop _ ok hv
  | next _ _ _ _ step _ ih => exact .more step ih

def Released (W U : World) (p : UInt64) := W.Local p ∧ ¬ U.Local p

theorem release_exclusive (step : Transition F W U) (drop : Released W U p) :
    0 < W.owners p + W.incoming p ∧ F.kept p = 0 ∧
    unpackObjRc (baReadU64LE U.heap.bytes p.toNat) = 0 ∧
    ∀ V, ¬ Released U V p := by
  obtain ⟨⟨b, a, sl⟩, gone⟩ := drop
  refine ⟨(exact_rc step.old a sl).2, ?_, step.clear p ⟨_,a,sl⟩ gone,
    fun _ next => gone next.1⟩
  apply Nat.eq_zero_of_not_pos
  exact fun h => gone ⟨b, step.keep.frame p b a (.root h), sl⟩

/-- A byte in the object area for which there is no live extent.
An address may be reused after allocation. This predicate isolates the
interval between a release and any reuse. -/
def Vacant (W : World) (off : Nat) :=
  128 ≤ off ∧ ∀ p b, W.At p b → off < p.toNat ∨ p.toNat + b.bytes ≤ off

theorem no_dangling_load {t : ExecState} {n : Nat} {w : MemWidth} {z : Bool}
    {dst idx tok : UInt16} {d : UInt32}
    (safe : Trace e F (n+1) s W U out) (next : e.tick s = some (.next t))
    (load : current e s = some (.sliceLoad w z dst 0 idx tok d)) :
    ¬ Vacant W (W.heap.maskedOff (rdReg s.regs idx) d) := by
  intro free
  cases safe with
  | ret _ _ _ tick => rw [next] at tick; nomatch tick
  | next _ tick allow _ step _ =>
    rw [Allowed, load] at allow
    obtain ⟨v, view, access⟩ := allow
    have eq : v = W.heap := Option.some.inj (view.symm.trans step.old.arena)
    subst v
    have pos : 0 < w.bytes := by cases w <;> decide
    have lo := free.1
    change Covers W (W.heap.maskedOff (rdReg s.regs idx) d) w.bytes ∨ _ at access
    rcases access with (control | ⟨p,b,a,left,right⟩) | ⟨bad,_⟩
    · omega
    · have := free.2 p b a
      omega
    · contradiction

/-- No further release can occur without a fresh allocation. -/
inductive NoAlloc (F : Frame) (p : UInt64) : World → World → Prop where
  | nil (W : World) : NoAlloc F p W W
  | step {W U V : World} : Transition F W U →
      unpackObjRc (baReadU64LE W.heap.bytes p.toNat) =
        unpackObjRc (baReadU64LE U.heap.bytes p.toNat) →
      NoAlloc F p U V → NoAlloc F p W V

theorem no_double_free {Z : World} (first : Transition F W U) (dropped : Released W U p)
    (interval : NoAlloc F p U V) (last : Transition F V Z) : ¬ Released V Z p := by
  have cleared := first.clear p dropped.1 dropped.2
  have still : unpackObjRc (baReadU64LE V.heap.bytes p.toNat) = 0 := by
    clear first dropped last
    induction interval with
    | nil => exact cleared
    | step _ same _ ih => exact ih (same.symm.trans cleared)
  rintro ⟨⟨b,a,localSlot⟩,_⟩
  obtain ⟨eq,pos⟩ := exact_rc last.old a localSlot
  rw [still] at eq
  change 0 = _ at eq
  omega

/-- Entry convention of Environment.eval, allowing a tail caller's high
register bank. A fresh external call has the empty bank. -/
def start (e : Environment) (id : UInt16) (xs : List UInt64) (hi : Array UInt64)
    (vs : Array ArenaView) : Option ExecState := do
  let f ← e.code.funcs[id.toNat]?
  if hb : 0 < f.blocks.size then
    let b := f.blocks[0]
    let rs ← f.getArgs b.paramsOff b.paramsCnt
    if rs.length == xs.length then
      return ⟨id, 0, b.startOp, bindParams (Array.replicate f.numRegs.toNat 0) rs xs,
        hi, [], vs, []⟩
    else none
  else none

theorem eval_start (e : Environment) (id : UInt16) (k : Nat) (xs : List UInt64)
    (vs : Array ArenaView) :
    e.eval id k xs vs = (start e id xs #[] vs).bind (e.run k) := by
  unfold Environment.eval start
  cases e.code.funcs[id.toNat]? with
  | none => rfl
  | some f =>
    simp only [Option.bind_some, Option.bind_eq_bind]
    split
    next hb =>
      cases f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt with
      | none => rfl
      | some rs =>
        simp only [Option.bind_some]
        split <;> rfl
    · rfl

/-! ## Types and the double orthogonal -/

inductive Wide where
  | word64 | f64
  deriving DecidableEq

inductive Ty where
  | tagged63 | word64 | f64
  | box (kind : Wide)
  | mu (family : Nat)
  | arrow (arg result : Ty)
  deriving DecidableEq

def Ty.raw : Ty → Bool
  | .word64 | .f64 => true
  | _ => false

structure Language where
  ctors : Nat → UInt16 → Option (List Ty)
  captures : Nat → List Ty
  pureCode : List AnfFunDecl
  machine : Environment
  applySlot : UInt16

abbrev Rel := Ty → PureVal → UInt64 → World → Prop
abbrev Param := Ty × BorrowMode

inductive VectorRel (R : Rel) (W : World) : List Ty → List PureVal → List UInt64 → Prop
  | nil : VectorRel R W [] [] []
  | cons {t x r ts xs rs} : R t x r W → VectorRel R W ts xs rs →
      VectorRel R W (t::ts) (x::xs) (r::rs)

/-- One token is transferred only for an actual local pointer. Wide raw
words may equal an object address. They carry no authority. -/
noncomputable def ticket (t : Ty) (x : UInt64) (W : World) : Shares := by
  classical
  exact if t.raw = false ∧ W.Local x then token x else empty

noncomputable def charge (mode : BorrowMode) (args : List Param)
    (xs : List UInt64) (W : World) : Shares :=
  (args.zip xs).foldr (fun ((t,m),x) n =>
    if m = mode then plus (ticket t x W) n else n) empty

structure Enter (R : Rel) (args : List Param) (vs : List PureVal) (xs : List UInt64)
    (F : Frame) (W : World) : Prop where
  heap : HeapOK W
  frame : F.Valid W
  argsRel : VectorRel R W (args.map Prod.fst) vs xs
  transfer : plus F.kept (charge .owned args xs W) = W.owners
  lend : Fits (charge .borrowed args xs W) F.loans

/-- An orthogonal test is a pair of source and machine observations. The
machine continuation may inspect both the returned word and the heap. -/
def Orthogonal (R : Rel) (t : Ty) (F : Frame) (W : World)
    (K : PureVal → Prop) (L : World → UInt64 → Prop) :=
  ∀ U, Path F W U → ∀ x w, R t x w U → (K x ↔ L U w)

def TT (R : Rel) (t : Ty) (F : Frame) (W U : World) (x : PureVal) (w : UInt64) :=
  ∀ K L, Orthogonal R t F W K L → (K x ↔ L U w)

/-- The answer is the second orthogonal, together with exact settlement
of the caller's retained roots and one owned result. -/
def Answer (R : Rel) (t : Ty) (F : Frame) (W U : World) :
    Option PureVal → Option StepOutcome → Prop
  | none, none => True
  | some x, some (.returned w vs _) =>
    vs = U.views ∧ plus F.kept (ticket t w U) = U.owners ∧ TT R t F W U x w
  | _, _ => False

def Lift (R : Rel) (e : Environment) (t : Ty) (F : Frame) (W : World)
    (fuel : Nat) (src : Option PureVal) (entry : Option ExecState) :=
  ∃ s U out, entry = some s ∧ Trace e F fuel s W U out ∧ Answer R t F W U src out

/-- Recursive families are tables of constructor telescopes. A telescope
may refer to its own family, other families, or functions. Raw fields
must form a suffix. The nullary convention is an immediate constructor. -/
def Data (C : Language) (R : Rel) (family : Nat) (v : PureVal) (w : UInt64) (W : World) :=
  match v with
  | .scalar n => n.toNat < 65536 ∧ C.ctors family n.toUInt16 = some [] ∧ w = tagScalar n
  | .ctor tag vs =>
    ∃ b ts, W.At w b ∧ b.tag = tag ∧ C.ctors family tag = some ts ∧
      ts.map Ty.raw = List.replicate b.scan.length false ++ List.replicate b.raw.length true ∧
      VectorRel R W ts vs b.fields
  | _ => False

def Closure (C : Language) (R : Rel) (v : PureVal) (w : UInt64) (W : World) :=
  ∃ f arity vs b captures entry target,
    v = PureVal.pap f arity vs ∧ vs.length < arity ∧ arity < 65536 ∧ f < 65536 ∧
    W.At w b ∧ b.tag = closureObjTag ∧ b.raw = [] ∧
    b.scan = packPapMeta f.toUInt64 arity.toUInt64 vs.length.toUInt64 :: captures ∧
    VectorRel R W (C.captures f) vs captures ∧
    (C.captures f).all (fun t => !t.raw) = true ∧
    C.machine.code.funcs[C.applySlot.toNat]? = some entry ∧ entry.name = "__sinter_apply_1" ∧
    C.pureCode[f]? = some target ∧ target.params.length = arity

def Layer (C : Language) (R : Rel) (t : Ty) (v : PureVal) (w : UInt64) (W : World) : Prop :=
  match t with
  | .tagged63 => ∃ n, v = .scalar n ∧ n.toNat < 2^63 ∧ w = tagScalar n
  | .word64 | .f64 => v = .scalar w
  | .box _ => ∃ x b, v = .scalar x ∧ W.At w b ∧ b.tag = 0 ∧ b.scan = [] ∧ b.raw = [x]
  | .mu f => Data C R f v w W
  | .arrow .. => Closure C R v w W

/-- The dispatcher is tested on the actual closure pointer and argument.
Both partial and saturating applications use evalPureApply. The result
type may itself be an arrow. The code address need not be known locally.
A dispatcher can take many instructions for one source reduction. Each
bounded execution must be matched in the other semantics, in both
directions, without requiring the two fuel costs to coincide. -/
def Apply (C : Language) (j : Nat) (R : Rel) (t : Ty) (v : PureVal) (w : UInt64) (W : World) :=
  match t with
  | .arrow a r =>
    ∀ arg x F, Enter R [(t,.owned),(a,.owned)] [v,arg] [w,x] F W →
      let runs := fun fuel n =>
        Lift R C.machine r F W fuel (evalPureApply n C.pureCode v [arg])
          (start C.machine C.applySlot [w,x] #[] W.views)
      (∀ fuel, fuel ≤ j → ∃ n, runs fuel n) ∧ (∀ n, n ≤ j → ∃ fuel, runs fuel n)
  | _ => True

/-- Even index zero checks the outer ABI. Only children's denotations and
calls are guarded. Universally quantifying over future heaps makes the
negative argument occurrence in Apply harmless. -/
def ValRel (C : Language) (k : Nat) (t : Ty) (v : PureVal) (w : UInt64) (W : World) : Prop :=
  ∀ U, W ≤ U →
    Layer C (fun _ _ _ _ => True) t v w U ∧
    ∀ j, j < k →
      Layer C (ValRel C j) t v w U ∧ Apply C j (ValRel C j) t v w U
termination_by k

variable {C : Language} {t : Ty} {x : PureVal} {w : UInt64} {j : Nat}

theorem val_mono (h : ValRel C k t x w W) (future : W ≤ U) (le : j ≤ k) :
    ValRel C j t x w U := by
  rw [ValRel] at h ⊢
  intro V hv
  obtain ⟨now, later⟩ := h V (future_trans future hv)
  exact ⟨now, fun i lt => later i (Nat.lt_of_lt_of_le lt le)⟩

theorem unfold_mu {tag : UInt16} {vs : List PureVal} {f : Nat}
    (h : ValRel C (k+1) (.mu f) (.ctor tag vs) w W) :
    ∃ b ts, W.At w b ∧ b.tag = tag ∧ C.ctors f tag = some ts ∧
      ts.map Ty.raw = List.replicate b.scan.length false ++ List.replicate b.raw.length true ∧
      VectorRel (ValRel C k) W ts vs b.fields := by
  rw [ValRel] at h
  exact ((h W (future_refl W)).2 k (Nat.lt_succ_self _)).1

theorem apply_later {a r : Ty} {arg : PureVal} {y : UInt64}
    (h : ValRel C (k+1) (.arrow a r) x w W) (future : W ≤ U)
    (args : Enter (ValRel C k) [(.arrow a r,.owned),(a,.owned)] [x,arg] [w,y] F U)
    (fuel : Nat) (le : fuel ≤ k) :
    ∃ n, Lift (ValRel C k) C.machine r F U fuel (evalPureApply n C.pureCode x [arg])
      (start C.machine C.applySlot [w,y] #[] U.views) := by
  rw [ValRel] at h
  have ha := ((h U future).2 k (Nat.lt_succ_self _)).2
  exact (ha arg y F args).1 fuel le

theorem apply_complete {a r : Ty} {arg : PureVal} {y : UInt64}
    (h : ValRel C (k+1) (.arrow a r) x w W) (future : W ≤ U)
    (args : Enter (ValRel C k) [(.arrow a r,.owned),(a,.owned)] [x,arg] [w,y] F U)
    (n : Nat) (le : n ≤ k) :
    ∃ fuel, Lift (ValRel C k) C.machine r F U fuel (evalPureApply n C.pureCode x [arg])
      (start C.machine C.applySlot [w,y] #[] U.views) := by
  rw [ValRel] at h
  exact (((h U future).2 k (Nat.lt_succ_self _)).2 arg y F args).2 n le

def HeapWorldRel (C : Language) (k : Nat) (W : World)
    (types : List Ty) (vs : List PureVal) (xs : List UInt64) :=
  HeapOK W ∧ VectorRel (ValRel C k) W types vs xs

theorem heap_mono {ts vs xs} (h : HeapWorldRel C k W ts vs xs) (future : W ≤ U)
    (ok : HeapOK U) (le : j ≤ k) : HeapWorldRel C j U ts vs xs := by
  refine ⟨ok, ?_⟩
  have hr := h.2
  clear h
  induction hr with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (val_mono hx future le) ih

abbrev ContRel (C : Language) (k : Nat) := Orthogonal (ValRel C k)
abbrev ExpRel (C : Language) (k : Nat) := Lift (ValRel C k) C.machine

theorem return_tt (h : ValRel C k t x w U) (path : Path F W U) :
    TT (ValRel C k) t F W U x w := fun _ _ pair => pair U path x w h

/-- A universal test that insists on the existence of a source witness.
Thus second orthogonality cannot admit an arbitrary machine pointer. -/
theorem result_typed (h : TT (ValRel C k) t F W U x w) :
    ∃ v, ValRel C k t v w U := by
  have test : ContRel C k t F W (fun _ => True) (fun V r => ∃ v, ValRel C k t v r V) :=
    fun _ _ v _ hv => ⟨fun _ => ⟨v,hv⟩,fun _ => trivial⟩
  exact (h _ _ test).mp trivial

theorem word_iff (C : Language) (k : Nat) (x : PureVal) (w : UInt64) (W : World) :
    ValRel C k .word64 x w W ↔ x = .scalar w := by
  rw [ValRel]
  exact ⟨fun h => (h W (future_refl W)).1, fun h _ _ => ⟨h, fun _ _ => ⟨h, trivial⟩⟩⟩

/-- A distinguishing continuation extracts ordinary word equality from
the universal quantifier over contexts. -/
theorem observe_word (h : TT (ValRel C k) .word64 F W U (.scalar p) w) : p = w := by
  have test : ContRel C k .word64 F W (fun v => v = .scalar p) (fun _ r => p = r) := by
    intro V _ v r hr
    rw [(word_iff ..).mp hr]
    simp [eq_comm]
  exact (h _ _ test).mp rfl

theorem unbox_bits {kind : Wide} (ok : HeapOK W)
    (h : ValRel C k (.box kind) (.scalar p) w W) :
    baReadU64LE W.heap.bytes (w.toNat + 8) = p ∧
    unpackObjNumScanFields (baReadU64LE W.heap.bytes w.toNat) = 0 ∧
    unpackObjNumRawWords (baReadU64LE W.heap.bytes w.toNat) = 1 := by
  rw [ValRel] at h
  obtain ⟨y, b, eq, atW, _, scan, raw⟩ := (h W (future_refl W)).1
  cases eq
  have img := ok.image w b atW
  simp only [Block.words, Block.fields, Block.headerRaw, scan, raw, List.nil_append] at img
  have hdr := (img 0 _ rfl).1
  simp only [Nat.mul_zero, Nat.add_zero] at hdr
  rw [hdr]
  exact ⟨(img 1 _ rfl).1, (unpack_packSplitObjHdr ..).2.2.1,
    (unpack_packSplitObjHdr ..).2.2.2.1⟩

/-! ## Cyclic `rc = 0` shared-graph witness (`HeapOK` inhabitation) -/

private def cycBlockA : Block := { tag := 7, scan := [144], raw := [], slot := some 0 }
private def cycBlockB : Block := { tag := 9, scan := [128], raw := [], slot := some 1 }

private def cycView : ArenaView :=
  ⟨0x100000, 255, 256, ByteArray.mk (Array.replicate 128 0 ++
    #[0,0,0,0,7,0,1,0, 144,0,0,0,0,0,0,0,
      0,0,0,0,9,0,1,0, 128,0,0,0,0,0,0,0] ++ Array.replicate 112 0)⟩

private def cycHeap : Heap :=
  { seg := Segment.ofWords (#[3,0,0,0,0,0,0,0] ++ Array.replicate 24 0)
      emptyWords emptyWords rfl rfl rfl 2
    rc := fun _ => 0
    refs := fun i => if i = 0 then [1] else if i = 1 then [0] else []
    tag := fun i => if i = 0 then 7 else 9 }

private def cycWorld : World :=
  ⟨[(128, cycBlockA), (144, cycBlockB)], empty,
    { heap := cycHeap, participants := 1 }, cycView, #[cycView]⟩

private theorem cycWorld_at {p : UInt64} {b : Block} :
    cycWorld.At p b ↔ (p = 128 ∧ b = cycBlockA) ∨ (p = 144 ∧ b = cycBlockB) := by
  simp [World.At, cycWorld]

/-- Inhabited witness showing `HeapOK` admits genuine cyclic `rc = 0` shared graphs
    (`128 ↔ 144`, slots `0 ↔ 1`) with no acyclic rank restriction. -/
theorem cyclic_shared_heap_ok :
    HeapOK cycWorld ∧
    cycWorld.At 128 cycBlockA ∧ cycWorld.At 144 cycBlockB ∧
    (144 : UInt64) ∈ cycBlockA.scan ∧ (128 : UInt64) ∈ cycBlockB.scan := by
  refine ⟨⟨rfl, ⟨8, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    cycWorld_at.mpr (.inl ⟨rfl, rfl⟩), cycWorld_at.mpr (.inr ⟨rfl, rfl⟩),
    by simp [cycBlockA], by simp [cycBlockB]⟩
  · intro i v h
    obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp h
    change i < 1 at lt
    obtain rfl : i = 0 := by omega
    subst v
    refine ⟨(by decide +kernel : cycWorld.heap.wf = true),
      (by decide +kernel : cycWorld.heap.basePtr.toNat + cycWorld.heap.bytes.size ≤ 2^64), ?_⟩
    intro j u hj ne
    have bound := (getElem?_eq_some_iff.mp hj).1
    change j < 1 at bound
    omega
  · intro p pos
    exact False.elim (Nat.lt_irrefl 0 pos)
  · intro p a b ha hb
    rcases cycWorld_at.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases cycWorld_at.mp hb with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first | rfl | contradiction
  · decide +kernel
  · intro p a q b ha hb ne
    rcases cycWorld_at.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases cycWorld_at.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ne rfl).elim
    · left; decide +kernel
    · right; decide +kernel
    · exact (ne rfl).elim
  · intro p b hb
    rcases cycWorld_at.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · intro p b hb sl
    rcases cycWorld_at.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction
  · intro p b hb i w hw
    rcases cycWorld_at.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · match i with
      | 0 => cases hw; decide +kernel
      | 1 => cases hw; decide +kernel
      | n+2 => simp [cycBlockA, Block.words, Block.fields] at hw
    · match i with
      | 0 => cases hw; decide +kernel
      | 1 => cases hw; decide +kernel
      | n+2 => simp [cycBlockB, Block.words, Block.fields] at hw
  · intro p b q hb mem _
    rcases cycWorld_at.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp mem
      refine ⟨cycBlockB, cycWorld_at.mpr (.inr ⟨rfl, rfl⟩), ?_⟩
      intro i hi; cases hi
      exact ⟨1, rfl, by decide +kernel⟩
    · obtain rfl := List.mem_singleton.mp mem
      refine ⟨cycBlockA, cycWorld_at.mpr (.inl ⟨rfl, rfl⟩), ?_⟩
      intro i hi; cases hi
      exact ⟨0, rfl, by decide +kernel⟩
  · intro p b i hb sl
    rcases cycWorld_at.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (cases sl; decide +kernel)
  · intro p b q c i hb hc sb sc
    rcases cycWorld_at.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases cycWorld_at.mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [cycBlockA, cycBlockB] at sb sc <;>
      first | rfl | omega

end Sinter.Cert.LogicalRelation
