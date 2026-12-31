/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalAlloc

/-! The allocator installs the header. The caller initializes the payload
before making the new pointer reachable. Both updates use the returned slab. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.HeapSim
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open HeapInjection (Injection storeWords)
open Allocator (wr rd segment lease headAddr domainRow installed invoke observe)
variable {h g : RcHeap} {ρ σ : Injection} {w : World} {v u : ArenaView}
  {p l : UInt64} {b : LogicalRelation.Block} {n : Nat} {pl : ObjPayload}

def writeWords (v : ArenaView) (off : Nat) (ws : AbiWords) :=
  {v with bytes := storeWords v.bytes off ws}

theorem words_away (x : ByteArray) (off i : Nat) (ws : AbiWords)
    (dis : i < off ∨ off + 8*ws.length ≤ i) :
    (storeWords x off ws).get! i = x.get! i := by
  induction ws generalizing x off with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons] at dis
    rw [storeWords,ih _ _ (by omega)]
    exact baWriteU64LE_get!_out _ _ _ _ (by omega)

theorem Slot.write (slot : Slot w p n) (f : Intact w v) (ws : AbiWords)
    (fits : 8*ws.length ≤ n) : Intact w (writeWords v p.toNat ws) := by
  refine ⟨f.1.trans ⟨rfl,rfl,rfl,HeapInjection.storeWords_size ..⟩,?_⟩
  intro q c atQ hi cov
  apply (f.2 _ _ atQ hi cov).trans
  intro i lo lt
  have := slot.apart _ _ atQ hi cov
  exact words_away _ _ _ _ (by omega)

theorem Slot.stored (slot : Slot w p n) (ok : HeapOK w) (sh : Shape w.heap v)
    (ws : AbiWords) (fits : 8*ws.length ≤ n) :
    Stored (writeWords v p.toNat ws) p ws := by
  have cap := capacity ok
  have fit := slot.fit
  have bound : p.toNat + 8*ws.length ≤ v.bytes.size := by rw [sh.size]; omega
  apply stored_of_reads
  · simp only [writeWords,HeapInjection.storeWords_size]; exact bound
  exact fun _ _ hx => HeapInjection.storeWords_read bound hx

def layout (b : LogicalRelation.Block) :=
  (packCounts b.scan.length.toUInt8 b.raw.length.toUInt8).toUInt64

theorem installed_eq (b : LogicalRelation.Block) :
    installed b.tag.toUInt64 (layout b) = hdr b 1 := by
  have mask : b.tag.toUInt64 &&& 65535 = b.tag.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and,show (65535 : UInt64).toNat = 2^16-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod,UInt16.toNat_toUInt64,Nat.mod_eq_of_lt b.tag.toNat_lt]
  rw [installed,mask]
  rfl

inductive Fixed (w : World) (σ : Injection) (b : LogicalRelation.Block) : ObjPayload → Prop where
  | ctor {tag fs} : b.tag = tag → tag ≠ bigNatObjTag → tag ≠ bigNegObjTag →
      EncodedList w σ fs b.fields → Fixed w σ b (.ctor tag fs)
  | pap {id arity fs ws} : b.tag = closureObjTag → id < 2^16 → arity < 2^16 →
      fs.length < 2^16 → b.fields = packPapMeta id.toUInt64 arity.toUInt64 fs.length.toUInt64 :: ws →
      EncodedList w σ fs ws → Fixed w σ b (.pap id arity fs)

theorem Fixed.payload (fixed : Fixed w σ b pl) :
    Payload (publish w v p b) p σ b pl := by
  have keep : Boxes w (publish w v p b) := fun _ _ hit _ _ _ => at_publish.mpr (.inr hit)
  cases fixed with
  | ctor tag nat neg enc =>
    refine ⟨tag,?_⟩
    rw [ite_eq_right (not_or_intro nat neg)]
    exact encoded_frame keep (fun _ _ => rfl) enc
  | pap tag id arity len fields enc =>
    exact ⟨tag,id,arity,len,_,fields,encoded_frame keep (fun _ _ => rfl) enc⟩

def finish (v : ArenaView) (p : UInt64) (b : LogicalRelation.Block) :=
  writeWords (wr v p (installed b.tag.toUInt64 (layout b))) (p.toNat+8) b.fields

theorem install_fixed {a : Nat} (im : Physical h ρ w) (slot : Slot w p b.bytes)
    (f : Intact w v) (edges : Edges w b) (ins : Insert h g ρ σ a p pl)
    (fixed : Fixed w σ b pl) :
    Physical g σ (publish w (finish v p b) p b) ∧
    Preserved w.views (publish w (finish v p b) p b).views := by
  have fit := slot.fit
  unfold Block.bytes at fit
  have off : v.maskedOff p 0 = p.toNat := by
    rw [ArenaView.maskedOff,f.1.mask]
    exact unmasked im.valid (by omega)
  have eq : finish v p b = writeWords v p.toNat (b.words 1) := by
    simp only [finish,wr,ArenaView.writeMasked,off,installed_eq,writeWords,Block.words,storeWords]
    rfl
  have width : 8*(b.words 1).length ≤ b.bytes := by simp [Block.words,Block.bytes,Nat.add_comm]
  rw [eq]
  exact slot.physical im (Nat.le_refl _) edges (slot.write f _ width)
    (slot.stored im.valid f.1 _ width) ins fixed.payload

/-- This boundary exposes the exact slab after metadata writes and before
the header store, including the optional removal of a retired head. -/
structure Issued (w : World) (u : ArenaView) (p l : UInt64) (v : ArenaView) : Prop where
  frame : Intact w v
  call : ∀ tag, observe (invoke procAllocIdx [tag,l] w.heap u) =
    .ok p #[wr v p (installed tag l),u]

def Control (w : World) (x : UInt64) (d : UInt32) :=
  Disjoint w (w.heap.maskedOff x d) 8

theorem lease_pop (ok : Allocator.active w.heap u l (Allocator.retire w.heap u l))
    (bits : Control w (segment w.heap u l) offLease)
    (head : Control w (headAddr w.heap u l) 0)
    (count : Control w (domainRow u) offAllocCount) :
    Issued w u (Allocator.address w.heap u l) l (Allocator.beforeInstall w.heap u l) := by
  constructor
  · have pop : Intact w (Allocator.popped w.heap u l) := (Intact.refl w).write _ _ _ bits
    have un : Intact w (Allocator.unlink w.heap u l) := pop.write _ _ _ head
    unfold Allocator.beforeInstall
    cases Allocator.retire w.heap u l
    · exact pop.write _ _ _ count
    · exact un.write _ _ _ count
  · intro tag
    change _ = Allocator.Result.ok _ #[Allocator.afterPop w.heap u tag l (Allocator.retire w.heap u l),u]
    cases e : Allocator.retire w.heap u l <;> rw [e] at ok
    · exact Allocator.replayObs (Allocator.popTrace ..) ok
    · exact Allocator.replayObs (Allocator.unlinkTrace ..) ok

open Allocator.Refill in
theorem lease_refill {last : Bool} (ok : available w.heap u l last)
    (bitmap : Control w (wordPtr w.heap (segment w.heap u l)) 0)
    (owned : Control w (wordPtr w.heap (segment w.heap u l)) offOwned)
    (summary : Control w (segment w.heap u l) offSummary)
    (nonFull : Control w (segment w.heap u l) offNonFullSummary)
    (cursor : Control w (segment w.heap u l) offCursor)
    (bits : Control w (segment w.heap u l) offLease)
    (head : Control w (headAddr w.heap u l) 0)
    (count : Control w (domainRow u) offAllocCount) :
    Issued w u (atSlot w.heap (segment w.heap u l) (Allocator.shift w.heap l)) l
      (before w.heap u l last) := by
  refine ⟨?_,fun tag => run w.heap u tag l ok⟩
  have claimed : Intact w (claim w.heap (segment w.heap u l)) := by
    unfold claim
    exact ((((((Intact.refl w).write _ _ _ bitmap).write _ _ _ owned).write _ _ _ summary).write
      _ _ _ nonFull).write _ _ _ cursor).write _ _ _ bits
  unfold before
  cases last
  · exact claimed.write _ _ _ count
  · exact (claimed.write _ _ _ head).write _ _ _ count

theorem Issued.alloc (run : Issued w u p (layout b) v) (im : Physical h ρ w)
    (slot : Slot w p b.bytes) (fr : Fresh h ρ p) (edges : Edges w b)
    (fixed : Fixed w (HeapInjection.extend ρ h p.toNat) b pl) :
    let σ := HeapInjection.extend ρ h p.toNat
    let t := publish w (finish v p b) p b
    observe (invoke procAllocIdx [b.tag.toUInt64,layout b] w.heap u) =
      .ok p #[wr v p (installed b.tag.toUInt64 (layout b)),u] ∧
    σ (h.allocFresh pl).1 = p ∧ Physical (h.allocFresh pl).2 σ t ∧ Preserved w.views t.views :=
  ⟨run.call _,(fr.insert pl).atNew,install_fixed im slot run.frame edges (fr.insert pl) fixed⟩

theorem reuseCtor {a : Nat} {tag : UInt16} {fs : List RcVal}
    (im : Physical h ρ w) (hole : h.getCell a = .reuseHole fs.length)
    (slot : Slot w (ρ a) b.bytes) (edges : Edges w b)
    (fixed : Fixed w ρ b (.ctor tag fs)) (u : ArenaView)
    (test : Allocator.reuseTest (rd w.heap (ρ a)) (layout b) = true) :
    let t := publish w (finish w.heap (ρ a) b) (ρ a) b
    ∃ g, h.reuseOrAllocCtor (.hole a fs.length) tag fs = .ok (a,g) ∧
      g.freshAllocs = h.freshAllocs ∧ g.reuseHits = h.reuseHits + 1 ∧
      observe (invoke procReuseAllocIdx [ρ a,tag.toUInt64,layout b] w.heap u) =
        .ok (ρ a) #[wr w.heap (ρ a) (installed tag.toUInt64 (layout b)),u] ∧
      Physical g ρ t ∧ Preserved w.views t.views := by
  let d := HeapCell.live 1 (.ctor tag fs)
  let g := {h.setCell a d with reuseHits := h.reuseHits + 1}
  have lt := reuseHole_implies_lt_size h hole
  have ins : Insert h g ρ ρ a (ρ a) (.ctor tag fs) :=
    ⟨getCell_setCell_self h lt d,rfl,fun _ ne => getCell_setCell_ne h ne d,fun _ _ => rfl,
      fun _ ne busy eq => ne (im.distinct _ _ (by simp [hole]) busy eq),fun _ _ _ _ _ _ => rfl⟩
  exact ⟨g,by simp [RcHeap.reuseOrAllocCtor,hole,g,d],by simp [g,RcHeap.setCell,lt],rfl,
    Allocator.replayObs (Allocator.reuseTrace ..)
      ⟨(Allocator.skip_of_ptr slot.lo slot.align).2.2,test,trivial⟩,
    install_fixed im slot (.refl _) edges ins fixed⟩

end Sinter.Assurance.HeapSim
