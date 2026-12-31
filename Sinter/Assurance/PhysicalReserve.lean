/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalBuffers
import Sinter.Assurance.PhysicalReplay

/-! The three small reserve procedures share the same lease router. The
temporary static layout is overwritten before any buffer is published. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
namespace Sinter.Assurance.HeapSim.Reserve
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (wr rd segment domainRow installed invoke observe afterPop active)
open HeapInjection (Injection)

inductive Kind where
  | array | bytes | nat

def data : Kind → Data
  | .array => .array [] []
  | .bytes => .bytes []
  | .nat => .magnitude bigNatObjTag []

def proc : Kind → UInt16
  | .array => ArrayLayout.alloc
  | .bytes => ByteOp.idx .reserve
  | .nat => NumLayout.alloc

def words (k : Kind) (cap : UInt64) :=
  match k with
  | .bytes => (cap+7) >>> 3
  | _ => cap

def request (k : Kind) (cap : UInt64) :=
  let n := words k cap + 2
  let lo := if evalCmp .ult false n 255 != 0 then n else 255
  lo ||| ((n-lo) <<< 8)

def pointer (v u : ArenaView) (k : Kind) (cap : UInt64) :=
  Allocator.address v u (request k cap)

def base (v u : ArenaView) (k : Kind) (cap : UInt64) :=
  afterPop v u arrayObjTag.toUInt64 (request k cap) false

def init (v : ArenaView) (p n : UInt64) :=
  wr (wr (wr v p (packObjHdr 1 arrayObjTag 0)) p 0 8) p n 16

def result (k : Kind) (v : ArenaView) (p cap : UInt64) :=
  let a := init v p (words k cap)
  match k with
  | .array => a
  | .bytes => wr (wr a p (packObjHdr 1 byteArrayTag 0)) p cap 16
  | .nat => wr a p (packObjHdr 1 bigNatObjTag 0)

variable (v u : ArenaView) (cap : UInt64)

def small (k : Kind) :=
  (evalCmp .ule false (words k cap) 508 != 0) = true ∧ active v u (request k cap) false

def returned (k : Kind) :=
  let p := pointer v u k cap
  Allocator.Result.ok p #[result k (base v u k cap) p cap,u]

theorem array_path :
    Allocator.trace ArrayLayout.alloc [cap] v u [true,true,true,true,false] =
      (small v u cap .array,returned v u cap .array) := by path_refl

theorem nat_path :
    Allocator.trace NumLayout.alloc [cap] v u [true,true,true,true,false] =
      (small v u cap .nat,returned v u cap .nat) := by path_refl

theorem bytes_path :
    Allocator.trace (ByteOp.idx .reserve) [cap] v u [true,true,true,true,true,false] =
      ((evalCmp .ule false cap 0x7fffffffffffffff != 0) = true ∧ small v u cap .bytes,
        returned v u cap .bytes) := by path_refl

variable {v u cap} {w : World} {p : UInt64} {k : Kind} {n : Nat} {h : RcHeap} {ρ : Injection}

theorem call (ok : small v u cap k) (size : k = .bytes → cap ≤ 0x7fffffffffffffff) :
    observe (invoke (proc k) [cap] v u) = returned v u cap k := by
  cases k with
  | array => exact Allocator.replayObs (array_path ..) ok
  | nat => exact Allocator.replayObs (nat_path ..) ok
  | bytes => exact Allocator.replayObs (bytes_path ..) ⟨by simp [evalCmp,size rfl],ok⟩

structure Header (w : World) (p : UInt64) (v : ArenaView) (tag : UInt16) (cap : UInt64) : Prop where
  frame : Intact w v
  header : baReadU64LE v.bytes p.toNat = packObjHdr 1 tag 0
  empty : baReadU64LE v.bytes (p.toNat+8) = 0
  space : baReadU64LE v.bytes (p.toNat+16) = cap

theorem offset (ok : HeapOK w) (slot : Slot w p n) (len : 24 ≤ n) (f : Intact w v)
    {d : UInt32} (bound : d.toNat ≤ 16) :
    v.maskedOff p d = p.toNat + d.toNat := by
  have sl : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
  have := slot.fit
  rw [ArenaView.maskedOff,f.1.mask]; exact sl.address (by omega)

theorem local_store (ok : HeapOK w) (slot : Slot w p n) (len : 24 ≤ n)
    (f : Intact w v) (y : UInt64) (d : UInt32) (bound : d.toNat ≤ 16) :
    Intact w (wr v p y d) ∧
    baReadU64LE (wr v p y d).bytes (p.toNat+d.toNat) = y ∧
    ∀ i, i+8 ≤ d.toNat ∨ d.toNat+8 ≤ i →
      baReadU64LE (wr v p y d).bytes (p.toNat+i) = baReadU64LE v.bytes (p.toNat+i) := by
  refine ⟨f.write _ _ _ ?_,?_,?_⟩
  · rw [offset ok slot len (.refl w) bound]
    intro q c hq hi cov
    have := slot.apart _ _ hq hi cov
    omega
  · simp only [wr,ArenaView.writeMasked,offset ok slot len f bound]
    apply baReadU64LE_write_self
    rw [f.1.size]
    have := slot.fit; have := capacity ok; omega
  · intro i dis
    simp only [wr,ArenaView.writeMasked,offset ok slot len f bound]
    exact baReadU64LE_write_disjoint _ _ _ _ (by omega)

theorem initialized (ok : HeapOK w) (slot : Slot w p n) (len : 24 ≤ n) (f : Intact w v)
    (k : Kind) (cap : UInt64) : Header w p (result k v p cap) (data k).tag cap := by
  obtain ⟨a,ha,_⟩ := local_store ok slot len f (packObjHdr 1 arrayObjTag 0) 0 (by decide)
  obtain ⟨b,hb,fb⟩ := local_store ok slot len a 0 8 (by decide)
  obtain ⟨c,hc,fc⟩ := local_store ok slot len b (words k cap) 16 (by decide)
  have size := (fc 8 (by decide)).trans hb
  cases k with
  | array =>
    exact ⟨c,(fc 0 (by decide)).trans ((fb 0 (by decide)).trans ha),size,hc⟩
  | nat =>
    obtain ⟨d,hd,fd⟩ := local_store ok slot len c (packObjHdr 1 bigNatObjTag 0) 0 (by decide)
    exact ⟨d,hd,(fd 8 (by decide)).trans size,(fd 16 (by decide)).trans hc⟩
  | bytes =>
    obtain ⟨d,hd,fd⟩ := local_store ok slot len c (packObjHdr 1 byteArrayTag 0) 0 (by decide)
    obtain ⟨e,he,fe⟩ := local_store ok slot len d cap 16 (by decide)
    exact ⟨e,(fe 0 (by decide)).trans hd,(fe 8 (by decide)).trans ((fd 8 (by decide)).trans size),he⟩

theorem Header.physical (im : Physical h ρ w)
    (slot : Slot w p ((data k).span cap.toNat)) (fr : Fresh h ρ p)
    (head : Header w p v (data k).tag cap) :
    let t := publish w v p (data k).block
    Physical (h.allocFresh (data k).payload).2 (HeapInjection.extend ρ h p.toNat) t ∧
      Preserved w.views t.views := by
  let d := data k
  let t := publish w v p d.block
  have width : d.block.bytes ≤ d.span cap.toNat := by change 8 ≤ 24 + _; omega
  have edges : Edges w d.block :=
    ⟨rfl,by change 0 < 256; decide,by change 0 < 256; decide,
      fun _ mem => False.elim (by change _ ∈ ([] : AbiWords) at mem; simp at mem),fun _ _ => Nat.zero_le _⟩
  have fit : p.toNat + d.span cap.toNat ≤ w.heap.byteLen.toNat := slot.fit
  have img : Stored v p (d.block.words 1) := by
    apply stored_of_reads
    · change p.toNat + 8*1 ≤ _
      rw [head.frame.1.size]
      have := capacity im.valid; unfold Data.span at fit; omega
    intro i y eq
    cases i with
    | zero => cases eq; exact head.header
    | succ i => change ([] : AbiWords)[i]? = some y at eq; simp at eq
  have buf : Buffer t p d.block 0 d.stride := by
    unfold Buffer
    rw [show t.heap = v from rfl,head.empty,head.space,head.frame.1.len]
    refine ⟨rfl,rfl,Nat.zero_le _,by unfold Data.span at fit; omega,?_⟩
    intro q c hq lt
    rw [UInt64.lt_iff_toNat_lt] at lt
    rcases at_publish.mp hq with ⟨rfl,_⟩ | hq
    · omega
    · have dis := slot.apart _ _ hq _ (.inl rfl)
      change p.toNat+d.span cap.toNat ≤ q.toNat ∨ _ at dis
      unfold Data.span at dis; omega
  refine slot.physical im width edges head.frame img (fr.insert _) ?_
  cases k with
  | array => exact .inl ⟨rfl,buf,[],trivial,fun i y e => by simp at e⟩
  | bytes => exact .inr (.inl ⟨rfl,buf,fun i y e => by simp at e⟩)
  | nat =>
    refine ⟨rfl,?_⟩
    rw [ite_eq_left (Or.inl rfl)]
    exact ⟨[],rfl,buf,fun i y e => by simp at e⟩

theorem run (im : Physical h ρ w) (views : w.views = #[w.heap,u])
    (ok : small w.heap u cap k) (size : k = .bytes → cap ≤ 0x7fffffffffffffff)
    (bits : Control w (segment w.heap u (request k cap)) offLease)
    (count : Control w (domainRow u) offAllocCount)
    (slot : Slot w (pointer w.heap u k cap) ((data k).span cap.toNat))
    (fr : Fresh h ρ (pointer w.heap u k cap)) :
    ∃ r : Run, r.initial = w ∧ r.args = [cap] ∧ r.result = .answer (pointer w.heap u k cap) ∧
      r.exec (Allocator.procedure (proc k)) ∧ r.safe (Allocator.procedure (proc k)) ∧
      r.decoded (.ptr h.cells.size) (h.allocFresh (data k).payload).2 := by
  let p := pointer w.heap u k cap
  let v := result k (base w.heap u k cap) p cap
  let t := publish w v p (data k).block
  have len : 24 ≤ (data k).span cap.toNat := Nat.le_add_right ..
  have f : Intact w (base w.heap u k cap) := by
    have pop : Intact w (Allocator.popped w.heap u (request k cap)) := (Intact.refl w).write _ _ _ bits
    exact (local_store im.valid slot len (pop.write _ _ _ count)
      (installed arrayObjTag.toUInt64 (request k cap)) 0 (by decide)).1
  have hh := initialized im.valid slot len f k cap
  obtain ⟨phys,frame⟩ := hh.physical im slot fr
  have obs : observe (invoke (proc k) [cap] w.heap u) = .ok p #[v,u] := call ok size
  obtain ⟨log,exec,safe⟩ := invoke_safe im.valid views obs
  have mem : t.views = #[v,u] := by change w.views.set! 0 v = _; rw [views]; rfl
  have pres : Preserved w.views #[v,u] := by rw [← mem]; exact frame
  exact ⟨⟨[cap],w,256,#[v,u],log,.answer p⟩,rfl,rfl,rfl,exec,safe,pres,t,mem,phys.valid,
    _,phys,(fr.insert (data k).payload).atNew.symm⟩

end Sinter.Assurance.HeapSim.Reserve
