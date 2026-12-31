/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.RefillImage
import Sinter.Assurance.LazyDrop
import Sinter.Assurance.UnaryReset

/-! Runtime procedure refinements. Path.run_ok connects each local
calculation to Ir.evalModule on the unmodified linked runtimeFuncs.
The image covers local constructors. Shared roots and the work stack
are outside that image. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Ir.Slab Perceus Sinter.Runtime Cert.HeapInjection

/-- Both count bytes are preserved by the checked increment, including
on objects with unscanned words. The high 32 bits are unchanged. -/
theorem split_retain (h w : ArenaView) (p : UInt64) (r : UInt32)
    (tag : UInt16) (scan raw : UInt8) (ptr : skip p = false)
    (load : rd h p = packSplitHdr r tag scan raw)
    (counted : r ≠ 0) (room : r ≠ 0xffffffff) :
    invoke procDupIdx [p] h w =
      some (.returned p #[wr h p (packSplitHdr r tag scan raw + 1),w] []) ∧
    (packSplitHdr r tag scan raw + 1) >>> 32 = packSplitHdr r tag scan raw >>> 32 := by
  have low := lowRc r tag scan raw
  have nz : eq32 (rd h p) 0 = false := by
    rw [eq32_iff,load,low]; exact decide_eq_false counted
  have ok : eq32 (rd h p) 0xffffffff = false := by
    rw [eq32_iff,load,low]; exact decide_eq_false room
  refine ⟨by have e := retain_path h w p ptr nz ok; rwa [load] at e,?_⟩
  have limit : r.toNat ≠ 4294967295 := fun eq => room (UInt32.toNat_inj.mp eq)
  have val := congrArg UInt32.toNat low
  rw [UInt64.toNat_toUInt32] at val
  have bound := (packSplitHdr r tag scan raw).toNat_lt
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,UInt64.toNat_add]
  change ((packSplitHdr r tag scan raw).toNat + 1) % 2^64 / 2^32 =
      (packSplitHdr r tag scan raw).toNat / 2^32
  omega

/-- Composition at an injected pointer. Both
reference operations execute on the resulting bytes. -/
theorem retain_release {H : RcHeap} {h : ArenaView} {u a n : Nat} {ρ : Injection}
    {t : UInt16} {fs : List RcVal} (im : Image H h.bytes u ρ)
    (sl : Cert.HeapInjection.Slab h u) (live : H.getCell a = .live n (.ctor t fs))
    (room : n+1 < 2^32) (w : ArenaView) :
    ∃ G v K z, retainObj H (.ptr a) = .ok G ∧
      invoke procDupIdx [ρ a] h w = some (.returned (ρ a) #[v,w] []) ∧
      releaseObj 1 G (.ptr a) = .ok K ∧
      invoke procDropLazyIdx [ρ a] v w = some (.returned 0 #[z,w] []) ∧
      K.getCell a = H.getCell a ∧ Image K z.bytes u ρ := by
  have pos := (im.ctor live).1
  cases n with
  | zero => omega
  | succ n =>
    let p := ρ a
    let v := wr h p (header (n+2) t fs.length)
    let G := H.setCell a (.live (n+2) (.ctor t fs))
    have im' : Image G v.bytes u ρ := im.store_rc sl live (by omega) room
    have sl' : Cert.HeapInjection.Slab v u :=
      ⟨ArenaView.writeMasked_preserves_wf h sl.wf _ _ _ _,sl.power,sl.fits⟩
    have now : G.getCell a = .live (n+2) (.ctor t fs) :=
      getCell_setCell_self H (live_implies_lt_size H live) _
    obtain ⟨K,z,drop,run,image⟩ := release_refines im' sl' now w 0
    refine ⟨G,v,K,z,by simp [G,retainObj,RcHeap.dupVal,live],?_,drop,run,?_,image⟩
    · have ptr := (address_ok im sl (a := a) (by simp [live])).1
      have low := lowHeader (t := t) (k := fs.length) (im.ctor live).2.1
      have r := retain_path h w (ρ a) ptr
      rw [readHeader im sl live,eq32_iff,eq32_iff,header_inc room (im.ctor live).2.2.1] at r
      apply r
      · apply decide_eq_false
        rw [← UInt32.toNat_inj,low]
        exact Nat.ne_of_gt pos
      · apply decide_eq_false
        rw [← UInt32.toNat_inj,low]
        change n+1 ≠ 4294967295
        omega
    · simp [releaseObj,RcHeap.dropVal,now] at drop
      subst K
      rw [getCell_setCell_self G (live_implies_lt_size G now),live]


/-- Exhaustion expressed solely by input state. An empty class, pool,
remote list and drop queue leave no source of storage at a full bump.
Even the control rows survive both reclamation attempts unchanged. -/
theorem capacity_trap (h w : ArenaView) (tag layout : UInt64)
    (valid : layout ≤ 65535) (fits : limit h ≤ h.byteLen) (lo : 128 < limit h)
    (full : atomicRead h 0 offBumpPtr = limit h)
    (pool : atomicRead h 0 offFreeSegPool = 0)
    (empty : segment h w layout = 0) (noRemote : remote h w = 0) (noWork : depth h w = 0) :
    observe (invoke procAllocIdx [tag,layout] h w) = .trap 10 #[h,w] := by
  have dr : draining h w = false := by simp [draining,noWork,evalCmp]
  have first : (evalCmp .ule false layout 65535 != 0) = true := by simp [evalCmp,valid]
  have miss : (segment h w layout != 0) = false := by rw [empty]; rfl
  have idle : (depth h w != 0) = false := by rw [noWork]; rfl
  have quiet : (remote h w != 0) = false := by rw [noRemote]; rfl
  by_cases compact : limit h < 65536
  · have sm : (small h != 0) = true := by simp [small,evalCmp,compact]
    have vacant : rd h 0 offFreeSegPool = 0 := pool
    have ne : limit h ≠ heapDataStart := by
      intro eq
      rw [eq] at lo
      exact (Nat.lt_irrefl 128) lo
    have stop : compactAvailable h = false := by
      simp [compactAvailable,full,vacant,evalCmp,ne,fits]
    exact replayObs (compactOOMTrace h w tag layout)
      ⟨first,miss,idle,quiet,miss,sm,stop,dr,rfl,miss,trivial⟩
  · have sm : (small h != 0) = false := by simp [small,evalCmp,compact]
    have big : (32768 : UInt64) ≤ limit h := by
      rw [UInt64.le_iff_toNat_le]
      rw [UInt64.lt_iff_toNat_lt] at compact
      change ¬ (limit h).toNat < 65536 at compact
      change 32768 ≤ (limit h).toNat
      omega
    refine replayObs (regularOOMTrace h w tag layout)
      ⟨first,miss,idle,quiet,miss,sm,?_,?_,?_,rfl,dr,rfl,miss,trivial⟩
    · simp [evalCmp,fits,big]
    · rw [pool]; rfl
    · rw [full]
      generalize ((limit h + 32767) &&& IncineratorGc.segBaseMask) = base
      by_cases more : limit h < base + 32768
      · have high : ¬ base + 32768 ≤ limit h := fun bad =>
          Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp more) (UInt64.le_iff_toNat_le.mp bad)
        simp [evalCmp,high]
      · simp [evalCmp,more]

namespace Example

/-- Compact segment with a single 64-byte slot left on the lease.
The last pop must also unlink the segment. -/
def work : ArenaView := (mkFreshHeapArenas 2048 64)[1]!

def compact (linked : Bool) : ArenaView :=
  let base := (mkFreshHeapArenas 2048 64)[0]!
  let words : List (Nat × UInt64) :=
    [(0,2048),(8,2048),(64,if linked then 256 else 0),(192,256),
     (256,0xffffffffffffffff),(512,0xffffffffffffffff),
     (1024,fullSummary),(1040,6),(1056,12),(1064,1024),
     (1072,if linked then 2048 else 0),(1088,1792)]
  let (_,data) := words.foldr (fun (atByte,value) (next,tail) =>
    (atByte,SinterFunc.prependWord value (List.replicate (next - (atByte+8)) 0 ++ tail)))
    (2064,[])
  {base with bytes := ⟨⟨data⟩⟩}

def injection : Injection := fun _ => 0

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private theorem empty : Image {} (compact true).bytes 2048 injection := by
  refine ⟨by decide,rfl,by decide +kernel,by decide,by decide +kernel,?_,?_,?_⟩
  · intro j hj; simp [RcHeap.getCell] at hj
  · intro j q _ hj; simp [RcHeap.getCell] at hj
  · intro j; simp [RcHeap.getCell,Stored]

private theorem outside {p n} (lo : 8 ≤ p) : Outside {} injection p n := by
  refine ⟨lo,?_⟩
  intro j hj; simp [RcHeap.getCell] at hj

private theorem credit : Credit {} injection 2048 (compact true) work 0 0 := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,outside (by decide +kernel),
    outside (by decide +kernel),outside (by decide +kernel),?_⟩
  intro i bound hit
  have eq : i = 11 := by
    have mask : lease (compact true) work 0 = 2048 := by decide +kernel
    rw [mask] at hit
    change ((2^11 : Nat).testBit i.toNat) = true at hit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hit
    apply UInt64.toNat_inj.mp
    change i.toNat = 11
    omega
  subst i
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,outside (by decide +kernel)⟩

/-- Inhabited call boundary for the lease theorem. The last physical
address is 1280 + 11 * 64, while the first logical index is zero. -/
theorem last_slot :
    ∃ v, observe (invoke procAllocIdx [37,0] (compact true) work) = .ok 1984 #[v,work] ∧
      Image (({} : RcHeap).allocFresh (.ctor 37 [])).2 v.bytes 2048 (extend injection {} 1984) := by
  have sl : Cert.HeapInjection.Slab (compact true) 2048 :=
    ⟨by decide +kernel,⟨11,rfl⟩,by decide +kernel⟩
  have den : Denotes {} := by intro a n t fs e; simp [RcHeap.getCell] at e
  have run := alloc_refines empty sl den 37 [] (by decide) (by simp) credit
  have p : address (compact true) work 0 = 1984 := by decide +kernel
  obtain ⟨v,_,_,call,_,img⟩ := run
  change observe (invoke procAllocIdx [37,0] (compact true) work) =
    .ok (address (compact true) work 0) #[v,work] at call
  change Image (({} : RcHeap).allocFresh (.ctor 37 [])).2 v.bytes 2048
    (extend injection {} (address (compact true) work 0).toNat) at img
  rw [p] at call img
  exact ⟨v,call,img⟩

theorem no_slot :
    observe (invoke procAllocIdx [37,0] (compact false) work) = .trap 10 #[compact false,work] := by
  apply capacity_trap <;> decide +kernel

end Example
end Sinter.Assurance.Allocator
