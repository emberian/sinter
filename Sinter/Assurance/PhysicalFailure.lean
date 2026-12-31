/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalReplay
import Sinter.Assurance.LoweringSteps

/-! Resource traps. The heap limit is a separate formatting invariant.
A physical image alone permits zeroed control words on a nonempty view. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000
namespace Sinter.Assurance.HeapSim
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (procedure observe)
variable {w : World} {h : RcHeap} {ρ : HeapInjection.Injection}

theorem limit_iff (ok : HeapOK w) (fit : 16 ≤ w.heap.byteLen.toNat) :
    Allocator.limit w.heap = w.heap.byteLen ↔ baReadU64LE w.heap.bytes 8 = w.heap.byteLen := by
  have slab : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
  have off : w.heap.maskedOff 0 offHeapLimit = 8 := slab.address (x := 0) (d := offHeapLimit) fit
  simp only [Allocator.limit,Allocator.rd,ArenaView.readMasked,off]

theorem limit_word (ok : HeapOK w) (fit : 16 ≤ w.heap.byteLen.toNat)
    (formatted : Allocator.limit w.heap = w.heap.byteLen) :
    baReadU64LE w.heap.bytes 8 = w.heap.byteLen :=
  (limit_iff ok fit).mp formatted

theorem packed_limit {xs args} (pack : PackedArgs xs args w) :
    Allocator.limit w.heap = w.heap.byteLen := by
  obtain ⟨⟨fit,word⟩,_,im,_⟩ := pack
  exact (limit_iff im.valid fit).mpr word

theorem trap_log {o : Option StepOutcome} {vs} (trap : observe o = .trap 10 vs) :
    ∃ log, o = some (.trapped 10 vs log) := by
  cases o with
  | none => contradiction
  | some step =>
    cases step with
    | next | returned => contradiction
    | trapped code views log => cases trap; exact ⟨log,rfl⟩

theorem exhausted (im : Physical h ρ w) {u : ArenaView} (views : w.views = #[w.heap,u])
    (fit : 16 ≤ w.heap.byteLen.toNat) (formatted : Allocator.limit w.heap = w.heap.byteLen)
    (tag layout : UInt64) {small : Bool} (empty : Allocator.exhausted w.heap u layout small)
    (v : RcVal) :
    ∃ log, let r : Run := ⟨[tag,layout],w,256,w.views,log,.outOfMemory⟩
           r.exec (procedure procAllocIdx) ∧ r.decoded v h ∧
           baReadU64LE w.heap.bytes 8 = w.heap.byteLen := by
  have trap : observe (Allocator.invoke procAllocIdx [tag,layout] w.heap u) = .trap 10 #[w.heap,u] := by
    cases small
    · exact Allocator.replayObs (Allocator.regularOOMTrace ..) empty
    · exact Allocator.replayObs (Allocator.compactOOMTrace ..) empty
  obtain ⟨log,run⟩ := trap_log trap
  have word := limit_word im.valid fit formatted
  refine ⟨log,?_,⟨Preserved.refl im.valid.spatial,w,rfl,im.valid,word⟩,word⟩
  change evalModule 256 _ _ w.views = some (.trapped 10 w.views log)
  rw [views]; exact run

def initial (m : SinterModule) (args : AbiWords) (vs : Arenas) :=
  (start (CompositionalLink.closedEnv m) m.entryFunc args #[] vs).getD default

def successor (m : SinterModule) (s : ExecState) : ExecState :=
  match indexedStep m s with
  | some (.next t) => t
  | _ => default

/-- An actual failure edge in the byte allocator. The high bit of the
request would invalidate rounding to a word count. No store is executed. -/
theorem reserve_failure (im : Physical h ρ w) (fit : 16 ≤ w.heap.byteLen.toNat)
    (formatted : Allocator.limit w.heap = w.heap.byteLen) (v : RcVal) :
    let r : Run := ⟨[2^63],w,4,w.views,[],.outOfMemory⟩
    r.safe (procedure (ByteOp.idx .reserve)) ∧ r.decoded v h := by
  let m := procedure (ByteOp.idx .reserve)
  let s := initial m [2^63] w.views
  let t := successor m s
  let u := successor m t
  let z := successor m u
  have iso := Preserved.refl im.valid.spatial
  have fs : Preserved w.views s.arenas := by rw [show s.arenas = w.views by path_refl]; exact iso
  have ft : Preserved w.views t.arenas := by rw [show t.arenas = w.views by path_refl]; exact iso
  have fu : Preserved w.views u.arenas := by rw [show u.arenas = w.views by path_refl]; exact iso
  refine ⟨⟨s,by path_refl,2,u,z,by change 2+1 < 4; decide,?_,?_,.inr (.inr ⟨by path_refl,by path_refl⟩),?_⟩,
    iso,w,rfl,im.valid,limit_word im.valid fit formatted⟩
  · exact .step (t := t) (by rw [← indexedStep_eq]; path_refl) fs
      (.step (by rw [← indexedStep_eq]; path_refl) ft (.zero _ fu))
  · rw [← indexedStep_eq]; path_refl
  · rw [← indexedStep_eq]; path_refl

namespace Boundary

def view : ArenaView := ⟨4096,255,256,⟨Array.replicate 272 0⟩⟩
def blank : World := ⟨[],empty,{heap := {},participants := 0},view,#[view]⟩

theorem packed : PackedImage [] [] blank := by
  have ok : HeapOK blank := by
    refine ⟨rfl,⟨8,rfl⟩,?_,fun _ h => False.elim (Nat.lt_irrefl _ h),
      ?_,by simp [blank],?_,?_,?_,?_,?_,?_,?_⟩
    · intro i v hv
      obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp hv
      change i < 1 at lt
      obtain rfl : i = 0 := by omega
      subst v
      refine ⟨(by decide +kernel : view.wf = true),
        (by decide +kernel : view.basePtr.toNat + view.bytes.size ≤ 2^64),?_⟩
      intro j u hu ne
      have := (getElem?_eq_some_iff.mp hu).1
      change j < 1 at this
      omega
    all_goals simp [World.At,blank]
  refine ⟨fun _ => 0,⟨ok,?_,?_⟩,trivial⟩
  · intro i j a; simp [RcHeap.getCell] at a
  · intro i n pl a; simp [RcHeap.getCell] at a

/-- Two disjoint arenas with no logical cells. The control bytes may
describe either a fresh arena or an exhausted allocator. -/
def pair (v u : ArenaView) : World := ⟨[],empty,{heap := {},participants := 0},v,#[v,u]⟩

theorem pair_ok {v u : ArenaView} {n : Nat}
    (mask : v.maskPow2Minus1.toNat = 2^n - 1)
    (geometry : v.wf = true ∧ u.wf = true ∧ v.basePtr.toNat + v.bytes.size ≤ u.basePtr.toNat ∧
      u.basePtr.toNat + u.bytes.size ≤ 2^64) : HeapOK (pair v u) := by
  refine ⟨rfl,⟨n,mask⟩,?_,fun _ h => False.elim (Nat.lt_irrefl _ h),
    ?_,by simp [pair],?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨hv,hu,dis,cap⟩ := geometry
    intro i a h
    obtain ⟨lt,rfl⟩ := getElem?_eq_some_iff.mp h
    change i < 2 at lt
    have which : i = 0 ∨ i = 1 := by omega
    rcases which with rfl|rfl
    · refine ⟨hv,Nat.le_trans dis (by omega),?_⟩
      intro j b hj ne
      obtain ⟨lt,rfl⟩ := getElem?_eq_some_iff.mp hj
      change j < 2 at lt
      obtain rfl : j = 1 := by omega
      exact .inl dis
    · refine ⟨hu,cap,?_⟩
      intro j b hj ne
      obtain ⟨lt,rfl⟩ := getElem?_eq_some_iff.mp hj
      change j < 2 at lt
      obtain rfl : j = 0 := by omega
      exact .inr dis
  all_goals simp [World.At,pair]

def ready := pair (mkFreshHeapArenas 256 64)[0]! (mkFreshHeapArenas 256 64)[1]!

theorem ready_ok : HeapOK ready ∧ HeapLimit ready := by
  exact ⟨pair_ok (n := 8) rfl (by decide +kernel),by unfold HeapLimit; decide +kernel⟩

theorem unformatted : ¬ PackedArgs [] [] blank := by
  intro p
  exact (by decide +kernel : baReadU64LE view.bytes 8 ≠ view.byteLen) p.1.2

def source : AnfModule :=
  ⟨[{name := "reserve",params := [],body :=
      .letVal 0 (.arrayReserve (.scalar 1024)) (.ret (.var 0))}],0⟩
def rc := perceusCompileModule source
def result := (({} : RcHeap).allocFresh (.array [])).2

theorem reserve_trap :
    observe (evalModule 64 (linked rc) [] blank.views) = .trap 10 blank.views := by
  rw [evalModule_eq_indexed]
  path_refl

/-- Restore only the old packing rule. Keep the table, signature and
intermediate bounds as well as both required postconditions. -/
def UnformattedHeap :=
  ∀ {p xs v h k} (r : Run), PureWf p → TableFits (perceusCompileModule p) →
    Lowering.TaggedSteps (perceusCompileModule p) xs →
    Perceus.RcSound.evalRcModule k (perceusCompileModule p) xs = .ok (v,h) →
    PackedImage xs r.args r.initial → r.exec (linked (perceusCompileModule p)) →
    r.safe (linked (perceusCompileModule p)) ∧ r.decoded v h

theorem reserve_range : Lowering.TaggedSteps rc [] := by
  intro d hd _
  obtain rfl := Option.some.inj hd
  refine Lowering.InRange.bind (by rfl) (by trivial) ?_
  exact fun _ _ => Lowering.InRange.ret

/-- The source evaluates successfully. The linked array-size guard rejects
the request on this isolated view. Any decoding world must use that same
arena zero, so it cannot repair the missing limit word. -/
theorem missing_limit : ¬ UnformattedHeap := by
  intro sound
  have wf : PureWf source := by
    refine ⟨⟨by decide,?_⟩,rfl⟩
    intro d mem
    simp [source] at mem
    subst d
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,AlphaHygiene.scan,BitSet.contains_empty]
  have eval : Perceus.RcSound.evalRcModule 16 rc [] = .ok (.ptr 0,result) := by path_refl
  obtain ⟨log,exec⟩ := trap_log reserve_trap
  let r : Run := ⟨[],blank,64,blank.views,log,.outOfMemory⟩
  have fits : TableFits rc := by unfold TableFits; decide +kernel
  obtain ⟨_,_,z,views,ok,word⟩ := sound r wf fits reserve_range eval packed exec
  change z.views = blank.views at views
  have exactView := ok.arena
  rw [views] at exactView
  have same : view = z.heap := Option.some.inj exactView
  change baReadU64LE z.heap.bytes 8 = z.heap.byteLen at word
  rw [← same] at word
  exact (by decide +kernel : baReadU64LE view.bytes 8 ≠ view.byteLen) word

end Boundary
end Sinter.Assurance.HeapSim
