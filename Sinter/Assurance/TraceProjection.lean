/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations
import Sinter.Memory.BackendImmCompile

/-! Finite histories of the observable byte changes in a machine run.

`Projection` timestamps effects by instruction number. Several bytes can
change at one number, whereas IMM serials are unique within each thread.
We give each byte its own serial stream. This records exactly the changed
bytes, including multiple changes to the same byte. It does not infer loads,
unchanged stores, or source-level atomic ordering from memory snapshots.
For instruction histories, the separate selection lemmas below retain the
supplied events, reads-from edges and barriers. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Sinter.Assurance
open Sinter.Memory

namespace ByteTrace

/-- A sparse, time-ordered enumeration. Each pair occurs just once. -/
structure Changes (mem : Nat → ReadByte) (n count : Nat) where
  step : Fin count → Nat
  cell : Fin count → Nat
  bounds : ∀ i, step i < n ∧ cell i < 2^64
  changed : ∀ i, let a := BitVec.ofNat 64 (cell i)
    mem (step i) a ≠ mem (step i + 1) a
  cover : ∀ k < n, ∀ a, mem k a ≠ mem (k+1) a → ∃ i, step i = k ∧ cell i = a.toNat
  unique : ∀ i j, step i = step j → cell i = cell j → i = j
  order : ∀ i j, step i < step j → i.val < j.val

/-- Existence only. A concrete trace can instead supply its own sparse log. -/
theorem enumerate (mem : Nat → ReadByte) (n : Nat) : ∃ count, Nonempty (Changes mem n count) := by
  let test := fun p : Nat => decide (mem (p / 2^64) (BitVec.ofNat 64 (p % 2^64)) ≠
    mem (p / 2^64 + 1) (BitVec.ofNat 64 (p % 2^64)))
  let l := (List.range (n * 2^64)).filter test
  let key := fun i : Fin l.length => l[i.val]
  have memKey (i) : key i < n * 2^64 ∧ test (key i) = true := by
    have h : key i ∈ l := List.getElem_mem _
    exact ⟨List.mem_range.mp (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
  have inc (i j : Fin l.length) (lt : i.val < j.val) : key i < key j := by
    have h : l.Pairwise (· < ·) := List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
    exact List.pairwise_iff_getElem.mp h _ _ i.isLt j.isLt lt
  refine ⟨_,⟨⟨fun i => key i / 2^64,fun i => key i % 2^64,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i
    have := (memKey i).1
    omega
  · exact fun i => of_decide_eq_true (memKey i).2
  · intro k hk a ne
    have := a.isLt
    let p := k * 2^64 + a.toNat
    have div : p / 2^64 = k := by unfold p; omega
    have rem : p % 2^64 = a.toNat := by unfold p; omega
    have hit : p ∈ l := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by unfold p; omega),?_⟩
      simpa [test,div,rem] using ne
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hit
    exact ⟨⟨i,hi⟩,by change l[i] / _ = _; rw [eq,div],by change l[i] % _ = _; rw [eq,rem]⟩
  · intro i j a b
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · have := inc i j h; omega
    · exact Fin.ext h
    · have := inc j i h; omega
  · intro i j h
    rcases Nat.lt_trichotomy i.val j.val with u|u|u
    · exact u
    · cases Fin.ext u; exact False.elim (Nat.lt_irrefl _ h)
    · have := inc j i u; omega

namespace Changes
variable {mem : Nat → ReadByte} {n count : Nat} (d : Changes mem n count)

def graph : ImmExec (Fin count) where
  ev i := { tid := d.cell i, kind := .write, mode := .Plain, addr := d.cell i,
            value := (mem (d.step i + 1) (BitVec.ofNat 64 (d.cell i))).toNat }
  sn i := d.step i + 1
  src _ i := i
  mo _ i := n + i.val + 1

theorem writes (c i) : d.graph.Write c i ↔ c = d.cell i := by
  change (_ ∧ d.cell i ≤ c ∧ c < d.cell i + 1) ↔ _
  constructor
  · exact fun h => Nat.le_antisymm (Nat.le_of_lt_succ h.2.2) h.2.1
  · rintro rfl
    exact ⟨rfl,Nat.le_refl _,Nat.lt_succ_self _⟩

theorem value (i) : ((d.graph.ev i).byte (d.cell i)).toBitVec =
    mem (d.step i + 1) (BitVec.ofNat 64 (d.cell i)) := by
  simp only [graph,Memory.Event.byte,Nat.sub_self,Nat.mul_zero,Nat.shiftRight_zero]
  change BitVec.ofNat 8 (mem _ _).toNat = _
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem project : Projection d.graph n mem := by
  refine ⟨?_,?_,fun _ _ h => by cases h.1⟩
  · intro k hk a diff
    obtain ⟨i,h,e⟩ := d.cover k hk a diff
    exact ⟨i,(d.writes _ _).mpr e.symm,congrArg Nat.succ h,by
      rw [← e,d.value,h,e,BitVec.ofNat_toNat,BitVec.setWidth_eq]⟩
  · intro c i w
    rw [(d.writes c i).mp w]
    exact ⟨(d.bounds i).1,(d.bounds i).2,d.value i⟩

theorem shape : d.graph.Shape := by
  refine ⟨fun i j s h => d.unique i j (Nat.succ.inj h) s,?_,fun _ _ h => False.elim h,
    ?_,fun _ h => False.elim h⟩
  · intro c i j _ _ eq
    change n + i.val + 1 = n + j.val + 1 at eq
    exact Fin.ext (by omega)
  · rintro _ _ (((h|h)|h)|h) <;> exact False.elim h

def packet (i : Fin count) : TsoMachine.Packet :=
  ((d.cell i).toUInt64,⟨#[(d.graph.ev i).byte (d.cell i)]⟩)

/-- The packet at each modification really writes the new byte. -/
theorem packet_at (i) :
    (TsoMachine.packetByte (d.packet i) (d.cell i)).map UInt8.toBitVec =
      some (mem (d.step i+1) (BitVec.ofNat 64 (d.cell i))) := by
  simp [TsoMachine.packetByte,packet,d.value]

theorem noFull (i) : ¬ d.graph.full i := by
  rintro (h | (⟨_,h⟩ | ⟨_,h⟩) | ⟨_,h⟩) <;> cases h

/-- Drain in log order after the last issue. Each FIFO cut contains
    exactly the earlier stores to that byte, newest first. -/
def replay : TsoMachine.Replay d.graph where
  time i := n + i.val + 1
  issue i := by
    have := (d.bounds i).1
    change d.step i + 1 ≤ _
    omega
  immediate _ h := False.elim (h rfl)
  distinct i j eq := Fin.ext (by omega)
  fifo i j _ p _ := by
    have := d.order i j (Nat.lt_of_succ_lt_succ p.2)
    omega
  emptyBefore _ f _ _ h := False.elim (d.noFull f h)
  emptyAfter f _ h := False.elim (d.noFull f h)
  lockStep _ _ h := False.elim h
  propagate _ _ _ := rfl
  shape := d.shape
  pack := d.packet
  init a := (mem 0 a.toBitVec).toNat.toUInt8
  shared _ := []
  pending r := (List.finRange count).reverse.filter fun w =>
    decide (d.cell w = d.cell r ∧ d.step w < d.step r)
  bytes _ _ h := by cases h.1
  drained r w := by
    have := (d.bounds r).1
    change _ ↔ _ ∧ n + w.val + 1 < d.step r + 1
    simp only [List.not_mem_nil,false_iff]
    omega
  queued r w := by
    have := (d.bounds r).1
    simp only [List.mem_filter,List.mem_reverse,List.mem_finRange,true_and,decide_eq_true_eq]
    change _ ↔ _ ∧ (d.cell w = d.cell r ∧ d.step w + 1 < d.step r + 1) ∧
      d.step r + 1 ≤ n + w.val + 1
    exact ⟨fun h => ⟨rfl,⟨h.1,by omega⟩,by omega⟩,fun h => ⟨h.2.1.1,by omega⟩⟩
  chronological r := by
    simp only [List.append_nil]
    apply List.Pairwise.sublist List.filter_sublist
    rw [List.pairwise_reverse,List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.getElem_finRange,Fin.val_cast]
    omega
  tag _ _ h := by cases h.1
  result _ _ h := by cases h.1

theorem arm : ArmV8Consistent d.graph := by
  have tso := d.replay.consistent
  refine ⟨tso.wf,tso.internal,acyclic_of_rank (fun i => i.val) ?_,tso.atomic⟩
  intro i j e
  rcases e with ((obs | dep) | atom) | ord
  · rcases obs with (⟨⟨_,rf⟩,_⟩ | ⟨⟨_,_,rf,_⟩,_⟩) | ⟨⟨c,co⟩,diff⟩
    · cases rf.1.1
    · cases rf.1.1
    · exact False.elim (diff (((d.writes _ _).mp co.1).symm.trans ((d.writes _ _).mp co.2.1)))
  · simp [ImmExec.dob,Rel.compAt,graph,Rel.empty] at dep
  · simp [ImmExec.aob,ImmExec.Wex,Rel.compAt,graph,Rel.empty] at atom
  · exact d.order i j (Nat.lt_of_succ_lt_succ ord.1.2)

theorem compiled : Arm.Compiled d.graph := by
  refine ⟨?_,fun _ _ _ h => False.elim h,?_,fun _ _ _ h => False.elim h,
    fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩
  · intro i j co
    left
    intro c h
    exact (d.writes _ _).mpr (((d.writes _ _).mp h).trans co.2)
  · rintro _ _ ⟨_,h⟩
    exact False.elim h

def batch (k : Nat) :=
  (List.finRange count).reverse.filter fun i => decide (d.step i = k)

def log : Nat → List (Fin count)
  | 0 => []
  | k+1 => d.batch k ++ log k

theorem mem_log (k i) : i ∈ d.log k ↔ d.step i < k := by
  induction k with
  | zero => simp [log]
  | succ k ih =>
    simp only [log,List.mem_append,ih,batch,List.mem_filter,List.mem_reverse,
      List.mem_finRange,true_and,decide_eq_true_eq]
    omega

theorem ordered (k) : (d.log k).Pairwise (fun i j => d.replay.time j < d.replay.time i) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [log,List.pairwise_append]
    refine ⟨?_,ih,?_⟩
    · apply List.Pairwise.sublist List.filter_sublist
      rw [List.pairwise_reverse,List.pairwise_iff_getElem]
      intro i j hi hj lt
      simp only [List.getElem_finRange,Fin.val_cast,replay]
      omega
    · intro i hi j hj
      have cur : d.step i = k := of_decide_eq_true (List.mem_filter.mp hi).2
      have lt := d.order j i (by rw [cur]; exact (d.mem_log k j).mp hj)
      change n + j.val + 1 < n + i.val + 1
      omega

private theorem packet_effect (i) (a : UInt64) (before : UInt64 → UInt8) :
    (TsoMachine.overlay before (d.packet i) a).toBitVec =
      if d.cell i = a.toNat then mem (d.step i + 1) a.toBitVec else (before a).toBitVec := by
  have lt := (d.bounds i).2
  by_cases eq : d.cell i = a.toNat
  · have addr : (d.cell i).toUInt64 = a := by rw [eq]; simp
    have bv : BitVec.ofNat 64 (d.cell i) = a.toBitVec := by
      rw [eq]; exact (BitVec.ofNat_toNat 64 a.toBitVec).trans (BitVec.setWidth_eq _)
    simp [TsoMachine.overlay,packet,addr,d.value,bv,ite_eq_left eq]
  · have miss : 1 ≤ (a - (d.cell i).toUInt64).toNat := by
      have := a.toNat_lt
      rw [UInt64.toNat_sub,Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt lt]
      omega
    rw [ite_eq_right eq,TsoMachine.overlay,packet]
    rw [Array.getElem?_eq_none (by simpa using miss)]
    rfl

private theorem batch_effect (k : Nat) (a : UInt64) (before : UInt64 → UInt8)
    (l : List (Fin count)) (same : ∀ i ∈ l, d.step i = k)
    (complete : (before a).toBitVec ≠ mem (k+1) a.toBitVec → ∃ i ∈ l, d.cell i = a.toNat) :
    (TsoMachine.replay d.packet l before a).toBitVec = mem (k+1) a.toBitVec := by
  induction l with
  | nil =>
    exact Classical.byContradiction fun ne => by simpa using complete ne
  | cons i l ih =>
    have unroll : TsoMachine.replay d.packet (i :: l) before =
        TsoMachine.overlay (TsoMachine.replay d.packet l before) (d.packet i) := by
      simp [TsoMachine.replay,List.foldl_append]
    rw [unroll,d.packet_effect,same i (by simp)]
    split
    · rfl
    next ne =>
      apply ih (fun j h => same j (List.mem_cons_of_mem _ h))
      intro diff
      obtain ⟨j,hj,hit⟩ := complete diff
      rcases List.mem_cons.mp hj with rfl|h
      · exact False.elim (ne hit)
      · exact ⟨_,h,hit⟩

/-- Replaying the chronological packets for any prefix reconstructs the
    entire memory snapshot. This also checks bytes that no load observes. -/
theorem reconstruct (k : Nat) (hk : k ≤ n) (a : UInt64) :
    (TsoMachine.replay d.replay.pack (d.log k) d.replay.init a).toBitVec =
      mem k a.toBitVec := by
  induction k with
  | zero =>
    change BitVec.ofNat 8 (mem 0 a.toBitVec).toNat = _
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  | succ k ih =>
    have splitLog : TsoMachine.replay d.replay.pack (d.log (k+1)) d.replay.init =
        TsoMachine.replay d.packet (d.batch k)
          (TsoMachine.replay d.replay.pack (d.log k) d.replay.init) := by
      simp [log,TsoMachine.replay,List.foldl_append,replay]
    rw [splitLog]
    apply d.batch_effect
    · exact fun i hit => of_decide_eq_true (List.mem_filter.mp hit).2
    · intro diff
      rw [ih (by omega)] at diff
      obtain ⟨i,step,addr⟩ := d.cover k hk a.toBitVec diff
      exact ⟨i,by simp [batch,step],addr⟩

end Changes

theorem projection (mem : Nat → ReadByte) (n : Nat) :
    ∃ events, ∃ g : ImmExec (Fin events), Projection g n mem ∧ Nonempty (TsoMachine.Replay g) ∧
      ArmV8Consistent g ∧ Arm.Compiled g ∧
      ∀ c i, g.Write c i → 0 < g.sn i ∧
        mem (g.sn i - 1) (BitVec.ofNat 64 c) ≠ mem (g.sn i) (BitVec.ofNat 64 c) := by
  obtain ⟨_,⟨d⟩⟩ := enumerate mem n
  refine ⟨_,d.graph,d.project,⟨d.replay⟩,d.arm,d.compiled,?_⟩
  intro c i w
  rw [(d.writes _ _).mp w]
  exact ⟨Nat.succ_pos _,d.changed i⟩

end ByteTrace

namespace Recorded
variable {m : Ir.SinterModule} {count n : Nat} {mem : Nat → ReadByte}

/-- A native access log can supply a single graph including reads and
    fences. A byte with no store at the current issue must be unchanged.
    Initialization is allowed at issue zero. -/
structure Accesses (g : ImmExec (Fin count)) (mem : Nat → ReadByte) (n : Nat) : Prop where
  store : ∀ c i, g.Write c i → c < 2^64 ∧ g.sn i ≤ n ∧
    mem (g.sn i) (BitVec.ofNat 64 c) = ((g.ev i).byte c).toBitVec
  load : ∀ c i, g.Read c i → c < 2^64 ∧ 0 < g.sn i ∧ g.sn i ≤ n ∧
    mem (g.sn i-1) (BitVec.ofNat 64 c) = ((g.ev i).byte c).toBitVec
  stable : ∀ k < n, ∀ a, (∀ i, g.sn i = k+1 → ¬ g.Write a.toNat i) → mem k a = mem (k+1) a

theorem Accesses.project {g : ImmExec (Fin count)} (h : Accesses g mem n) :
    Projection g n mem := by
  refine ⟨?_,?_,?_⟩
  · intro k hk a diff
    have occurs : ∃ i, g.sn i = k+1 ∧ g.Write a.toNat i := by
      apply Classical.byContradiction
      intro no
      exact diff (h.stable k hk a fun i hi w => no ⟨i,hi,w⟩)
    obtain ⟨i,e,w⟩ := occurs
    refine ⟨i,w,e,?_⟩
    rw [← (h.store _ i w).2.2,e,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · intro c i w
    obtain ⟨range,time,value⟩ := h.store c i w
    exact ⟨time,range,value.symm⟩
  · intro c i r
    obtain ⟨range,pos,time,value⟩ := h.load c i r
    exact ⟨pos,time,range,value.symm⟩

variable (x : SsaConcurrentExec m (Fin count)) (ctx : Nat → Selection.Context)

theorem x86 (h : Accesses x.g mem n) (log : TsoMachine.Replay x.g (Selection.X.barrier x ctx)) :
    Projection x.g n mem ∧ Nonempty (TsoMachine.Replay x.g) ∧ ImmConsistent x.g :=
  ⟨h.project,⟨log.project (Selection.X.covers x ctx)⟩,x64_atomic_slots_refine_imm x ctx log⟩

theorem arm64 (h : Accesses x.g mem n) (log : Selection.A.History x ctx) :
    Projection x.g n mem ∧ ArmV8Consistent x.g ∧ Arm.Compiled x.g ∧ ImmCore x.g :=
  ⟨h.project,Selection.A.history x ctx log,Selection.A.compiled x ctx log,
    arm64_atomic_slots_refine_immCore x ctx log⟩

end Recorded
end Sinter.Assurance
