/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Towers.CompilerStack
import Sinter.Vat.Teleport
import Trjitt.Backend.X64Machine

/-!
# Observation, live OSR and guard failure

Following François-René Rideau's *Towers*, switch implementations by
observing one and realizing the same prefix in the next. The Sinter
adapter uses the v2 packet functions from Teleport. A packet carries the
single-arena driver continuation. The renderer is external to that vat.
Frame effects use list append, including the ordinal and both input words.

The ISA boundary is a driver slot, with certified native calls between
boundaries. A restored ObservePt continuation points *past* the marker.
A repeated observation of an idle driver uses the same saved cut.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace Sinter.Towers
open Trjitt.SkewSpan Sinter.Ir Sinter.Vat Sinter.Backend

abbrev X64Comp (o : ZellicX86.Oracle) := NativeMachine (.x64 o)
abbrev ArmComp := NativeMachine .arm

/-- At a transfer, settle the SSA continuation as well as the physical
bank. No speculative input is permitted on this interface. -/
def exactPass (a : ISA) : Pass ssaStage (nativeStage a) :=
  ⟨native_emits a, 0, Nat.zero_le _⟩
abbrev implementation (a : ISA) := (exactPass a).span
def I_x64 (o : ZellicX86.Oracle) : Skew SinterSSA (X64Comp o) := implementation (.x64 o)
def I_arm : Skew SinterSSA ArmComp := implementation .arm

theorem isa_laws (a : ISA) (k : Nat) :
    (implementation a).Observes (nativeStage a).within ∧
    (implementation a).Realizes ssaStage.within ∧
    (implementation a).Agrees ∧
    (implementation a).BoundedLive (ssaStage.frames k) ((nativeStage a).frames k) :=
  ⟨(exactPass a).observes, (exactPass a).realizes_cut rfl, (exactPass a).split.agrees,
    (exactPass a).live k⟩

#trjitt_verify_axioms isa_laws

namespace Teleport

def essence (src : ISA) (v : MicroVat) (n : Nat) :=
  let b := loadBank src (loopState n 0)
  captureEssence v.vatId v.schemaEpoch v.livePinsMask 100
    (readBank src b) (cutMap src) b.gpr b.spill

def serializeVat (src : ISA) (v : MicroVat) (n : Nat) : ByteArray :=
  serializeEssence (essence src v n)

/-- Reject before installing registers. The decoder alone does not
compare the sender's epoch with the expected local one. The frame
number is checked against the length of the restored observation log. -/
def deserializeVat (dst : ISA) (v : MicroVat) (n : Nat) (pkt : ByteArray) : Option Bank := do
  let e ← deserializeEssence pkt
  guard (e.schemaEpoch = v.schemaEpoch ∧ e.vatId = v.vatId ∧ e.obsId = 100 ∧
    e.livePinsMask = v.livePinsMask)
  let s ← resumeTeleportPacket pkt
  guard (s.snaps.length = n+1)
  return loadBank dst s

def Fits (n : Nat) : Prop :=
  64 + 8 * (2 + 3 + 3 + (continuationWords (loopState n 0)).size) +
    sampleArena0.bytes.size < essenceMaxBytes

theorem history (n : Nat) : (seed n).2.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seed, ih]

theorem captured (a : ISA) (v : MicroVat) (n : Nat) :
    essence a v n =
      { vatId := v.vatId, obsId := 100, funcId := 0, blkId := 0, resumePc := 1
        schemaEpoch := v.schemaEpoch, livePinsMask := v.livePinsMask
        regs := (loopState n 0).regs, regsHi := (loopState n 0).regsHi
        continuation := continuationWords (loopState n 0)
        arena0Meta := (sampleArena0.basePtr,sampleArena0.maskPow2Minus1,sampleArena0.byteLen)
        arena0Bytes := sampleArena0.bytes } := by
  simp only [essence, bank_exact]
  cases a <;> rfl

theorem codec (a : ISA) (v : MicroVat) (n : Nat) (h : Fits n) :
    deserializeEssence (serializeVat a v n) = some (essence a v n) := by
  apply deserializeEssence_serializeEssence
  rw [captured]
  exact (Bool.and_eq_true _ _).mpr ⟨rfl, decide_eq_true h⟩

/-- Packet-only restoration. No external frame, register or snapshot
override. The extra history entry is precisely the one actual SSA step. -/
theorem resume (a : ISA) (v : MicroVat) (n : Nat) (h : Fits n) :
    resumeTeleportPacket (serializeVat a v n) = some (loopState (n+1) 2) := by
  have small : (continuationWords (loopState n 0)).size < 204800 := by
    unfold Fits essenceMaxBytes at h
    omega
  simp only [resumeTeleportPacket, codec a v n h, captured]
  let restore : Array UInt64 × List CallFrame × List ObserveSnap → ExecState :=
    fun (here, frames, snaps) =>
      { loopState n 0 with pc := 1, frames, snaps := snaps ++ [(⟨100,0,0,0,here⟩ : ObserveSnap)] }
  have lifted := congrArg (Option.map restore) (continuation_roundtrip (loopState n 0) small)
  refine Eq.trans ?_ (Eq.trans lifted ?_)
  · simp only [Option.bind]
    apply congrArg (fun f => Option.map f _)
    funext t
    rcases t with ⟨here, frames, snaps⟩
    simp [restore, loopState]
  · rfl

/-- The physical target of the first dispatch after realizing cut n. -/
def entry (a : ISA) (n : Nat) : Bank :=
  loadBank a (afterObserve (readBank a ((nativeStage a).config ((nativeStage a).cut n))) 100)

theorem entry_exact (a : ISA) (n : Nat) :
    entry a n = (nativeStage a).state (n+1) 2 := by
  change loadBank a (afterObserve (readBank a (loadBank a (loopState n 0))) 100) = _
  rw [bank_exact, (driver_cut n).2.2]
  rfl

theorem install (a b : ISA) (v : MicroVat) (n : Nat) (h : Fits n) :
    deserializeVat b v n (serializeVat a v n) = some (entry b n) := by
  rw [entry_exact]
  simp [guard, deserializeVat, codec a v n h, resume a v n h, captured, loopState, history,
    nativeStage]

/-- #tooth An entirely valid v2 packet at the wrong epoch still decodes.
Only the validated receiver refuses it. -/
theorem tooth_unvalidated_epoch (a b : ISA) (v w : MicroVat) (n : Nat) (h : Fits n)
    (stale : v.schemaEpoch ≠ w.schemaEpoch) :
    deserializeEssence (serializeVat a v n) = some (essence a v n) ∧
    deserializeVat b w n (serializeVat a v n) = none := by
  refine ⟨codec _ _ _ h, ?_⟩
  simp [guard, deserializeVat, codec a v n h, captured, stale]

theorem tooth_replay (a b : ISA) (v : MicroVat) (n : Nat) (h : Fits n) :
    deserializeVat b v (n+1) (serializeVat a v n) = none := by
  simp [guard, deserializeVat, codec a v n h, resume a v n h, captured, loopState, history]

#trjitt_verify_axioms history
#trjitt_verify_axioms captured
#trjitt_verify_axioms codec
#trjitt_verify_axioms resume
#trjitt_verify_axioms entry_exact
#trjitt_verify_axioms install
#trjitt_verify_axioms tooth_unvalidated_epoch
#trjitt_verify_axioms tooth_replay
end Teleport

open Teleport

/-- A prefix may end between any two driver slots. -/
abbrev LegRun (a : ISA) (i : Nat) (p : (nativeStage a).Pos) :=
  (NativeMachine a).Run ((nativeStage a).cut i) p

def leg (a : ISA) {i : Nat} {p} (f : LegRun a i p) :
    SinterSSA.Run (ssaStage.cut i) (ssaStage.cut p.n) :=
  (exactPass a).split.read i p.n ((NativeMachine a).seq f ((nativeStage a).flush p))

theorem leg_effect (a : ISA) {i : Nat} {p} (f : LegRun a i p) :
    ssaStage.io.of (leg a f) = (nativeStage a).io.of f :=
  List.append_nil f.val

/-- The continuation machine starts *after* the saved marker. If
there is a first request it uses the installed bank directly, publishes
once and pays exactly the two remaining driver slots. Later requests
use the ordinary path relation. An empty suffix keeps the bank cached. -/
inductive FromPacket (b : ISA) (regs : Bank) (n : Nat) : Nat → List Frame → Prop
  | parked : FromPacket b regs n n []
  | first {e es j} (serial : e.serial = n)
      (exec : machineBody b e) (paint : Draw e)
      (next : (nativeStage b).SilentSteps 2 regs ((nativeStage b).state (n+1) 0))
      (rest : (nativeStage b).Path (n+1) j es) :
      FromPacket b regs n j (e :: es)

/-- No marker is re-executed on the receiver. The first command and
the remaining trace are the very ones in the destination prefix. -/
theorem from_packet (b : ISA) (n : Nat) {j xs} (h : (nativeStage b).Path n j xs) :
    FromPacket b (entry b n) n j xs := by
  cases h with
  | nil => exact .parked
  | cons he hs =>
    refine .first he.1 he.2.2.1 he.2.2.2.1 ?_ hs
    rw [entry_exact]
    exact .more ((nativeStage b).advance _ 1 (by exact Nat.le_refl _))
      (.more ((nativeStage b).advance _ 0 (by exact Nat.zero_lt_succ _)) (.done _))

#trjitt_verify_axioms from_packet

/-- Realizing the full history identifies a point of the target bridge.
Its prior run is evidence only. Execution starts with the suffix at that point. -/
structure Transfer (a b : ISA) (v : MicroVat) {i : Nat} {p} (f : LegRun a i p) : Prop where
  checked : checkObserveBounded driverFn maxSlackOps = true
  rolled : rollForwardToObserve maxSlackOps driver (readBank a ((nativeStage a).config p)) =
      some ((nativeStage a).cost ((nativeStage a).flush p),100,loopState p.n 0)
  slack : (nativeStage a).cost ((nativeStage a).flush p) ≤ (nativeStage a).width
  silent : (nativeStage a).quiet ((nativeStage a).flush p)
  installed : deserializeVat b v p.n (serializeVat a v p.n) = some (entry b p.n)
  continues : ∀ {q} (suffix : LegRun b p.n q),
    ∃ regs, deserializeVat b v p.n (serializeVat a v p.n) = some regs ∧
      FromPacket b regs p.n q.n suffix.val
  resumePC : readBank b (entry b p.n) = afterObserve (loopState p.n 0) 100
  realized : ∃ g : (implementation b).B.Run ((implementation b).observeAt i)
      ((implementation b).realizeAt p.n), (implementation b).up.run g = leg a f
  effects : ssaStage.io.of (leg a f) = (nativeStage a).io.of f

theorem transfer (a b : ISA) (v : MicroVat) {i : Nat} {p} (f : LegRun a i p)
    (fit : Fits p.n) : Transfer a b v f := by
  refine ⟨driver_checked.2, ?_, ((nativeStage a).flush_ok p).2, rfl, install a b v _ fit,
    fun {_} suffix => ⟨_,install a b v _ fit,from_packet _ _ suffix.property.1⟩,
    ?_, ⟨(exactPass b).realizeRun (leg a f).property.1, rfl⟩, leg_effect _ _⟩
  · rw [Stage.flush_cost]
    change rollForwardToObserve maxSlackOps driver
      (readBank a (loadBank a (loopState p.n p.left))) = _
    rw [bank_exact]
    exact driver_roll _ _ p.bound
  · rw [entry_exact, (driver_cut p.n).2.2]
    exact bank_exact b _ _

/-- One switch, either direction. Include a final observation even if the
destination itself was interrupted inside the next iteration. -/
theorem migrate_once (a b : ISA) (v : MicroVat) {i : Nat} {p q}
    (f : LegRun a i p) (g : LegRun b p.n q) (fit : Fits p.n) :
    Transfer a b v f ∧
    ∃ total : SinterSSA.Run (ssaStage.cut i) (ssaStage.cut q.n),
      total = SinterSSA.seq (leg a f) (leg b g) ∧
      ssaStage.io.of total = f.val ++ g.val ∧
      (nativeStage a).cost ((nativeStage a).flush p) +
        (nativeStage b).cost ((nativeStage b).flush q) ≤ 2+2 := by
  have t := transfer a b v f fit
  refine ⟨t,_,rfl,?_,Nat.add_le_add t.slack ((nativeStage b).flush_ok q).2⟩
  exact congr (congrArg (@List.append Frame) t.effects) (leg_effect b g)

/-- Two transfers and a final observation. Liveness is both a bound on
the shared run and a progress guarantee for every future target prefix. -/
theorem crossIsaMigrate_preserves_effects_and_liveness
    (o : ZellicX86.Oracle) (v : MicroVat) {i : Nat} {p q r}
    (f_x64 : LegRun (.x64 o) i p) (f_arm : LegRun .arm p.n q)
    (back : LegRun (.x64 o) q.n r) (hp : Fits p.n) (hq : Fits q.n) :
    Transfer (.x64 o) .arm v f_x64 ∧ Transfer .arm (.x64 o) v f_arm ∧
    ∃ g_total : SinterSSA.Run (ssaStage.cut i) (ssaStage.cut r.n),
      g_total = SinterSSA.seq (SinterSSA.seq (leg (.x64 o) f_x64) (leg .arm f_arm))
        (leg (.x64 o) back) ∧
      ssaStage.io.of g_total = f_x64.val ++ f_arm.val ++ back.val ∧
      iter nextSlot (3 * (ssaStage.io.of g_total).length) (loopState i 0) =
        some (loopState r.n 0) ∧
      (nativeStage (.x64 o)).cost ((nativeStage (.x64 o)).flush p) +
        (nativeStage .arm).cost ((nativeStage .arm).flush q) ≤ 2+2 ∧
      (nativeStage (.x64 o)).cost ((nativeStage (.x64 o)).flush p) +
        (nativeStage .arm).cost ((nativeStage .arm).flush q) +
        (nativeStage (.x64 o)).cost ((nativeStage (.x64 o)).flush r) ≤ 2+2+2 ∧
      (ssaStage.frames (f_x64.val.length + f_arm.val.length + back.val.length)).is g_total ∧
      ∀ k, (I_arm.BoundedLive (ssaStage.frames k) ((nativeStage .arm).frames k) ∧
        (I_x64 o).BoundedLive (ssaStage.frames k) ((nativeStage (.x64 o)).frames k)) := by
  obtain ⟨t,_,rfl,io,budget⟩ := migrate_once _ _ v f_x64 f_arm hp
  have u := transfer .arm (.x64 o) v f_arm hq
  have eq := congr (congrArg (@List.append Frame) io) (leg_effect (.x64 o) back)
  refine ⟨t,u,_,rfl,eq,ssa_execution _,budget,Nat.add_le_add budget ((nativeStage (.x64 o)).flush_ok r).2,
    ?_,fun k => ⟨(exactPass .arm).live k,(exactPass (.x64 o)).live k⟩⟩
  change _ ≤ ((ssaStage.io.of (SinterSSA.seq (leg (.x64 o) f_x64) (leg .arm f_arm))) ++
    ssaStage.io.of (leg (.x64 o) back)).length
  rw [io,leg_effect,List.length_append,List.length_append]
  exact Nat.le_refl _

#trjitt_verify_axioms leg_effect
#trjitt_verify_axioms transfer
#trjitt_verify_axioms migrate_once
#trjitt_verify_axioms crossIsaMigrate_preserves_effects_and_liveness

/-- The first slot after publication. Both driver instructions remain. -/
def publish (a : ISA) (n : Nat) (x y : UInt64) :
    LegRun a n ((nativeStage a).busy (n+1)) :=
  ⟨[frame n x y], .cons ((native_emits _ _ _).mpr (ssa_frame _ _ _)) (.nil _),
    fun h => False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) h)⟩

theorem two_packets_fit : Fits 1 ∧ Fits 2 := by
  unfold Fits
  constructor <;> decide +kernel

/-- Two nonempty native prefixes interrupted with work outstanding, two
v2 restorations and a third publication after returning to x86-64. -/
theorem round_trip (o : ZellicX86.Oracle) :
    Transfer (.x64 o) .arm sampleMicroVat (publish (.x64 o) 0 2 255) ∧
    Transfer .arm (.x64 o) sampleMicroVat (publish .arm 1 3 255) ∧
    ∃ g : SinterSSA.Run (ssaStage.cut 0) (ssaStage.cut 3),
      ssaStage.io.of g = [frame 0 2 255,frame 1 3 255,frame 2 4 255] ∧
      (ssaStage.frames 3).is g := by
  obtain ⟨a,b,g,_,io,_,_,_,live,_⟩ :=
    crossIsaMigrate_preserves_effects_and_liveness o sampleMicroVat
      (publish (.x64 o) 0 2 255) (publish .arm 1 3 255) (publish (.x64 o) 2 4 255)
      two_packets_fit.1 two_packets_fit.2
  exact ⟨a,b,g,io,live⟩

section InFlight
open Sinter.Cert Sinter.Cert.Scalar

/-- An interrupt inside a call first finishes the machine suffix using
the original oracle cursor. The frame published at return belongs to
the outgoing leg. Its two remaining driver slots are silent. -/
theorem interrupt_x64 (o : ZellicX86.Oracle) (v : MicroVat) (i : Nat)
    (x y : UInt64) (d : Nat) (h : d ≤ 13) (fit : Fits (i+1)) :
    ∃ s t final,
      runX64Steps baseProfile o d (x64Entry xCode x y) 0 = some (s,t) ∧
      runX64Steps baseProfile o (13-d) s t = some (final,2) ∧
      final.cpu.gpr.rax = (frame i x y).word.toBitVec ∧
      Transfer (.x64 o) .arm v (publish (.x64 o) i x y) ∧
      13-d + (nativeStage (.x64 o)).cost
        ((nativeStage (.x64 o)).flush ((nativeStage (.x64 o)).busy (i+1))) ≤ 13+2 := by
  obtain ⟨final,full,word,_⟩ := native_x64_straightline_alu_simulates o x y _ (eval_alu x y)
  have cut := runX64Steps_add baseProfile o d (13-d) (x64Entry xCode x y) 0
  rw [Nat.add_sub_cancel' h,full] at cut
  cases hs : runX64Steps baseProfile o d (x64Entry xCode x y) 0 with
  | none => rw [hs] at cut; contradiction
  | some st =>
    obtain ⟨s,t⟩ := st
    rw [hs] at cut
    refine ⟨s,t,final,rfl,cut.symm,word,transfer _ _ _ _ fit,?_⟩
    rw [Stage.flush_cost]
    exact Nat.add_le_add (Nat.sub_le _ _) (Nat.le_refl _)

/-- The reverse direction has a different instruction budget. -/
theorem interrupt_arm (o : ZellicX86.Oracle) (v : MicroVat) (i : Nat)
    (x y : UInt64) (d : Nat) (h : d ≤ 24) (fit : Fits (i+1)) :
    let final := runArm64Steps (24-d) (runArm64Steps d (armEntry aCode x y))
    read_err final = .None ∧ read_gpr 64 0 final = (frame i x y).word.toBitVec ∧
    Transfer .arm (.x64 o) v (publish .arm i x y) ∧
    24-d + (nativeStage .arm).cost
      ((nativeStage .arm).flush ((nativeStage .arm).busy (i+1))) ≤ 24+2 := by
  dsimp only
  rw [← runArm64Steps_add,Nat.add_sub_cancel' h,Stage.flush_cost]
  have run := native_arm64_straightline_alu_simulates x y _ (eval_alu x y)
  exact ⟨run.1,run.2.1,transfer _ _ _ _ fit,Nat.add_le_add (Nat.sub_le _ _) (Nat.le_refl _)⟩

/-- An inhabited physical environment, two distinct live maps, and a
nonempty three-leg run. The general theorem allows every oracle. -/
theorem concrete_round_trip :
    ∃ o : ZellicX86.Oracle, cutMap (.x64 o) ≠ cutMap .arm ∧
      Transfer (.x64 o) .arm sampleMicroVat (publish (.x64 o) 0 2 255) ∧
      Transfer .arm (.x64 o) sampleMicroVat (publish .arm 1 3 255) ∧
      ∃ g : SinterSSA.Run (ssaStage.cut 0) (ssaStage.cut 3),
        (ssaStage.io.of g).map Frame.word = [24,25,26] ∧ (ssaStage.frames 3).is g := by
  let o := Trjitt.Backend.X64Machine.mkQuietOracle false
  obtain ⟨t,u,g,h,k⟩ := round_trip o
  refine ⟨o,?_,t,u,g,?_,k⟩
  · unfold o
    decide +kernel
  · rw [h]
    rfl

#trjitt_verify_axioms interrupt_x64
#trjitt_verify_axioms interrupt_arm
#trjitt_verify_axioms concrete_round_trip
end InFlight

/-- #tooth A valid packet with epoch 1 must fail at a receiver on epoch 2. -/
theorem tooth_epoch_example :
    deserializeVat .arm {sampleMicroVat with schemaEpoch := 2} 1
      (serializeVat .arm sampleMicroVat 1) = none :=
  (tooth_unvalidated_epoch _ _ _ _ _ two_packets_fit.1 (by decide)).2

/-- #tooth A second copy or a missing copy changes the length. These
are impossible traces for *any* run with the same SSA endpoints. -/
theorem tooth_duplicate_or_lost {i j : Nat}
    (g : SinterSSA.Run (ssaStage.cut i) (ssaStage.cut j)) (e : Frame)
    (xs ys : List Frame) (h : ssaStage.io.of g = xs ++ [e] ++ ys)
    (bad : SinterSSA.Run (ssaStage.cut i) (ssaStage.cut j)) :
    ssaStage.io.of bad ≠ xs ++ [e,e] ++ ys ∧ ssaStage.io.of bad ≠ xs ++ ys := by
  have len : i + (ssaStage.io.of g).length = j := g.property.1.count
  have other : i + (ssaStage.io.of bad).length = j := bad.property.1.count
  rw [h] at len
  constructor <;> intro he <;> rw [he] at other <;>
    simp only [List.length_append, List.length_cons, List.length_nil] at len other <;> omega

#trjitt_verify_axioms two_packets_fit
#trjitt_verify_axioms round_trip
#trjitt_verify_axioms tooth_epoch_example
#trjitt_verify_axioms tooth_duplicate_or_lost

/-! ## A partial unboxed trace and its SSA fallback -/
namespace Deopt

def trace : CompiledSlotTrace := ⟨9,true,1,100⟩

/-- The host leases pin zero to the compiled loop for the first `limit`
frames. After expiry only the interpreter may dispatch. -/
def pins (limit n : Nat) : UInt64 := if n < limit then 1 else 0

def fast (a : ISA) (limit : Nat) : Stage :=
  { nativeStage a with
    dispatch := fun b e c =>
      evalSlotBitset trace (pins limit e.serial) = .usable ∧ (nativeStage a).dispatch b e c }

theorem fast_emits (a : ISA) (limit n : Nat) (e : Frame) :
    (fast a limit).Emits n e ↔ n < limit ∧ ssaStage.Emits n e := by
  rw [← native_emits a]
  change (e.serial = n ∧ evalSlotBitset trace (pins limit e.serial) = .usable ∧ _) ↔
    n < limit ∧ e.serial = n ∧ _
  by_cases h : e.serial = n
  · rw [h]
    by_cases lt : n < limit
    · simp only [pins, lt, ↓reduceIte, show evalSlotBitset trace 1 = .usable from rfl, true_and]
      exact Iff.rfl
    · simp only [pins, lt, ↓reduceIte, show evalSlotBitset trace 0 = .blocked 1 from rfl,
        reduceCtorEq, false_and, true_and]
  · simp [h]

def project (a : ISA) (limit : Nat) {p q : (fast a limit).Pos}
    (f : (fast a limit).comp.Run p q) : SinterSSA.Run (ssaStage.cut p.n) (ssaStage.cut q.n) :=
  ⟨f.val,f.property.1.map (fun n e he => ((fast_emits a limit n e).mp he).2),fun _ => Nat.le_refl _⟩

def FastImpl (a : ISA) (limit : Nat) : Skew SinterSSA (fast a limit).comp where
  B := (fast a limit).comp
  up := ⟨fun p => ssaStage.cut p.n,project a limit,fun _ => rfl,fun _ _ => rfl⟩
  down := ⟨id,id,fun _ => rfl,fun _ _ => rfl⟩
  RealizePt := Nat
  ObservePt := Nat
  realizeAt := (fast a limit).cut
  observeAt := (fast a limit).cut

def fallback : Pass ssaStage ssaStage :=
  ⟨fun _ _ => Iff.rfl,0,Nat.zero_le _⟩
abbrev BaseImpl := fallback.span

variable (a : ISA) (limit : Nat)

def fastSplit : (FastImpl a limit).SplitInterprets where
  lift _ _ f := ⟨f,rfl⟩
  agrees _ _ e := congrArg (project a limit) e

theorem fastObserves :
    (FastImpl a limit).ObservesWithin (fast a limit).quiet (fast a limit).cost :=
  ⟨2, fun _ z f => ⟨z.n, Stage.join f ((fast a limit).flush z), (fast a limit).flush z,
    (fast a limit).flush_ok z, rfl⟩⟩

theorem fastLive (k : Nat) :
    (FastImpl a limit).BoundedLive (ssaStage.frames k) ((fast a limit).frames k) :=
  fun _ z f hf => ⟨z,f,(fast a limit).comp.stay z,((fast a limit).comp.seq_stay f).symm,hf⟩

/-- A guard can also fail early when a dependency moves. A crossing
carries the nonzero dead mask and the scheduler's deopt request. -/
inductive Edge (limit : Nat) where
  | handover (n : Nat) (dead : UInt64)
      (blocked : evalSlotBitset trace (invalidatePinAndScheduleOsr 0 (pins limit n) [trace]).1 =
        .blocked dead)
      (miss : dead ≠ 0)
      (scheduled : (trace.traceId,100) ∈
        (invalidatePinAndScheduleOsr 0 (pins limit n) [trace]).2)

def Edge.index : Edge limit → Nat
  | .handover n .. => n

def missAt (n : Nat) : Edge limit :=
  .handover n 1
    (by unfold pins; split <;> rfl)
    (by decide)
    (by unfold pins; split <;> exact List.mem_cons_self)

def handover : Handover (FastImpl a limit) BaseImpl where
  Cross := Edge limit
  src := Edge.index limit
  dst := Edge.index limit
  bridge c := SinterSSA.stay (ssaStage.cut (Edge.index limit c))

abbrev whole := Skew.stitchSkew (FastImpl a limit) BaseImpl (handover a limit)

def wholeSplit : (whole a limit).SplitInterprets :=
  Skew.stitchSkew_splitInterprets (handover a limit) (fastSplit a limit) fallback.split

theorem wholeObservesWithin :
    (whole a limit).ObservesWithin
      (stitchTest (fast a limit).quiet ssaStage.quiet (fun _ => False))
      (stitchCost (fast a limit).cost ssaStage.cost (fun _ => 1)) :=
  Skew.stitchSkew_observesWithin (handover a limit) (fastSplit a limit).lift
    (fastObserves a limit) fallback.observesWithin

theorem wholeRealizes : (whole a limit).Realizes ssaStage.within := by
  apply Skew.stitchSkew_realizes_of_partial (handover a limit) _ (fallback.realizes_cut rfl)
  intro o z f
  right
  let k := ssaStage.flush z
  let g := SinterSSA.seq f k
  refine ⟨missAt limit o,rfl,z.n,g,k,ssaStage.flush_ok z,?_⟩
  exact SinterSSA.stay_seq g

theorem wholeLive (k : Nat) :
    (whole a limit).BoundedLive (ssaStage.frames k)
      (stitchProgress (fast a limit).comp SinterSSA
        (fun c : Edge limit => (fast a limit).cut (Edge.index limit c))
        (fun c => ssaStage.cut (Edge.index limit c))
        ((fast a limit).frames k) (ssaStage.frames k)) :=
  Skew.stitchSkew_boundedLive (handover a limit) (fastSplit a limit).lift
    (fastLive a limit k) (fallback.live k)

/-- A miss while the loop is in flight can always be served. The
handover edge enters the interpreter at the same cut with no effect. -/
theorem flush_to_handover {i : Nat} {z}
    (f : (fast a limit).comp.Run ((fast a limit).cut i) z) :
    ∃ c : Edge limit, ∃ k : (fast a limit).comp.Run z
        ((fast a limit).cut (Edge.index limit c)),
      (fast a limit).cost k ≤ 2 ∧
      (fast a limit).io.of ((fast a limit).comp.seq f k) = f.val ∧
      ssaStage.io.of ((handover a limit).bridge c) = [] ∧
      readBank a ((fast a limit).state (Edge.index limit c) 0) =
        ssaStage.state (Edge.index limit c) 0 := by
  exact ⟨missAt limit z.n,(fast a limit).flush z,((fast a limit).flush_ok z).2,
    List.append_nil _,rfl,bank_exact a _ _⟩

#trjitt_verify_axioms flush_to_handover

theorem wholeEffects (i j : Nat) (c : Edge limit)
    (f : (fast a limit).comp.Run ((fast a limit).cut i)
      ((fast a limit).cut (Edge.index limit c)))
    (g : SinterSSA.Run (ssaStage.cut (Edge.index limit c)) (ssaStage.cut j)) :
    ssaStage.io.of ((wholeSplit a limit).read (.inl i) (.inr j) (CrossRun.mk c f g)) =
      f.val ++ g.val :=
  Skew.stitchSkew_effect_conservation_sound (handover a limit) ssaStage.io
    (fastSplit a limit) fallback.split (fun _ => rfl) i j c f g

#trjitt_verify_axioms fast_emits
#trjitt_verify_axioms fastSplit
#trjitt_verify_axioms fastObserves
#trjitt_verify_axioms fastLive
#trjitt_verify_axioms missAt
#trjitt_verify_axioms wholeSplit
#trjitt_verify_axioms wholeObservesWithin
#trjitt_verify_axioms wholeRealizes
#trjitt_verify_axioms wholeLive
#trjitt_verify_axioms wholeEffects

/-- A usable lease permits one unboxed call. The next call is rejected
by the same guard, even though it remains legal in the SSA interpreter. -/
def hot : (fast a 1).comp.Run ((fast a 1).cut 0) ((fast a 1).cut 1) :=
  ⟨[frame 0 2 255], .cons ((fast_emits _ _ _ _).mpr ⟨Nat.zero_lt_one,ssa_frame _ _ _⟩) (.nil _),
    fun _ => Nat.le_refl _⟩

def cold : SinterSSA.Run (ssaStage.cut 1) (ssaStage.cut 2) :=
  ⟨[frame 1 3 255], .cons (ssa_frame _ _ _) (.nil _),fun _ => Nat.le_refl _⟩

theorem tooth_expired :
    ¬ (FastImpl a 1).Realizes ssaStage.within := by
  intro h
  obtain ⟨r,g,k,_,_⟩ := h (1 : Nat) cold
  have later := k.property.1.count
  change 2 + k.val.length = r at later
  have stopped : ∀ {j es}, (fast a 1).Path 1 j es → j = 1 := by
    intro j es path
    cases path with
    | nil => rfl
    | cons he _ => exact False.elim ((Nat.lt_irrefl 1) ((fast_emits _ _ _ _).mp he).1)
  have eq : r = (1 : Nat) := stopped g.property.1
  have : 2 + k.val.length = 1 := later.trans eq
  omega

theorem switched :
    ssaStage.io.of ((wholeSplit a 1).read (.inl (0 : Nat)) (.inr (2 : Nat))
      (CrossRun.mk (missAt 1 1) (hot a) cold)) =
      [frame 0 2 255,frame 1 3 255] :=
  wholeEffects a 1 0 2 (missAt 1 1) (hot a) cold

/-- #tooth Charging the last fast effect a second time changes the trace. -/
theorem tooth_repeated_fast :
    ssaStage.io.of ((wholeSplit a 1).read (.inl (0 : Nat)) (.inr (2 : Nat))
      (CrossRun.mk (missAt 1 1) (hot a) cold)) ≠
      [frame 0 2 255,frame 0 2 255,frame 1 3 255] := by
  rw [switched]
  intro h
  have : 2 = 3 := congrArg List.length h
  contradiction

#trjitt_verify_axioms hot
#trjitt_verify_axioms cold
#trjitt_verify_axioms tooth_expired
#trjitt_verify_axioms switched
#trjitt_verify_axioms tooth_repeated_fast
end Deopt
end Sinter.Towers
