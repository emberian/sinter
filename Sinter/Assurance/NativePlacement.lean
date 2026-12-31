/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations
import Sinter.Assurance.X64Examples

/-! Native entry requires agreement on overlaps between the loaded image and
    arena payloads. Isolation alone only constrains pairs of arenas. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace Sinter.Assurance.Placement
open Sinter.Ir Sinter.Cert Sinter.Backend

theorem agree {mem : ReadByte} {origin : Nat} {img : ByteArray} {vs : Arenas}
    (image : ImageAt mem origin img) (data : Contents mem vs)
    {i j k : Nat} {v : ArenaView} {x y : UInt8}
    (view : vs[i]? = some v) (text : img[j]? = some x) (byte : v.bytes[k]? = some y)
    (same : origin + j = v.basePtr.toNat + k) : x = y := by
  have eq := image j x text
  rw [same,data i v view k y byte] at eq
  exact UInt8.eq_of_toBitVec_eq eq.symm

def overlay (base : Nat) : ArenaView :=
  ⟨base.toUInt64, 15, 16, ⟨Array.replicate 32 255⟩⟩

theorem isolated {base : Nat} (room : base + 32 ≤ 2^64) :
    LogicalRelation.Isolated #[overlay base] := by
  intro i v h
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  have hi : i = 0 := by simpa using lt
  subst i
  refine ⟨by change (overlay 0).wf = true; decide +kernel,?_,?_⟩
  · change base.toUInt64.toNat + 32 ≤ 2^64
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    exact room
  intro j u h ne
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  exact False.elim (ne (by simpa [eq_comm] using lt))

private theorem conflict {base : Nat} {code : ByteArray} {mem : ReadByte}
    (room : base + 32 ≤ 2^64) (diff : code[0]?.any (· != 255) = true)
    (text : ImageAt mem base code) (views : Contents mem #[overlay base]) : False := by
  cases e : code[0]? with
  | none => simp [e] at diff
  | some b =>
    have eq : b = 255 := agree text views (i := 0) (v := overlay base) (k := 0) rfl e rfl (by
      change base + 0 = base.toUInt64.toNat + 0
      rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)])
    simp [e,eq] at diff

private theorem firstByte {α : Type} {out : Option (ByteArray × α)}
    (test : out.any (fun p => p.1[0]?.any (· != 255)) = true) :
    ∃ code w, out = some (code,w) ∧ code[0]?.any (· != 255) = true := by
  cases out with
  | none => contradiction
  | some p => exact ⟨p.1,p.2,rfl,test⟩

/-- Original simulation obligations with arena isolation alone. -/
def UnplacedX64 : Prop :=
  ∀ {m code w}, checkModuleWf m = true → X64.emitModuleX64 m = some (code,w) →
      ∀ {origin img}, XMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img →
        ∀ {args vs k o}, LogicalRelation.Isolated vs → evalModule k m args vs = some o →
          XExecution origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o

def UnplacedArm64 : Prop :=
  ∀ {m code w}, checkModuleWf m = true → Arm64.emitModuleArm64 m = some (code,w) →
      ∀ {origin img}, AMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img →
        ∀ {args vs k o}, LogicalRelation.Isolated vs → evalModule k m args vs = some o →
          AExecution origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o

/-- The entry procedure ignores the arena and returns 42 in two SSA steps.
    An isolated caller can nevertheless disagree with the first code byte. -/
theorem x64_collision : ¬ UnplacedX64 := by
  intro sound
  obtain ⟨code,w,emit,diff⟩ := firstByte (out := X64.emitModuleX64 Example.wrongEntry)
    (by decide +kernel)
  have room : xBase + 32 ≤ 2^64 := by decide
  have ev : evalModule 2 Example.wrongEntry [] #[overlay xBase] =
      some (.returned 42 #[overlay xBase] []) := rfl
  obtain ⟨s,entry,_⟩ := sound Example.wrongEntry_ok.1 emit .raw (isolated room) ev
  exact conflict room diff entry.1 entry.2.2.2.1

/-- The separate instruction map does not avoid the data-image clause of AEntry. -/
theorem arm64_collision : ¬ UnplacedArm64 := by
  intro sound
  obtain ⟨code,w,emit,diff⟩ := firstByte (out := Arm64.emitModuleArm64 Example.wrongEntry)
    (by decide +kernel)
  have room : aBase + 32 ≤ 2^64 := by decide
  have ev : evalModule 2 Example.wrongEntry [] #[overlay aBase] =
      some (.returned 42 #[overlay aBase] []) := rfl
  obtain ⟨s,entry,_⟩ := sound Example.wrongEntry_ok.1 emit .raw (isolated room) ev
  exact conflict room diff entry.1 entry.2.2.2.2.1

/-- A nonempty raw image at the arena base fails before the table or
stack address is chosen. This uses the backing bytes, including padding. -/
theorem overlay_excluded {base size : Nat} (room : base + 32 ≤ 2^64) (live : 0 < size) :
    ¬ (Span.mk base size).clear #[overlay base] := by
  intro h
  have overlap := h.2 0 (overlay base) rfl
  change size = 0 ∨ 32 = 0 ∨ base + size ≤ base.toUInt64.toNat ∨
    base.toUInt64.toNat + 32 ≤ base at overlap
  rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)] at overlap
  omega

private theorem clear_one {span : Span} (room : span.start + span.bytes ≤ 2^64)
    (sep : span.apart ⟨4096,32⟩) : span.clear #[overlay 4096] := by
  refine ⟨room,fun i v h => ?_⟩
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  obtain rfl : i = 0 := by simpa using lt
  exact sep

/-- A live view, an adjacent descriptor table, room below SP and
stack-passed arguments on both platforms. -/
theorem separated_calls :
    LogicalRelation.Isolated #[overlay 4096] ∧
    x64 xBase ⟨#[0xc3]⟩ ⟨#[0xc3]⟩ [1,2,3,4,5,6] #[overlay 4096] 4096 4128 0x11ff8 ∧
    arm64 aBase ⟨#[0xc0,3,0x5f,0xd6]⟩ ⟨#[0xc0,3,0x5f,0xd6]⟩ [1,2,3,4,5,6,7,8]
      #[overlay 4096] 4096 4128 0x20000 := by
  refine ⟨isolated (by decide),?_,?_⟩
  all_goals
    refine ⟨by decide,by decide,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | apply clear_one | skip
    all_goals first | unfold Span.apart; decide +kernel | decide +kernel

end Sinter.Assurance.Placement
