/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Control
import Sinter.Assurance.X64CycleSource

/-! Exercise the general path rules on the emitted loop. Both exits
are certified, including the untaken exit, on every iteration. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768
namespace Sinter.Assurance.Cycle
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Body X64Stack

def sites : Sites where
  addr a := match a.pc.toNat with
    | 2 | 3 => 0x20007
    | 4 => 0x20010
    | 5 => 0x20014
    | 6 => 0x20018
    | _ => 0x2001a
  live a := match a.pc.toNat with
    | 2 | 3 | 4 => [3,4]
    | 5 => [4,7]
    | 6 => [8,7]
    | _ => [4]

abbrev plan := linearScanAlloc count 10 12
def context (abi : FrameSpec) (table : Addr) : Context :=
  ⟨image,abi,[0x100],table,none,[]⟩

variable (abi : FrameSpec) (table : Addr)

theorem pins_of_writes {u : X.Program} (ok : u.ops.all (fun a => decide (a.d ≠ r15)) = true) :
    pins (context abi table) u :=
  fun a ha => ⟨of_decide_eq_true (List.all_eq_true.mp ok a ha),by intro h; contradiction⟩

theorem header_cert :
    Covered (context abi table) count plan sites ⟨1,2⟩ := by
  refine ⟨by decide +kernel,.observePt 0 5,by decide +kernel,
    .data (offs := #[]) (cur := 7) (bs := []) (live := [3,4]) rfl
      (by decide +kernel) ?_ (by decide +kernel) (by simp only [context]; decide +kernel) ?_ ?_ (by decide +kernel)⟩
  · intro a ha; contradiction
  · exact fun _ h => h
  · exact fun _ h => h

theorem cond_cert :
    Covered (context abi table) count plan sites ⟨1,3⟩ := by
  refine ⟨by decide +kernel,.brCond 3 2 0 0 3 0 0 5,by decide +kernel,
    .cond (r := rsi) (nz := false) (d := .inr 10) (by decide +kernel) (by decide +kernel)
      (by simp only [context]; decide +kernel) (by simp only [context]; decide +kernel) (by decide +kernel) ?_ ?_⟩
  · refine .mk (xs := []) (ys := []) (dst := ⟨2,4⟩) ⟨[],none⟩
      ⟨⟨⟨4,7,0,0,6⟩,rfl,rfl,rfl⟩,rfl,by simp⟩ (by decide +kernel)
      (by intro a h; contradiction) rfl (by simp only [context]; decide +kernel) ?_
    exact .fall
  · refine .mk (xs := []) (ys := []) (dst := ⟨3,7⟩) ⟨[],none⟩
      ⟨⟨⟨7,8,0,0,9⟩,rfl,rfl,rfl⟩,rfl,by simp⟩ (by decide +kernel)
      (by intro a h; contradiction) rfl (by simp only [context]; decide +kernel) ?_
    exact .fall

theorem dec_cert :
    Covered (context abi table) count plan sites ⟨2,4⟩ := by
  refine ⟨by decide +kernel,.aluImm .add64 7 3 0xffffffff,by decide +kernel,
    .data (offs := #[]) (cur := 16) (bs := [72,141,118,255]) (live := [4]) rfl
      (by decide +kernel) ?_ (by decide +kernel) (by simp only [context]; decide +kernel) ?_ ?_ (by decide +kernel)⟩
  · exact pins_of_writes abi table (by decide +kernel)
  · exact fun _ h => h
  · change [4,7] ⊆ ([7,4] : List VReg)
    intro x h; simp at *; grind

theorem add_cert :
    Covered (context abi table) count plan sites ⟨2,5⟩ := by
  refine ⟨by decide +kernel,.aluImm .add64 8 4 3,by decide +kernel,
    .data (offs := #[]) (cur := 20) (bs := [72,141,127,3]) (live := [7]) rfl
      (by decide +kernel) ?_ (by decide +kernel) (by simp only [context]; decide +kernel) ?_ ?_ (by decide +kernel)⟩
  · exact pins_of_writes abi table (by decide +kernel)
  · exact fun _ h => h
  · exact fun _ h => h

theorem back_cert :
    Covered (context abi table) count plan sites ⟨2,6⟩ := by
  refine ⟨by decide +kernel,.br 1 5 2 6,by decide +kernel,
    .jump (.mk (xs := [7,8]) (ys := [3,4]) (dst := ⟨1,2⟩) ⟨[],none⟩
      ⟨⟨⟨2,4,3,2,5⟩,rfl,rfl,rfl⟩,rfl,?_⟩ (by decide +kernel)
      (by intro a h; contradiction) rfl (by simp only [context]; decide +kernel) ?_)⟩
  · intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> decide +kernel
  · exact Body.Exit.jump (code := image) (pc := 0x20018) (.inl (-19)) (by decide +kernel) (by decide +kernel)

/-- The observation, conditional, two arithmetic slots and two-argument
back edge compose in the full activation invariant. -/
theorem checked_iteration (init x y a b : UInt64) (ar : Array ArenaView) (sn : List ObserveSnap)
    (nz : x ≠ 0) {u : X.Stream}
    (inv : AtSite (context abi table) count plan sites 0 (header init x y a b ar sn) u)
    (o : Oracle) :
    ∃ v, Progress (context abi table) o u v ∧ AtSite (context abi table) count plan sites 0
      (header init (x-1) (y+3) (x-1) (y+3) ar (record (header init x y a b ar sn))) v :=
  path_linearScan rfl (by decide +kernel) rfl
    (iteration init x y a b ar sn nz (header_cert abi table) (cond_cert abi table)
      (dec_cert abi table) (add_cert abi table) (back_cert abi table)) inv o

end Sinter.Assurance.Cycle
