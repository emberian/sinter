/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.SourceReplay
import Sinter.Assurance.NativeX64Install
import Sinter.Assurance.Arm64Placed

/-! Reuse one pair of input-independent machine certificates for an
ordered trace. The caller provides placement and a canonical return slot.
No universal compiler or ISA correctness premise is needed. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance
open Sinter.Ir Sinter.Cert Sinter.Frontend Sinter.Perceus Sinter.Backend Sinter.Object
open ZellicX86

def Call.ready (b : Images) (c : Call) :=
  (∃ table sp, Placement.x64 Elf64Exe.base b.elf b.xCode
    c.words c.world.views c.xStackBytes table sp ∧ Addr.canonical profile.feat.la57 sp = true) ∧
  (∃ table sp, Placement.arm64 NativePorts.Darwin.base b.mach b.aCode
    c.words c.world.views c.aStackBytes table sp)

def graphs (m : SinterModule) (b : Images) (g : Cfg.Graph Cfg.A.Ins) :=
  Native.RegGraph.validate m b.xCode b.xWitness &&
    Native.ArmLoader.accepts b.aCfg.entry b.aCode g m

variable {m : SinterModule} {b : Images} {fmt : ElfFormat} {g : Cfg.Graph Cfg.A.Ins}

theorem Executed.graphs_deliver {p rc : AnfModule} {c : Call} {r : Run}
    (run : Executed p rc c r) (built : Built (optimized rc) b fmt)
    (checked : graphs (optimized rc) b g = true)
    (isolated : LogicalRelation.Isolated c.world.views) (placed : c.ready b) :
    Delivered p rc b c r := by
  obtain ⟨args,world,reply,safe,raw,after⟩ := run
  unfold Run.exec at raw after
  rw [args,world] at raw after
  obtain ⟨⟨_,_,px,canon⟩,pa⟩ := placed
  obtain ⟨x,a⟩ := Bool.and_eq_true_iff.mp checked
  rw [built.aEntry] at a
  obtain ⟨sx,_,ex⟩ := (built.scalarExecution x).2 isolated px canon after
  obtain ⟨sa,_,ea⟩ := Native.ArmLoader.simulate built.a a (.file built.aEntry built.mach)
    isolated pa after
  exact ⟨args,world,reply,safe,raw,after,⟨sx,ex⟩,by rw [built.aEntry]; exact ⟨sa,ea⟩⟩

namespace Project
open CicErasureSim

def armGraph (off : Nat) : Cfg.Graph Cfg.A.Ins where
  prologue := []
  nodes := [
    ⟨⟨0,0⟩,BitVec.ofNat 64 off,[(1,0)],[],[]⟩,
    {pos := ⟨0,1⟩,addr := BitVec.ofNat 64 off,live := [(1,0)],no := [.set 0 (.mov 1)]}]

/-- Return artifacts only after checking actual code and public entry offsets. -/
def certify (img : Option {b // Built m b fmt}) :
    Option {b // Built m b fmt ∧ graphs m b (armGraph b.aCfg.entry) = true} := do
  let ⟨b,h⟩ ← img
  if ok : graphs m b (armGraph b.aCfg.entry) then return ⟨b,h,ok⟩ else none

theorem dual {d : Metadata} {src : Source} {env : KEnv} {entry : KName} {l r : Mask}
    (read : src.read entry = some env)
    (body : Erasure.ProjectionBody env entry l r)
    (left : l.count false = 0) (right : r.count false = 0)
    (compile : src.compile entry = some (program d,rc d))
    (built : Built (optimized (rc d)) b fmt)
    (checked : graphs (optimized (rc d)) b g = true)
    (calls : List Call) (valid : ∀ c ∈ calls, c.valid env entry (program d))
    (placed : ∀ c ∈ calls, c.ready b) :
    Installation (optimized (rc d)) b fmt ∧
    ∃ runs, Replay (fun c z => Delivered (program d) (rc d) b c z ∧ SameRoot c z) calls runs := by
  have proof := realized body left right (Source.compiled read compile)
  refine ⟨(built.scalarExecution (Bool.and_eq_true_iff.mp checked).1).1,replay_map ?_⟩
  intro c hc
  obtain ⟨z,run,same⟩ := execute proof (valid c hc)
  obtain ⟨_,_,im,_⟩ := (valid c hc).2.2.packed
  exact ⟨z,run.graphs_deliver built checked im.valid.spatial (placed c hc),same⟩

end Project
end Sinter.Assurance
