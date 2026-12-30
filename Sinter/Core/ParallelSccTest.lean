/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.ParallelScc
import Sinter.Runtime.WorkSteal

set_option autoImplicit false
namespace Sinter.Core.ParallelSccTest
open Sinter.Core.ParallelScc Sinter.Runtime.WorkSteal Sinter.Ir Sinter.Backend Sinter.Perceus

#print axioms sccTopo_sound
#print axioms sccExact
#print axioms chunkedGather_eq_map
#print axioms parallelEmit_eq_seqEmit
#print axioms stitchProcArtifacts_eq_monolithic
#print axioms stitch_patches
#print axioms prefix_entry
#print axioms rel32_at
#print axioms chaseLev_no_dup_no_loss
#print axioms unique_claims
#print axioms procedures_wf
#print axioms Batch.scheduler_wf

private def edge (i : Nat) : AnfFunDecl :=
  {name := "edge", params := [], body := .tailCall i []}

private def cycle := #[edge 1,edge 0,edge 1]

/-- #tooth Splitting a cycle and declaring the back edge forward fails. -/
theorem tooth_reverse_back_edge :
    topoCheck (calls cycle) ⟨#[1,0,2],#[#[1],#[0],#[2]],#[#[],#[0],#[0]]⟩ = false := by
  decide +kernel

theorem cycle_order :
    ((condenseCallGraph cycle).map fun s => (s.rank,s.deps)) =
      some (#[0,0,1],#[#[],#[0]]) := by decide +kernel

theorem invalid_target : (condenseCallGraph #[edge 1]).isNone = true := by decide +kernel

theorem stale_after_replacement :
    let q := run [.push 1,.readTop,.pop,.push 2,.thiefCAS 0 1]
    q.claimed = [1] ∧ liveDequeSlice q = [2] := by decide +kernel

private def lost := run [.push 17,.readTop,.thiefCAS 0 17]

/-- #tooth A thief wins after the owner's read. Omitting the compare
and exchange in the last-item arm returns the very same task again. -/
theorem tooth_lost_owner_cas :
    (step lost (.lastOwnerCAS 0 17)).claimed = [17] ∧
    lost.claimed ++ [lost.read 0] = [17,17] := by decide +kernel

/-- #tooth A full deque permits immediate reuse after a successful
steal. Loading after CAS would give the new task to *both* consumers. -/
private def full : Deque :=
  let q : Deque := {bottom := capacity,ring := fun i => i+1}
  {q with issued := liveDequeSlice q}

theorem full_safe : Safe full :=
  ⟨Nat.zero_le _,Nat.le_refl _,by simp [full],.refl _⟩

private def reused := pushBottom (stealTop (snapshot full) 0 1) 4097

theorem tooth_late_slot_read :
    reused.claimed = [1] ∧ [reused.read 0] ++ (popBottom reused).claimed.drop 1 = [4097,4097] := by
  decide +kernel

private def call : ProcArtifact :=
  ⟨(Encoding.one 0xe8 ++ Encoding.fix (.func 1) .rel32).write (CodeBuf.empty 0),0⟩
private def ret : ProcArtifact := ⟨X64.encRet.write (CodeBuf.empty 0),0⟩

/-- #tooth A call of its own fall-through has delta zero. Computing
dest - field instead of dest - (field + 4) gives four. -/
theorem tooth_rel32 :
    let word := (stitchProcArtifacts [call,ret]).map fun b => CodeBuf.readU32LE b.bytes 1
    word = some 0 ∧ word ≠ some (CodeBuf.readU32LE (call.code.patchU32LE 1 4).bytes 1) := by
  decide +kernel

theorem tooth_truncated_field :
    (stitchProcArtifacts [⟨{call.code with bytes := ret.code.bytes},0⟩,ret]).isNone = true := by
  decide +kernel

#print axioms tooth_reverse_back_edge
#print axioms tooth_lost_owner_cas
#print axioms tooth_late_slot_read
#print axioms tooth_rel32

private def requireSome {α : Type} (label : String) : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError label)

/-- Scalar leaves plus callers with ordinary calls and tail jumps,
including forward edges and mutually recursive pairs. -/
def decl (i : Nat) : AnfFunDecl :=
  let leaf := i % 16 == 0
  let j := if i % 16 == 1 then i+1 else if i % 16 == 2 then i-1 else i - i%16
  let result := if leaf then AnfExp.ret (.var 3) else
    AnfExp.ifScalar (.var 2) (.tailCall j [.var 3])
      (.letVal 4 (.directCall (i - i%16) [.var 1])
        (.letVal 5 (.prim .bitXor (.var 3) (.var 4)) (.ret (.var 5)) .tagged63) .tagged63)
  {name := "kernel" ++ toString i, params := [(0,.borrowed)],signature := .scalars [0] true
   body := .letVal 1 (.prim .add (.var 0) (.scalar (i+1).toUInt64))
     (.letVal 2 (.prim .bitAnd (.var 1) (.scalar 1))
       (.letVal 3 (.prim .mul (.var 1) (.scalar (i+3).toUInt64)) result .tagged63)
       .tagged63) .tagged63}

/-- Use the stock backend on a whole, freshly lowered module as a
separate oracle, including allocation and both passes of layout. -/
private def oracle (p : Program) : IO ByteArray := do
  let m ← requireSome "lowering" p.module
  unless checkModuleWfFast m do
    for fn in m.funcs do
      unless WfFast.check m.funcs.toList fn do throw (IO.userError ("ill-formed " ++ fn.name))
    throw (IO.userError "bad module")
  match p.runtime.isa with
  | .x64 => return (← requireSome "whole x64" (X64.emitOrdinary m)).1
  | .arm64 => return (← requireSome "whole arm64" (Arm64.emitOrdinary m)).1

private def bench (isa : ISA) (n : Nat) (counts : List Nat) (rounds : Nat) : IO Unit := do
  let rt ← requireSome "runtime templates" (freezeRuntime isa)
  let ds := (Array.range n).map decl
  let p ← requireSome "summary DAG" (prepare rt ds)
  let name := match isa with | .x64 => "x64" | .arm64 => "arm64"
  let gold ← oracle p
  let seq ← requireSome "sequential emission" (compileFuncsSeq p.compile p.jobs)
  unless seq.bytes == gold do
    let mut first := 0
    for i in [:min gold.size seq.size] do
      if gold[i]! != seq.bytes[i]! then
        first := i
        break
    throw (IO.userError s!"{name} reference mismatch at {first} of {seq.size} vs {gold.size}")
  IO.println s!"{name} decls={n} components={p.dag.members.size} bytes={gold.size}"
  IO.FS.writeBinFile s!"{name}-seq.bin" gold
  for r in [:rounds] do
    for w in counts do
      let start ← IO.monoNanosNow
      let plan ← requireSome "schedule" (prepare rt ds)
      let b ← requireSome "parallel emission" (← plan.parallel w).val
      let dt := (← IO.monoNanosNow) - start
      unless b.bytes == gold do throw (IO.userError "parallel mismatch")
      IO.println s!"{name} round={r} workers={w} ns={dt}"
      if r == 0 then IO.FS.writeBinFile s!"{name}-{w}.bin" b.bytes

/-- Long DFS path, then a single back edge spanning the entire graph.
The call stack does not grow with the number of declarations. -/
private def graphTests : IO Unit := do
  let n := 65535
  let ds := (Array.range n).map fun i => edge (min (i+1) (n-1))
  let line ← requireSome "deep chain" (condenseCallGraph ds)
  unless line.members.size == n && line.rank[0]!.toNat == n-1 &&
      line.deps.back! == #[(n-2).toUInt32] do throw (IO.userError "chain ordering")
  let ring ← requireSome "deep cycle" (condenseCallGraph (ds.set! (n-1) (edge 0)))
  unless ring.members.size == 1 && ring.members[0]!.size == n && ring.deps == #[#[]] do
    throw (IO.userError "cycle splitting")
  IO.println s!"chain and cycle passed at {n} vertices"

def benchmarks (rounds : Nat) : IO Unit := do
  graphTests
  bench .arm64 2500 [1,4,8,16] rounds
  bench .x64 2500 [1,4,8,16] rounds

private def word (bs : ByteArray) (i : Nat) :=
  (CodeBuf.readU32LE bs (i*8)).toNat + 4294967296 * (CodeBuf.readU32LE bs (i*8+4)).toNat

private def runBatch (r w : Nat) : IO Unit := do
  let cmd := s!"./ws-{w}"
  let start ← IO.monoNanosNow
  let child ← IO.Process.spawn {cmd,stdout := .piped}
  let data ← child.stdout.readBinToEnd
  let status ← child.wait
  let dt := (← IO.monoNanosNow) - start
  let counts := (List.range w).map fun i => word data (i+2)
  let total := word data 0
  let steals := word data 1
  unless status == 0 && data.size == 8*(w+2) && total == Batch.answer &&
      counts.sum == Batch.jobs && (w != 1 || steals == 0) do
    throw (IO.userError s!"{cmd} exit={status} total={total} counts={counts}")
  IO.println s!"batch round={r} workers={w} ns={dt} answer={total} steals={steals} jobs={counts}"

def batches (rounds : Nat) : IO Unit := do
  for w in [1,8] do
    let path := s!"ws-{w}"
    let exe ← requireSome "ELF emission" (Batch.executable w)
    IO.FS.writeBinFile path exe
    let _ ← IO.Process.run {cmd := "chmod", args := #["+x",path]}
  for r in [:rounds] do
    for w in [1,8] do runBatch r w

def main (args : List String) : IO Unit := do
  let rounds := (args.head?.bind String.toNat?).getD 1
  unless args.contains "--compiler-only" do batches rounds
  unless args.contains "--batch-only" do benchmarks rounds

end Sinter.Core.ParallelSccTest
