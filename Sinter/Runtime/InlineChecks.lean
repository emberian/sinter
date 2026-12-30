/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
import Sinter.Cert.CheckNative

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
namespace Sinter.Runtime.InlineChecks
open Sinter.Ir Sinter.Perceus Sinter.Backend IncineratorFastInline IncineratorGc
open Trjitt.FastByteSlab

/-- The inline ALU pair consumes the same bit as a scalar refill pop. -/
theorem inline_pop (m : UInt64) (h : m ≠ 0) :
    (do
      let b ← evalAlu .ctz64 m m
      let r ← evalAlu .blsr64 m m
      return (b,r)) = some ((ctz64 m).toUInt64, m &&& (m - 1)) ∧
    ctz64 m < 64 ∧ bit m (ctz64 m) = true ∧ bit (m &&& (m-1)) (ctz64 m) = false := by
  obtain ⟨hit, cleared, _⟩ := blsr_clears_ctz_and_preserves_others m h
  refine ⟨?_, ctz_bound h, hit, cleared⟩
  rw [IncineratorGc.evalAlu_ctz64]
  rfl

private def flushSweep (a p m unused : UInt64) : UInt64 :=
  let keep := ~~~unused
  sweepWord64 (a &&& keep) (p &&& keep) (m &&& keep)

/-- Flushing the post-pop mask removes precisely the unused reservations
    from the swept live set, even when marking allocated the word black. -/
theorem inline_sweep (a p m lease : UInt64) :
    let rest := (popFreeBitBlsr lease).2
    flushSweep a p m rest = sweepWord64 a p m &&& ~~~rest := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [flushSweep, sweepWord64, UInt64.toBitVec_and, UInt64.toBitVec_or,
    BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases h : (~~~(popFreeBitBlsr lease).2).toBitVec.getLsbD i <;> simp [h]

/-- #tooth Omitting the flush leaks black bits. Using the old lease
    instead loses the just-published object. -/
theorem tooth_wrong_remainder :
    let rest := (popFreeBitBlsr 7).2
    flushSweep 7 7 7 rest = 1 ∧ sweepWord64 7 7 7 ≠ 1 ∧ flushSweep 7 7 7 7 ≠ 1 := by
  decide +kernel

private def ctor (n : Nat) : AnfFunDecl :=
  { name := "box", params := [(0,.owned)]
    body := .letVal 1 (.ctorBox 10 (List.replicate n (.var 0))) (.ret (.var 1)) }

private def hasPop (n : Nat) : Bool :=
  let ops := (lowerAnfDecl runtimeFuncs (ctor n)).decodeAllSlots.getD []
  ops.any (fun | .alu .blsr64 .. => true | _ => false) &&
    ops.any (fun | .alu .ctz64 .. => true | _ => false) &&
    ops.any (fun | .sliceStore .w64 _ 0 _ _ _ d => d == offLease | _ => false) &&
    ops.countP (fun | .call _ _ _ 0 .. => true | _ => false) == 1

theorem inline_range :
    (List.range 8).all (fun i => hasPop (i+1)) = true ∧ hasPop 9 = false := by decide +kernel

/-- With only two payload slots the first call must refill. For the second
    call remove the runtime altogether, so taking the cold edge fails.
    Compare the entire resulting heap with an out-of-line allocation. -/
private def twoSlots : Option Bool := do
  let fn := lowerAnfDecl runtimeFuncs (ctor 2)
  let full : SinterModule := ⟨runtimeFuncs.push fn, runtimeFuncs.size.toUInt16, .empty⟩
  let warm : SinterModule := ⟨#[fn],0, .empty⟩
  let a := mkFreshHeapArenas 2048 64
  let a := a.set! 0 { a[0]! with bytes := baWriteU64LE a[0]!.bytes 8 1408 }
  let some (p, bs :: _) := evalModulePredecoded 2400 full [5] a | none
  let views := a.set! 0 { a[0]! with bytes := ⟨⟨bs⟩⟩ }
  let (q, b :: _) ← evalModulePredecoded 96 warm [7] views | none
  let (q', b' :: _) ← evalModulePredecoded 160 allocatorModuleWithEntry [10,2] views | none
  let expected := baWriteU64LE (baWriteU64LE ⟨⟨b'⟩⟩ 1352 7) 1360 7
  return p == 1280 && q == 1344 && q == q' && baReadU64LE ⟨⟨bs⟩⟩ 1072 == 2 &&
    baReadU64LE ⟨⟨b⟩⟩ 1072 == 0 && baReadU64LE ⟨⟨b⟩⟩ 64 == 0 &&
    baReadU64LE ⟨⟨b⟩⟩ 24 == 2 && b == expected.data.toList
where
  allocatorModuleWithEntry : SinterModule := { allocatorModule with entryFunc := procAllocIdx }

theorem cold_warm_retire : twoSlots = some true := by decide +kernel

private def literal : AnfFunDecl :=
  { name := "literal", params := [],
    body := .letVal 0 (.ctorBox 1 [.scalar 42])
        (.letVal 1 (.ctorBox 3 [.var 0, .scalar 9]) (.ret (.var 1))) }

/-- No allocator is linked in the execution below. Both the first
    publication and the second lookup must return the same immutable DAG. -/
private def staticTrial : Option Bool := do
  let fn := lowerAnfDecl runtimeFuncs literal
  let m : SinterModule := ⟨#[fn],0, .empty⟩
  let some (.returned p a _) := evalModule 150 m [] (mkFreshHeapArenas 65536 64) | none
  let some (.returned q b _) := evalModule 150 m [] a | none
  let rd := baReadU64LE b[0]!.bytes
  return p == 4168 && q == p && rd 0 == 128 && rd 24 == 0 &&
    rd 4096 == packSplitObjHdr 0 1 1 0 && rd 4104 == tagScalar 42 &&
    rd 4168 == packSplitObjHdr 0 3 2 0 && rd 4176 == 4096 && rd 4184 == tagScalar 9

theorem immortal_dag : staticTrial = some true := by decide +kernel

/-- #tooth Even a different exported procedure can send a literal
    returned by a producer. Such a result must retain unique ownership. -/
private def packetTrial : Option Bool := do
  let sender : AnfFunDecl :=
    { name := "send", params := [(0,.owned)],
      body := .letVal 1 (.runtimeCall .sendLinear [.scalar 0,.scalar 1,.var 0]) (.ret (.var 1)) }
  let m := lowerAnfToSinterModule ⟨[literal,sender],0⟩ runtimeFuncs
  let normal ← (lowerAnfDecl runtimeFuncs literal).decodeAllSlots
  let producer ← m.funcs[runtimeFuncs.size]!.decodeAllSlots
  let pops := fun (ops : List SinterSlot) => ops.countP fun
    | .alu .blsr64 .. => true
    | _ => false
  return pops normal == 0 && pops producer == 2

theorem tooth_unique_packet : packetTrial = some true := by decide +kernel

open ZellicX86 in
/-- Decode the exact high-register templates emitted for a lease, for
    arbitrary trailing bytes. The source and destination can differ. -/
theorem decode_lease (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    let plan : AllocPlan := ⟨3, 0, 0, 0, #[.physGpr 1, .physGpr 2, .physGpr 3], []⟩
    let decode := fun op d => Decode.decode {feat with bmi1 := true, avx := true}
      (X64.fetchStream (X64.emitBodySlot default plan #[] 0 (.alu op d 0 0)).view tail)
    (∃ i, decode .ctz64 1 = .ok i ∧ i.mn = .bit .tzcnt ∧ i.len = 5) ∧
    (∃ i, decode .blsr64 2 = .ok i ∧ i.mn = .bit .blsr ∧ i.len = 5) := by
  exact ⟨⟨_,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl⟩⟩

#trjitt_verify_axioms tooth_unique_packet
#trjitt_verify_axioms decode_lease
#trjitt_verify_axioms inline_pop
#trjitt_verify_axioms inline_sweep
#trjitt_verify_axioms tooth_wrong_remainder
#trjitt_verify_axioms inline_range
#trjitt_verify_axioms cold_warm_retire
#trjitt_verify_axioms immortal_dag

end Sinter.Runtime.InlineChecks
