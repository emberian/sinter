/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.EvalFast
import Sinter.Cert.X64IsaProofs
import Sinter.Runtime.AllocatorProofs
import Sinter.Cert.CheckNative

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace Sinter.Runtime.InlineChecks
open Sinter.Ir Sinter.Perceus Sinter.Backend IncineratorFastInline IncineratorGc
open Sinter.Ir.Slab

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

/-- The short miss path can never retire a segment. A nonzero
    remainder witnesses both an input bit and a surviving reservation. -/
theorem miss_preserves_lease (m : UInt64) (h : m &&& (m-1) ≠ 0) :
    (popFreeBitBlsr m).2 ≠ 0 ∧ bit m (ctz64 m) = true ∧
    bit (popFreeBitBlsr m).2 (ctz64 m) = false := by
  have nz : m ≠ 0 := by
    intro hz
    exact h (by rw [hz, UInt64.zero_and])
  obtain ⟨hit,cleared,_⟩ := blsr_clears_ctz_and_preserves_others m nz
  exact ⟨h,hit,cleared⟩

private def missFn := lowerAnfDecl runtimeFuncs {
  name := "miss", params := [(0,.owned)]
  body := .reset 1 0 2 [2,3]
    (.letVal 4 (.reuseCtor 1 9 [.var 2,.scalar 17]) (.ret (.var 4))) }

/-- A compact fixture for the large-heap row and stride. Replace the
    allocator with a trap after lowering, so a cold allocation fails.
    The shared source contributes its first field, which the
    fresh shell needs even though the reuse hit can skip that store. -/
private def missTrial (rc : UInt32) (lease limit : UInt64) :
    Option Bool := do
  let trap := AllocBuildM.buildProc "unexpected_alloc" 2 do
    let entry ← AllocBuildM.reserveBlock [.i64,.i64]
    AllocBuildM.enterBlock entry
    AllocBuildM.endTrap 42
  let m : SinterModule := ⟨#[trap,missFn],1,.empty⟩
  let a := mkFreshHeapArenas 2048 64
  let words : List UInt64 :=
    [2048,limit] ++ List.replicate 5 0 ++ [256] ++ List.replicate 120 0 ++
    [fullSummary,0,5,0,24,1024,lease] ++ List.replicate 25 0 ++
    [packSplitObjHdr rc 7 2 0,tagScalar 11,tagScalar 41] ++ List.replicate 93 0
  let bytes := words.flatMap fun word =>
    (List.range 8).map fun i => (word >>> (8*i).toUInt64).toUInt8
  let h := { a[0]! with bytes := ⟨⟨bytes⟩⟩ }
  let (p,b :: _) ← evalModulePredecoded 512 m [1280] #[h,a[1]!] | none
  let r := fun (x : UInt64) (i : UInt32) =>
    ((b.drop (x.toNat+i.toNat)).take 8).foldr (fun byte (n : UInt64) => (n <<< 8) ||| byte.toUInt64) (0 : UInt64)
  let unique := rc == 1
  return p == (if unique then 1280 else 1312) &&
    r 256 offLease == (if unique then 6 else 4) && r 0 24 == (if unique then 0 else 1) &&
    r 1280 0 == packSplitObjHdr 1 (if unique then 9 else 7) 2 0 &&
    r p 0 == packSplitObjHdr 1 9 2 0 && r p 8 == tagScalar 11 && r p 16 == tagScalar 17

theorem tooth_short_miss :
    missTrial 2 6 65536 = some true ∧ missTrial 1 6 65536 = some true ∧
    missTrial 2 2 65536 = none ∧ missTrial 2 0 65536 = none ∧ missTrial 2 6 2048 = none := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> as_aux_lemma => decide +kernel

private def literal : AnfFunDecl :=
  { name := "literal", params := [],
    body := .letVal 0 (.ctorBox 1 [.scalar 42])
        (.letVal 1 (.ctorBox 3 [.var 0, .scalar 9]) (.ret (.var 1))) }

/-- No allocator is linked in the execution below. Both the first
    publication and the second lookup must return the same immutable DAG. -/
private def staticTrial : Option Bool := do
  let fn := lowerAnfDecl runtimeFuncs literal
  let m : SinterModule := ⟨#[fn],0, .empty⟩
  let some (p, q, rd :: _) := replayTwiceIndexed 150 m (mkFreshHeapArenas 65536 64) | none
  return p == 16456 && q == p && rd 0 == 128 && rd 24 == 0 &&
    rd 16384 == packSplitObjHdr 0 1 1 0 && rd 16392 == tagScalar 42 &&
    rd 16456 == packSplitObjHdr 0 3 2 0 && rd 16464 == 16384 && rd 16472 == tagScalar 9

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

end Sinter.Runtime.InlineChecks
