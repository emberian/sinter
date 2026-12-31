/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionFacts
import Sinter.Foundry.ExoSchedule

/-! Automatic packing after scalar simplification. A pack consumes two
source instructions, including both PC increments. A counted map reads
an immutable input snapshot and writes one disjoint doubleword per
iteration. Unrecognised control flow and memory traffic stay scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sinter.Core
open Sinter.Ir Sinter.Isa.FloatSimd

namespace Packed

private theorem scalar_fp (m : SinterModule) (ρ : Cache) (s : ExecState) (n : Nat)
    (l : Lane) (k : FpSimdOp) (f : UInt64 → UInt64 → UInt64)
    (ok : ∀ a b c d, evalFpSimdCode k.code a b c d 0 0 0 = some (f a c,0))
    (arg : l.y ≠ noReg) :
    evalRegion m ρ (instruction (.fpSimd k.code l.dst l.x l.y noReg 0)) (n+1) s =
      if !current m s then none else some (n, .next (put s l.dst
        (f (rdReg s.regs l.x) (rdReg s.regs l.y),some 0))) := by
  by_cases a : s.funcId.toNat < m.funcs.size
  · by_cases b : s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size <;>
      simp [instruction,evalRegion,effectRun,suppliedStep,stepWith,current,a,b,arg,ok,
        continueStep,transfer,put]
  · simp [instruction,evalRegion,effectRun,suppliedStep,stepWith,current,a]

private theorem single (m : SinterModule) (ρ : Cache) (s : ExecState) (n : Nat)
    (l : Lane) (op : Op) (arg : l.y ≠ noReg) :
    evalRegion m ρ (instruction (op.slot l)) (n+1) s =
      if op.floating && !current m s then none else
        some (n, .next (put s l.dst (op.value (op.scalar (rdReg s.regs l.x)
          (rdReg s.regs l.y))))) := by
  cases op
  case add | sub | xor | and | or =>
    simp only [Op.slot,instruction,scalar,evalRegion]
    rfl
  case fadd raw =>
    cases raw
    · exact scalar_fp m ρ s n l .f64Add (Op.fadd false).scalar (by intros; rfl) arg
    · exact scalar_fp m ρ s n l .f64AddRaw (Op.fadd true).scalar (by intros; rfl) arg
  case fsub raw =>
    cases raw
    · exact scalar_fp m ρ s n l .f64Sub (Op.fsub false).scalar (by intros; rfl) arg
    · exact scalar_fp m ρ s n l .f64SubRaw (Op.fsub true).scalar (by intros; rfl) arg
  case fmul raw =>
    cases raw
    · exact scalar_fp m ρ s n l .f64Mul (Op.fmul false).scalar (by intros; rfl) arg
    · exact scalar_fp m ρ s n l .f64MulRaw (Op.fmul true).scalar (by intros; rfl) arg
  case fdiv raw =>
    cases raw
    · exact scalar_fp m ρ s n l .f64Div (Op.fdiv false).scalar (by intros; rfl) arg
    · exact scalar_fp m ρ s n l .f64DivRaw (Op.fdiv true).scalar (by intros; rfl) arg

theorem pair_sound (m : SinterModule) (ρ : Cache) (s : ExecState) (n : Nat)
    (p : Pair) (ok : p.independent) :
    evalRegion m ρ (.packed p) n s =
      evalRegion m ρ (.seq (instruction (p.op.slot p.lo)) (instruction (p.op.slot p.hi))) n s := by
  simp only [Pair.independent,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,x⟩,y⟩,_⟩,_⟩,a⟩,b⟩ := ok
  have zero (l : Lane) : evalRegion m ρ (instruction (p.op.slot l)) 0 = fun _ => none := by
    cases p.op <;> simp only [Op.slot,instruction,scalar,evalRegion] <;> rfl
  rw [evalRegion,evalRegion]
  dsimp only
  cases n with
  | zero => rw [zero]; rfl
  | succ n =>
    rw [single m ρ s n p.lo p.op a]
    cases n with
    | zero => split <;> simp only [thenRun,zero,Pair.run]
    | succ n =>
      have same (v : Value) : current m (put s p.lo.dst v) = current m s := rfl
      simp only [Pair.run,Op.lanes]
      split
      · rfl
      next h =>
        have rd (v : Value) (r : VReg) (ne : r ≠ p.lo.dst) :
            rdReg (put s p.lo.dst v).regs r = rdReg s.regs r := readOther _ _ ne
        simp only [thenRun]
        rw [single m ρ _ n p.hi p.op b,same,ite_eq_right h,rd _ _ x,rd _ _ y]

private def source? : SRegion → Option SinterSlot
  | .step (.set ⟨d,.bin op x y,.compute⟩) => some (.alu op d x y)
  | .effect (.fpSimd k d x y z i) => some (.fpSimd k d x y z i)
  | _ => none

private theorem source_ok {r : SRegion} {s : SinterSlot} (h : source? r = some s) :
    instruction s = r := by
  unfold source? at h
  split at h <;> cases h <;> rfl

def adjacent? (a b : SRegion) : Option Pair := do
  select? (← source? a) (← source? b)

theorem adjacent_ok {a b : SRegion} {p : Pair} (h : adjacent? a b = some p)
    (m : SinterModule) (ρ : Cache) : evalRegion m ρ (.packed p) = evalRegion m ρ (.seq a b) := by
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ok,lo,hi⟩ := select_ok e
  funext n s
  rw [pair_sound m ρ s n p ok,lo,hi,source_ok hx,source_ok hy]

private theorem associate (x : Result) (u v : Run) :
    thenRun (thenRun x u) v = thenRun x (fun n s => thenRun (u n s) v) := by
  match x with
  | none | some (_, .returned ..) | some (_, .trapped ..) | some (_, .next _) => rfl

/-- Pair recognition cannot see a dependence through a loop parameter.
Inside a loop allow only counted maps, whose independent iterations are
already established by the counted schedule. -/
def loopContext : Analysis Bool where
  Holds _ _ _ := True
  post inside _ := inside
  invariant _ _ := true
  enter inside _ := inside
  post_ok _ _ := trivial
  initial _ _ := trivial
  inductiveStep _ _ := trivial
  enter_ok _ _ := trivial

/-- A lifted block is right-associated. Keep the entire continuation
outside the pack, even when it terminates the current block. -/
def schedule : RegionPass loopContext where
  rule
    | false, .seq a (.seq b rest) => (adjacent? a b).map fun p => .seq (.packed p) rest
    | false, .seq a b => (adjacent? a b).map SRegion.packed
    | _, .counted l => Sinter.Foundry.ExoSchedule.simd (.counted l)
    | _, _ => none
  sound := by
    intro _ ρ s r r' h _ m n
    split at h
    · obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [evalRegion,adjacent_ok hp]
      simp only [evalRegion]
      exact associate ..
    · obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [adjacent_ok hp]
    · exact congrFun (congrFun (Sinter.Foundry.ExoSchedule.simd.sound h m ρ) n) s
    · contradiction

end Packed

/-- Strip-mine scalar counted maps by two and pack adjacent arithmetic
in one bottom-up traversal. The scalar tail executes exactly n % 2 times. -/
def autoVectorizeRegion (r : SRegion) : SRegion :=
  Packed.schedule.visit false r

theorem autoVectorize_sound (m : SinterModule) (r : SRegion) (ρ : Cache) (n : Nat)
    (s : ExecState) :
    evalRegion m ρ (autoVectorizeRegion r) n s = evalRegion m ρ r n s := by
  exact Packed.schedule.visit_sound m r false ρ n s trivial

end Sinter.Core
