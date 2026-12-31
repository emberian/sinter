/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarLoopStride

/-! Two different computed recurrences, sharing one source and machine
analyzer. No instruction sequence, register assignment or jump offset is
provided by either proof. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000
namespace Sinter.Assurance.Lowering.ScalarFlow.Loop.Examples
open Ir Perceus Generate

private def guardBody (action : AnfExp) := AnfExp.ifScalar (.var 2) action (.ret (.var 3))

def counted (action : AnfExp) : AnfModule := ⟨[{
  name := "counted",params := [(0,.owned),(1,.owned)]
  signature := .scalars [0,1,2,3,4,5,6] true
  body := .jp 7 [2,3] (guardBody action)
    (.jmp 7 [.var 0,.var 1])}],0⟩

private def addStep (step decrement : UInt64) := AnfExp.letVal 4
  (.prim .sub64 (.var 2) (.scalar decrement))
  (.letVal 5 (.prim .add (.var 3) (.scalar step)) (.jmp 7 [.var 4,.var 5]))

def linear (step : UInt64) (decrement : UInt64 := 1) :=
  counted (addStep step decrement)

def mixed := counted (.letVal 4 (.prim .sub64 (.var 2) (.scalar 1))
  (.letVal 5 (.prim .bitAnd (.var 2) (.scalar 255))
    (.letVal 6 (.prim .bitXor (.var 3) (.var 5)) (.jmp 7 [.var 4,.var 6]))))

def formula := Term.bin .bitXor (.arg 1) (.bin .bitAnd (.arg 0) (.lit 255))

/-- Production specialization freshens both inputs and introduces an
outer return join. Check the transformed program directly. -/
def optimizedSource (p : AnfModule) := (Frontend.Specialize.compileAnf p).1

def Compiled (p : AnfModule) (x y v : UInt64) :=
  (∃ k, evalPureModule k p [.scalar x,.scalar y] = some (.scalar v)) ∧
  (Frontend.Specialize.compileAnf p).2 = perceusCompileModule (optimizedSource p) ∧
  Verified (optimizedSource p) [x,y] v

theorem compiled {p : AnfModule} {x y v : UInt64}
    (proof : Verified (optimizedSource p) [x,y] v) : Compiled p x y v :=
  ⟨(Frontend.Specialize.compileAnf_pure_sound p {} _ _).mpr proof.2.2.2.1,rfl,proof⟩

theorem inferred : (stride 48 (optimizedSource (linear 17))).map Subtype.val = some 17 := by witness_refl

theorem verified (x y : UInt64) (fit : x.toNat*17+y.toNat < 2^63) :
    Compiled (linear 17) x y (x*17+y) :=
  compiled (stride_sound inferred x y (by omega) fit).2

theorem inferred_fold : (boundedFold 48 (optimizedSource mixed)).map Subtype.val = some formula := by
  witness_refl

theorem verified_fold (x y : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63) :
    Compiled mixed x y (fold formula x.toNat y) :=
  compiled (boundedFold_sound inferred_fold x y sx sy)

/-- XOR of the low bytes of the positive integers through r, for one
period of the loop. Every complete 256-step period cancels. -/
def checksum (r : Nat) : UInt64 :=
  match r % 4 with
  | 0 => r.toUInt64
  | 1 => 1
  | 2 => (r+1).toUInt64
  | _ => 0

private theorem period : ∀ i : Fin 256,
    ((i.val+1)%256).toUInt64 ^^^ checksum i.val = checksum ((i.val+1)%256) := by
  decide +kernel

private theorem low_byte (n : Nat) : n.toUInt64 &&& 255 = (n%256).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,show (255 : UInt64).toNat = 2^8-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,Nat.toUInt64_eq,UInt64.toNat_ofNat',
    Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ (2^64 : Nat)),Nat.toUInt64_eq,
    UInt64.toNat_ofNat',Nat.mod_eq_of_lt (show n%256 < 2^64 by omega)]

theorem checksum_fold (n : Nat) (seed : UInt64) :
    fold formula n seed = seed ^^^ checksum (n%256) := by
  induction n generalizing seed with
  | zero => exact UInt64.xor_zero.symm
  | succ n ih =>
    have h := period ⟨n%256,Nat.mod_lt _ (by decide)⟩
    dsimp only at h
    rw [show (n%256+1)%256 = (n+1)%256 by omega] at h
    rw [fold,ih]
    change seed ^^^ ((n+1).toUInt64 &&& 255) ^^^ checksum (n%256) = _
    rw [low_byte,UInt64.xor_assoc,h]

theorem verified_checksum (x y : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63) :
    Compiled mixed x y (y ^^^ checksum (x.toNat%256)) := by
  rw [← checksum_fold]
  exact verified_fold x y sx sy

/-- A zero decrement still gives a valid one-step transition, but
provides no well-founded induction for positive counters. -/
theorem rejects :
    (verify 48 (linear 17 0)).isSome = true ∧
    (stride 48 (linear 17 0)).isNone = true ∧
    (boundedFold 48 (linear 17 0)).isNone = true ∧
    (stride 3 (linear 17)).isNone = true := by
  exact ⟨by witness_refl,by witness_refl,by witness_refl,by witness_refl⟩

private def badBody := guardBody (addStep 17 0)
private def entry : PureEnv := [(1,.scalar 0),(0,.scalar 1)]

private theorem stuck : ∀ (n : Nat) (y : UInt64),
    evalPureExp n (linear 17 0).funcs (entry.bindMany [2,3] [.scalar 1,.scalar y])
      [⟨7,[2,3],entry,badBody⟩] badBody = none
  | 0,_ | 1,_ | 2,_ | 3,_ => rfl
  | n+4,y => stuck n (y+17)

/-- The underlying input really has no successful budget. Matching the
symbolic step without checking descent would have been insufficient. -/
theorem no_result : ∀ n, evalPureModule n (linear 17 0) [.scalar 1,.scalar 0] = none
  | 0 | 1 => rfl
  | n+2 => stuck n 0

end Sinter.Assurance.Lowering.ScalarFlow.Loop.Examples
