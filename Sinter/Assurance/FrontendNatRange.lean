/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendPrograms

/-! Exact domain of the compiled two-argument natural addition. Both source
semantics admit arbitrary naturals. The following proofs use the actual
production module and the argument relation of the final worker table. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 125000
namespace Sinter.Assurance.Erasure.Production
open Frontend Perceus Cert CicErasureSim.Examples

def addEnv := binary nat (op2 "Nat" "add" (.bvar 1) (.bvar 0))

theorem add_compiles : ConePure addEnv root ∧ Accepted addEnv := by
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,CicErasureSim.checkRules_sound rfl⟩,
    accept (by decide +kernel)⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    trivial

theorem add_sources (a b : Nat) :
    CicSemantics addEnv root ⟨[.nat a,.nat b],.nat (a+b)⟩ ∧
    CicSemantics addEnv root ⟨[.core (.nat a),.core (.nat b)],.core (.nat (a+b))⟩ := by
  let e := op2 "Nat" "add" (.bvar 1) (.bvar 0)
  let fn := (CicErasureSim.decode addEnv (.const root [])).toOption.getD ⟨.erased,[]⟩
  refine ⟨.math (ps := []) (ty := piE nat (piE nat nat)) (body := lam nat (lam nat e))
    (xs := [.nat a,.nat b]) rfl (.bind (.bind (.done (.add (.var rfl) (.var rfl))))),
    .kernel (fn := fn) (xs := [.nat a,.nat b]) (fuel := 16) (us := []) rfl rfl ?_⟩
  witness_refl

private theorem code (x y : PureVal) (k : Nat) :
    evalPureModule (k+2) (output addEnv) [x,y] =
      (RuntimeOp.numeric .add).evalPure (some [x,y]) := by
  let op := (RuntimeOp.numeric .add).evalPure (some [x,y])
  have eq : evalPureModule (k+2) (output addEnv) [x,y] =
      match op with
      | none => none
      | some v => some v := by witness_refl
  rw [eq]
  change _ = op
  cases op <;> rfl

/-- Every sufficient fuel gives the same answer, including failure on
a boxed input or a sum requiring promotion. -/
theorem add_run (a b k : Nat) :
    evalPureModule (k+2) (output addEnv) [.nat a,.nat b] =
      if a+b < 2^62 then some (.nat (a+b)) else none := by
  rw [code]
  by_cases small : a+b < 2^62
  · obtain ⟨w,r,h⟩ := (Binary.add a b small).eval (nat_rep [] a) (nat_rep [] b)
    rw [h,nat_unique r,ite_eq_left small]
  rw [ite_eq_right small]
  unfold PureVal.nat NatPayload.encode Runtime.BigNat.limit
  split <;> rename_i ha <;> split <;> rename_i hb
  · have ea : a.toUInt64.toNat = a := Nat.mod_eq_of_lt (by change a < 2^64; omega)
    have eb : b.toUInt64.toNat = b := Nat.mod_eq_of_lt (by change b < 2^64; omega)
    simp [PureVal.ofPayload,RuntimeOp.evalPure,NumOp.evalSmall,NumOp.arity,guard,ea,eb,small]
  all_goals rfl

private theorem threshold {run : Nat → Option PureVal} {a b : Nat} {w : PureVal}
    (zero : run 0 = none) (one : run 1 = none)
    (step : ∀ k, run (k+2) = if a+b < 2^62 then some (.nat (a+b)) else none) :
    (∃ k, run k = some w) ↔ a+b < 2^62 ∧ w = .nat (a+b) := by
  constructor
  · rintro ⟨k,ev⟩
    match k with
    | 0 => cases zero.symm.trans ev
    | 1 => cases one.symm.trans ev
    | k+2 =>
      rw [step] at ev
      split at ev
      next small => exact ⟨small,(Option.some.inj ev).symm⟩
      · contradiction
  · rintro ⟨small,rfl⟩
    exact ⟨2,(step 0).trans (ite_eq_left small)⟩

theorem add_fuel_iff (a b : Nat) (w : PureVal) :
    (∃ k, evalPureModule k (output addEnv) [.nat a,.nat b] = some w) ↔
      a+b < 2^62 ∧ w = .nat (a+b) :=
  threshold (run := fun k => evalPureModule k (output addEnv) [.nat a,.nat b])
    (by witness_refl) (by witness_refl) (add_run a b)

theorem add_represented {ds : Table} {a b : Nat} {vs : List PureVal}
    (args : Arguments ds [.nat a,.nat b] vs ∨
      Arguments ds [.core (.nat a),.core (.nat b)] vs) :
    vs = [.nat a,.nat b] := by
  rcases args with args | args
  · cases args with
    | cons x rest =>
      cases rest with
      | cons y tail => cases tail; rw [nat_unique x,nat_unique y]
  · cases args with
    | cons x rest =>
      cases rest with
      | cons y tail =>
        cases tail
        cases x with
        | core rx => cases y with
          | core ry => cases rx; cases ry; rfl

theorem add_simulation {a b : Nat} {vs : List PureVal} (small : a+b < 2^62)
    (args : Arguments (output addEnv).funcs [.nat a,.nat b] vs ∨
      Arguments (output addEnv).funcs [.core (.nat a),.core (.nat b)] vs) :
    ∃ w, Represents (output addEnv).funcs (.nat (a+b)) w ∧
      Represents (output addEnv).funcs (.core (.nat (a+b))) w ∧
      ∃ k, evalPureModule k (output addEnv) vs = some w := by
  rw [add_represented args]
  exact ⟨_,nat_rep _ _,.core (.nat _),(add_fuel_iff ..).mpr ⟨small,rfl⟩⟩

/-- Both event constructors admit the same represented inputs and
output even when promotion is required. No fuel suffices then. -/
theorem tooth_nat_promotion (a b : Nat) (big : 2^62 ≤ a+b) :
    let ds := (output addEnv).funcs
    let vs := [PureVal.nat a,.nat b]
    CicSemantics addEnv root ⟨[.nat a,.nat b],.nat (a+b)⟩ ∧
    CicSemantics addEnv root ⟨[.core (.nat a),.core (.nat b)],.core (.nat (a+b))⟩ ∧
    Arguments ds [.nat a,.nat b] vs ∧ Arguments ds [.core (.nat a),.core (.nat b)] vs ∧
    Represents ds (.nat (a+b)) (.nat (a+b)) ∧
    Represents ds (.core (.nat (a+b))) (.nat (a+b)) ∧
    ∀ k, evalPureModule k (output addEnv) vs = none := by
  intro ds vs
  obtain ⟨math,kernel⟩ := add_sources a b
  refine ⟨math,kernel,.cons (nat_rep ds a) (.cons (nat_rep ds b) .nil),
    .cons (.core (.nat a)) (.cons (.core (.nat b)) .nil),nat_rep ds (a+b),.core (.nat (a+b)),?_⟩
  intro k
  cases h : evalPureModule k (output addEnv) vs with
  | none => rfl
  | some w => exact False.elim (Nat.not_lt.mpr big ((add_fuel_iff a b w).mp ⟨k,h⟩).1)

private theorem refused (a b : Nat) (big : 2^62 ≤ a+b) : ¬ FrontendCicErasureSound := by
  intro sound
  obtain ⟨cone,_,compiled⟩ := add_compiles
  obtain ⟨_,kernel,_,args,_,_,fail⟩ := tooth_nat_promotion a b big
  obtain ⟨_,_,k,run⟩ := (sound.erase cone compiled).2.2 _ _ kernel args
  cases (fail k).symm.trans run

/-- Two small operands reaching the first boxed natural. -/
theorem nat_obstruction : ¬ FrontendCicErasureSound := refused (2^62-1) 1 (by decide)

end Sinter.Assurance.Erasure.Production
