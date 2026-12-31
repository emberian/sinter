/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendPrograms

/-! Exact arithmetic in the compiled two-argument natural workers. Both source
semantics admit arbitrary naturals. The following proofs use the actual
production module and the argument relation of the final worker table. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 350000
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

def arithEnv : NatArith → KEnv
  | .add => addEnv
  | .sub => binary nat (op2 "Nat" "sub" (.bvar 1) (.bvar 0))
  | .mul => binary nat (op2 "Nat" "mul" (.bvar 1) (.bvar 0))

private theorem code (op : NatArith) (x y : PureVal) (k : Nat) :
    evalPureModule (k+2) (output (arithEnv op)) [x,y] =
      (RuntimeOp.numeric op.numOp).evalPure (some [x,y]) := by
  have eq : evalPureModule (k+2) (output (arithEnv op)) [x,y] =
      match (RuntimeOp.numeric op.numOp).evalPure (some [x,y]) with
      | none => none
      | some v => some v := by cases op <;> witness_refl
  rw [eq]
  cases (RuntimeOp.numeric op.numOp).evalPure (some [x,y]) <;> rfl

/-- All three actual workers support boxed operands and produce a
canonical immediate or magnitude, including saturated subtraction. -/
theorem arithmetic_run (op : NatArith) (a b k : Nat) :
    evalPureModule (k+2) (output (arithEnv op)) [.nat a,.nat b] =
      some (.nat (op.compute a b)) :=
  (code op _ _ k).trans (RuntimeOp.numeric_arithmetic op a b)

/-- The RC checker discharges ownership for the same programs, including
any allocated input and result magnitudes. -/
theorem arithmetic_rc (op : NatArith) (a b : Nat) :
    let m := output (arithEnv op)
    ∃ r h bound, (∀ k ≥ bound, RcSound.evalRcModule k (perceusCompileModule m)
      [.nat a,.nat b] = .ok (r,h)) ∧ ValRel h r (.nat (op.compute a b)) ∧ RcSound.Exact h r := by
  have checked : RcSound.accepted (output (arithEnv op)) = true := by
    cases op <;> witness_refl
  exact RcSound.sound (pureMod := output (arithEnv op))
    (rcMod := perceusCompileModule (output (arithEnv op))) checked (arithmetic_run op a b 0)

/-- Low word and equality are scalar observations even when their inputs
have multiple limbs. Use the actual entry signatures to exercise erasure,
specialization and RC insertion together. -/
def lowEnv : KEnv :=
  {decls := [.defn root [] (piE nat (constE (.mkSimple "UInt64")))
    (lam nat (call (.mkStr2 "UInt64" "ofNat") [] [.bvar 0])) none]}

def eqEnv : KEnv :=
  {decls := [.defn root [] (piE nat (piE nat (constE (.mkSimple "Bool"))))
    (lam nat (lam nat (op2 "Nat" "beq" (.bvar 1) (.bvar 0)))) none]}

def ScalarObservation (env : KEnv) (xs : List PureVal) (word : UInt64) : Prop :=
  let p := output env
  evalPureModule 3 p xs = some (.scalar word) ∧
  ∃ h bound, (∀ k ≥ bound, RcSound.evalRcModule k (perceusCompileModule p) xs =
    .ok (.scalar word,h)) ∧ RcSound.Exact h (.scalar word) ∧ ∀ i, h.getCell i = .free

private theorem observe {env : KEnv} {xs : List PureVal} {word : UInt64}
    (check : RcSound.accepted (output env) = true)
    (run : evalPureModule 3 (output env) xs = some (.scalar word)) :
    ScalarObservation env xs word := by
  obtain ⟨h,k,ev,live,_,freed⟩ := RcSound.scalar check run
  exact ⟨run,h,k,ev,live,freed⟩

theorem observe_low (a : Nat) :
    ScalarObservation lowEnv [.nat a] a.toUInt64 := by
  apply observe (by witness_refl)
  have code : evalPureModule 3 (output lowEnv) [.nat a] =
      match (RuntimeOp.numeric .low).evalPure (some [.nat a]) with
      | none => none
      | some v => evalPureExp 2 (output lowEnv).funcs [(2,v),(0,.nat a)] []
          (.letVal 4 (.prim .add (.var 2) (.scalar 0)) (.ret (.var 4))) := by witness_refl
  rw [code, RuntimeOp.numeric_low]
  change some (PureVal.scalar (a.toUInt64 + 0)) = _
  rw [UInt64.add_zero]

theorem observe_eq (a b : Nat) :
    ScalarObservation eqEnv [.nat a,.nat b] (if a = b then 1 else 0) := by
  apply observe (by witness_refl)
  have code : evalPureModule 3 (output eqEnv) [.nat a,.nat b] =
      match (RuntimeOp.numeric .eq).evalPure (some [.nat a,.nat b]) with
      | none => none
      | some v => some v := by witness_refl
  rw [code, RuntimeOp.numeric_eq]

theorem add_run (a b k : Nat) :
    evalPureModule (k+2) (output addEnv) [.nat a,.nat b] = some (.nat (a+b)) :=
  arithmetic_run .add a b k

private theorem threshold {run : Nat → Option PureVal} {answer w : PureVal}
    (zero : run 0 = none) (one : run 1 = none)
    (step : ∀ k, run (k+2) = some answer) :
    (∃ k, run k = some w) ↔ w = answer := by
  constructor
  · rintro ⟨k,ev⟩
    match k with
    | 0 => cases zero.symm.trans ev
    | 1 => cases one.symm.trans ev
    | k+2 => exact (Option.some.inj ((step k).symm.trans ev)).symm
  · rintro rfl
    exact ⟨2,step 0⟩

theorem add_fuel_iff (a b : Nat) (w : PureVal) :
    (∃ k, evalPureModule k (output addEnv) [.nat a,.nat b] = some w) ↔ w = .nat (a+b) :=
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

theorem add_simulation {a b : Nat} {vs : List PureVal}
    (args : Arguments (output addEnv).funcs [.nat a,.nat b] vs ∨
      Arguments (output addEnv).funcs [.core (.nat a),.core (.nat b)] vs) :
    ∃ w, Represents (output addEnv).funcs (.nat (a+b)) w ∧
      Represents (output addEnv).funcs (.core (.nat (a+b))) w ∧
      ∃ k, evalPureModule k (output addEnv) vs = some w := by
  rw [add_represented args]
  exact ⟨_,nat_rep _ _,.core (.nat _),(add_fuel_iff ..).mpr rfl⟩

/-- Both source events agree with the actual promoted representation. -/
theorem nat_promotion (a b : Nat) (big : 2^62 ≤ a+b) :
    let ds := (output addEnv).funcs
    let vs := [PureVal.nat a,.nat b]
    CicSemantics addEnv root ⟨[.nat a,.nat b],.nat (a+b)⟩ ∧
    CicSemantics addEnv root ⟨[.core (.nat a),.core (.nat b)],.core (.nat (a+b))⟩ ∧
    Arguments ds [.nat a,.nat b] vs ∧ Arguments ds [.core (.nat a),.core (.nat b)] vs ∧
    Represents ds (.nat (a+b)) (.nat (a+b)) ∧
    Represents ds (.core (.nat (a+b))) (.nat (a+b)) ∧
    ∀ k, evalPureModule (k+2) (output addEnv) vs = some (magnitude bigNatObjTag (a+b)) := by
  intro ds vs
  obtain ⟨math,kernel⟩ := add_sources a b
  refine ⟨math,kernel,.cons (nat_rep ds a) (.cons (nat_rep ds b) .nil),
    .cons (.core (.nat a)) (.cons (.core (.nat b)) .nil),nat_rep ds (a+b),.core (.nat (a+b)),?_⟩
  intro k
  unfold vs
  rw [add_run]
  simp [PureVal.nat,NatPayload.encode,Runtime.BigNat.limit,Nat.not_lt.mpr big,
    PureVal.ofPayload,magnitude]

/-- #tooth. The old scalar projection still refuses the carry. The
production call returns the first box with its single raw limb. -/
theorem nat_boundary :
    NumOp.add.evalSmall [2^62-1,1] = none ∧
    evalPureModule 2 (output addEnv) [.nat (2^62-1),.nat 1] =
      some (.ctor bigNatObjTag [.scalar (2^62)]) := by
  refine ⟨by decide +kernel,?_⟩
  have enc : NatPayload.encode (2^62-1+1) = .boxed [2^62] := by decide +kernel
  exact (add_run (2^62-1) 1 0).trans (congrArg (fun p => some (PureVal.ofPayload p)) enc)

end Sinter.Assurance.Erasure.Production
