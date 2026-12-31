/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendData

/-! Applications of the structural proofs to the production compiler.
All programs below are fixed. Their input values remain symbolic. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 105000
namespace Sinter.Assurance.Erasure.Production
open Frontend Perceus Cert CicErasureSim.Examples

private def calcBody : KExpr :=
  .letE .anonymous nat (op2 "Nat" "add" (.bvar 1) (.bvar 0))
    (.app (lam nat (op2 "Nat" "mul" (.bvar 0) (constE offset))) (.bvar 0))

private def raw := (eraseCone calcEnv root []).toOption.getD (0,{env := calcEnv})

private def main (m : AnfModule) := m.funcs[m.entryFunc]?.getD default

private def addCode : Prefix := fun k =>
  .letVal 3 (.runtimeCall (.numeric .add) [.var 1,.var 2]) k

private def mulCode : Prefix := fun k =>
  .letVal 4 (.directCall 1 []) (
  .letVal 5 (.runtimeCall (.numeric .mul) [.var 3,.var 4]) k)

private def operations : Prefix := fun k => addCode (mulCode k)

private theorem calc_plan (a b : Nat) :
    Emits calcEnv (erasedAnf raw) [1,2] (context [1,2] [.nat a,.nat b])
      calcBody (.nat ((a+b)*3)) operations (.var 5) [5,4,3,1,2] := by
  let d := ((erasedAnf raw).funcs[1]?).getD default
  have decl : calcEnv.findDecl? offset = some (.defn offset [] nat (num 3) none) := rfl
  have load : (erasedAnf raw).funcs[1]? = some d := by witness_refl
  have arity : d.params = [] := by witness_refl
  have code : d.body = .ret (.scalar 3) := by witness_refl
  exact .letE (f := addCode) (g := mulCode) (Δ := [3,1,2])
    (.binary (d := 3) (Θ := [1,2]) (.var (i := 1) (v := .nat a) (a := .var 1) rfl rfl) (.var (i := 0) (a := .var 2) rfl rfl)
      (.add a b) (by decide))
    (.beta (f := id) (g := mulCode) (.var (i := 0) (v := .nat (a+b)) (a := .var 3) rfl rfl)
      (.binary (d := 5) (Θ := [4,3,1,2]) (.var (i := 0) (v := .nat (a+b)) (a := .var 3) rfl rfl)
        (.call (Γ := [3,1,2]) (d := 4) (worker := d) (i := 1) decl (.immediate 3 (by decide)) load arity code (by decide))
        (.mul _ _) (by decide)))

/-- Two live binders, a shared sum, a beta redex and a delta call.
The eraser emits a separate constant worker. The simulation is transported
through the optimizer, which is free to inline that worker. -/
theorem compute (a b : Nat) {vs}
    (args : Arguments (output calcEnv).funcs [.nat a,.nat b] vs) :
    CicSemantics calcEnv root ⟨[.nat a,.nat b],.nat ((a+b)*3)⟩ ∧
    ∃ w, Represents (output calcEnv).funcs (.nat ((a+b)*3)) w ∧
      ∃ k, evalPureModule k (output calcEnv) vs = some w := by
  have arity : (main (erasedAnf raw)).params.map Prod.fst = [1,2] := by witness_refl
  have src : Invoke calcEnv [] (lam nat (lam nat calcBody)) [.nat a,.nat b] (.nat ((a+b)*3)) :=
    .bind (.bind (.done (calc_plan a b).source))
  have plan := calc_plan a b
  rw [← arity] at plan
  have result := production_math (body := lam nat (lam nat calcBody)) (e := calcBody) (ps := []) (ty := piE nat (piE nat nat))
    (st := raw) (rules := []) (d := main (erasedAnf raw))
    programs.2.2.2.1.2 rfl src args rfl rfl (by witness_refl) (by witness_refl)
    (by rw [arity]; decide) (by witness_refl) rfl plan (by witness_refl)
  exact ⟨result.1,result.2.2⟩

/-- Signed addition for all in-range operands and sums, including
negative inputs. Here the structural match is on the optimized output. -/
theorem signed (a b : Int) (ha : Fits a) (hb : Fits b) (h : Fits (a+b)) {vs}
    (args : Arguments (output signedEnv).funcs [.int a,.int b] vs) :
    CicSemantics signedEnv root ⟨[.int a,.int b],.int (a+b)⟩ ∧
    ∃ w, Represents (output signedEnv).funcs (.int (a+b)) w ∧
      ∃ k, evalPureModule k (output signedEnv) vs = some w := by
  let t := constE (.mkSimple "Int")
  let e := op2 "Int" "add" (.bvar 1) (.bvar 0)
  let m := output signedEnv
  have ps : (main m).params.map Prod.fst = [0,2] := by witness_refl
  have plan : Emits signedEnv m [0,2] (context [0,2] [.int a,.int b]) e (.int (a+b))
      (fun k => .letVal 4 (.runtimeCall (.numeric .iadd) [.var 0,.var 2]) k) (.var 4) [4,0,2] :=
    .binary (.var (i := 1) (v := .int a) (a := .var 0) rfl rfl) (.var (i := 0) (a := .var 2) rfl rfl) (.signed a b ha hb h) (by decide)
  have src : Invoke signedEnv [] (lam t (lam t e)) [.int a,.int b] (.int (a+b)) :=
    .bind (.bind (.done plan.source))
  rw [← ps] at plan
  refine ⟨.math (xs := [.int a,.int b]) (ps := []) (ty := piE t (piE t t)) rfl src,?_⟩
  exact (math_spine (m := m) (body := e) (d := main m) src args (by witness_refl) (by rw [ps]; decide)
    (by witness_refl) rfl plan (by witness_refl)).2

/-- Mutation of the two-binder mathematical rule. Keep the declaration,
binder mask, operands and their ranges, dropping only the sum bound. -/
inductive UnboundedAdd (env : KEnv) (entry : KName) : Event → Prop where
  | add {ps ty t l r a b} :
      env.findDecl? entry = some (.defn entry ps ty (lam t (lam t (op2 "Int" "add" l r))) none) →
      MathEval env [.int b,.int a] l (.int a) → MathEval env [.int b,.int a] r (.int b) →
      Fits a → Fits b →
      UnboundedAdd env entry
        ⟨mathArgs env (lam t (lam t (op2 "Int" "add" l r))) [.int a,.int b],.int (a+b)⟩

def UnboundedSimulation :=
  ∀ {env entry p rc}, ConePure env entry → compileKernelToAnf env entry = .ok (p,rc) →
    ∀ e xs, UnboundedAdd env entry e → Arguments p.funcs e.args xs →
      ∃ v, Represents p.funcs e.reply v ∧ ∃ fuel, evalPureModule fuel p xs = some v

theorem sum_fits {env ρ l r i} (ev : MathEval env ρ (op2 "Int" "add" l r) (.int i)) :
    Fits i := by
  change MathEval env ρ (.app (.app (.const (.mkStr2 "Int" "add") []) l) r) (.int i) at ev
  generalize eq : KName.mkStr2 "Int" "add" = n at ev
  cases ev with
  | signed _ _ _ _ fit => exact fit

/-- #tooth. Even with two computational formals, a well-scoped
entry and representable operands, the scalar operation can refuse
the mathematical sum. Additional evaluation fuel cannot repair it. -/
theorem tooth_signed_overflow :
    let m := output signedEnv
    let a : Int := 2^61-1
    let vs := [PureVal.scalar a.toInt64.toUInt64,.scalar 1]
    ConePure signedEnv root ∧ Accepted signedEnv ∧
    UnboundedAdd signedEnv root ⟨[.int a,.int 1],.int (a+1)⟩ ∧
    Arguments m.funcs [.int a,.int 1] vs ∧
    ∀ k, evalPureModule k m vs = none := by
  let t := constE (.mkSimple "Int")
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,CicErasureSim.checkRules_sound rfl⟩,
    programs.2.2.1,.add (ps := []) (ty := piE t (piE t t)) (t := t) (a := 2^61-1) (b := 1)
      (l := .bvar 1) (r := .bvar 0) rfl (.var rfl) (.var rfl)
      (by unfold Fits; decide) (by unfold Fits; decide),
    .cons (.int _) (.cons (.int _) .nil),?_⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    trivial
  · intro k
    match k with
    | 0 | 1 | _+2 => witness_refl

/-- This counterexample uses neither erased parameters nor joins.
The scalar interpreter’s signed limit alone contradicts unbounded addition. -/
theorem signed_obstruction : ¬ UnboundedSimulation := by
  intro sound
  obtain ⟨cone,ok,call,args,fail⟩ := tooth_signed_overflow
  obtain ⟨w,_,k,run⟩ := sound cone ok.2 _ _ call args
  have bad := (fail k).symm.trans run
  cases bad

private def predCode : AnfExp :=
  .letVal 2 (.runtimeCall (.numeric .lt) [.scalar 0,.var 0])
    (.ifScalar (.var 2)
      (.letVal 4 (.runtimeCall (.numeric .sub) [.var 0,.scalar 1]) (.ret (.var 4)))
      (.ret (.scalar 3)))

private theorem pred_step (ds : Table) (w v : UInt64)
    (lt : (RuntimeOp.numeric .lt).evalPure (some [.scalar 0,.scalar w]) = some (.scalar 1))
    (sub : (RuntimeOp.numeric .sub).evalPure (some [.scalar w,.scalar 1]) = some (.scalar v)) :
    evalPureExp 4 ds [(0,.scalar w)] [] predCode = some (.scalar v) := by
  simp [predCode,evalPureExp,evalPureRhs,evalPureAtoms,evalPureAtom,PureEnv.bind,PureEnv.lookup?,lt,sub]

private theorem pred_succ (n : Nat) (h : n+1 < 2^62) :
    evalPureModule 4 (output predEnv) [.nat (n+1)] = some (.nat n) := by
  have code (w : PureVal) : evalPureModule 4 (output predEnv) [w] =
      evalPureExp 4 (output predEnv).funcs [(0,w)] [] predCode := by witness_refl
  have eq (k : Nat) (hk : k < 2^62) : PureVal.nat k = .scalar k.toUInt64 := by
    simp [PureVal.nat,NatPayload.encode,Runtime.BigNat.limit,hk,PureVal.ofPayload]
  have word : (n+1) % 18446744073709551616 = n+1 := Nat.mod_eq_of_lt (by omega)
  have run : evalPureExp 4 (output predEnv).funcs [(0,.scalar (n+1).toUInt64)] [] predCode =
      some (.scalar n.toUInt64) := by
    apply pred_step
    · simp [RuntimeOp.evalPure,PureVal.payload?,NumOp.evalPayload,PureVal.ofPayload,
        NumOp.evalSmall,NumOp.arity,guard,word]
    · have sub := RuntimeOp.numeric_arithmetic .sub (n+1) 1
      change (RuntimeOp.numeric .sub).evalPure (some [.nat (n+1),.nat 1]) = some (.nat n) at sub
      rw [eq _ h,eq n (by omega)] at sub
      exact sub
  have step (ds : Table) (run : evalPureExp 4 ds [(0,.scalar (n+1).toUInt64)] [] predCode =
      some (.scalar n.toUInt64)) : evalPureExp 4 ds [(0,.nat (n+1))] [] predCode = some (.nat n) := by
    rw [eq _ h,eq n (by omega)]
    exact run
  exact (code _).trans (step _ run)

/-- The two cases consume the same single runtime argument. The
successor payload occupies the predecessor slot of the selected arm. -/
theorem nat_cases (n : Nat) (small : n < 2^62) :
    let r := if n = 0 then 3 else n-1
    CicSemantics predEnv root ⟨[.core (.nat n)],.core (.nat r)⟩ ∧
    Arguments (output predEnv).funcs [.core (.nat n)] [.nat n] ∧
    Represents (output predEnv).funcs (.core (.nat r)) (.nat r) ∧
    evalPureModule 4 (output predEnv) [.nat n] = some (.nat r) := by
  let fn := ((CicErasureSim.decode predEnv (.const root [])).toOption.getD ⟨.erased,[]⟩)
  refine ⟨.kernel (fuel := 24) (us := []) (xs := [.nat n]) (fn := fn) rfl rfl ?_,
    .cons (.core (.nat _)) .nil,.core (.nat _),?_⟩
  · cases n <;> witness_refl
  · cases n with
    | zero => witness_refl
    | succ n => exact pred_succ n small

/-- The recursive join passes scope and simulates the source recursor
at this input with the same argument ABI. -/
theorem recursor :
    ∃ p rc, compileKernelToAnf digitsEnv digitsName = .ok (p,rc) ∧
      CicSemantics digitsEnv digitsName ⟨[.core (.nat 4)],.core (.nat 10123)⟩ ∧
      Arguments p.funcs [.core (.nat 4)] [.scalar 4] ∧
      Represents p.funcs (.core (.nat 10123)) (.scalar 10123) ∧
      evalPureModule 128 p [.scalar 4] = some (.scalar 10123) ∧ PureWf p := by
  obtain ⟨p,rc,h,run,wf,_⟩ := tooth_recursive_join.2
  let fn := ((CicErasureSim.decode digitsEnv (.const digitsName [])).toOption.getD ⟨.erased,[]⟩)
  refine ⟨p,rc,h,.kernel (fuel := 32) (us := []) (xs := [.nat 4]) (fn := fn) rfl rfl ?_,
    .cons (.core (.nat _)) .nil,.core (.nat _),run,wf⟩
  witness_refl

end Sinter.Assurance.Erasure.Production
