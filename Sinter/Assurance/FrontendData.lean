/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendBoundary
import Sinter.Assurance.FrontendMath
import Sinter.Assurance.FrontendSpine

/-! Composition at the production module boundary. Source events use the
representation table of the final module throughout specialization. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Erasure
open Frontend Perceus Cert

variable {env : KEnv} {name : KName} {p rc : AnfModule}
  {xs : List BoundaryValue} {vs : List PureVal} {reply : BoundaryValue}

/-- The code of a worker is accounted for by a structural certificate.
This checks the arity of each direct call against the same final table. -/
def Worker (env : KEnv) (m : AnfModule) (d : AnfFunDecl) :=
  ∃ c e v f a Δ, Emits env m (d.params.map Prod.fst) c e v f a Δ ∧ d.body = f (.ret a)

theorem workers_wf (compiled : compileKernelToAnf env name = .ok (p,rc))
    (workers : ∀ d ∈ p.funcs, Worker env p d) {d : AnfFunDecl}
    (entry : p.funcs[p.entryFunc]? = some d) : PureScope p := by
  refine ⟨(List.getElem?_eq_some_iff.mp entry).choose,fun w hw => ⟨hygienic compiled w hw,?_⟩⟩
  obtain ⟨_,_,_,_,_,_,plan,eq⟩ := workers w hw
  rw [eq]
  exact plan.scope.2.2 _ (by rw [Syntax.body]; exact plan.scope.2.1)

private theorem live_slots (xs : List BoundaryValue) :
    mathSlots (List.replicate xs.length false) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons x) ih

/-- Replay a fully computational telescope at the pre-specialization table.
The same argument vector is used by the source substitution and the ABI.
The assumptions identify only syntactic output, the source invocation
and the argument relation. There is no target evaluation premise. -/
theorem production_math {ps ty body e u f a Δ rules st d}
    (compiled : compileKernelToAnf env name = .ok (p,rc))
    (decl : env.findDecl? name = some (.defn name ps ty body none))
    (source : Invoke env [] body xs reply) (args : Arguments p.funcs xs vs)
    (live : invokeMask env [] body = List.replicate xs.length false)
    (checked : verifyAllCsimps env = .ok rules) (erased : eraseCone env name rules = .ok st)
    (entry : (erasedAnf st).funcs[(erasedAnf st).entryFunc]? = some d)
    (nd : (d.params.map Prod.fst).Nodup) (arity : d.params.length = xs.length)
    (strip : peel xs.length body = some e)
    (plan : Emits env (erasedAnf st) (d.params.map Prod.fst)
      (context (d.params.map Prod.fst) xs) e u f a Δ)
    (code : d.body = f (.ret a)) :
    CicSemantics env name ⟨mathArgs env body xs,reply⟩ ∧ rc = perceusCompileModule p ∧
    ∃ w, Represents p.funcs reply w ∧ ∃ k, evalPureModule k p vs = some w := by
  obtain ⟨rs,t,hc,he,opt,owned⟩ := frontendStages env name p rc compiled
  rw [checked] at hc
  cases hc
  rw [erased] at he
  cases he
  obtain ⟨_,w,rel,run⟩ := math_spine source args entry nd arity strip plan code
  refine ⟨.math (xs := xs) decl (by rw [live,live_slots]; exact source),owned,w,rel,?_⟩
  rw [opt]
  exact (Frontend.Specialize.compileAnf_pure_sound _ _ _ _).mp run

theorem append_argument {ds x y} (h : Arguments ds xs vs) (r : Represents ds x y) :
    Arguments ds (xs ++ [x]) (vs ++ [y]) := by
  induction xs generalizing vs with
  | nil => cases h; exact .cons r .nil
  | cons _ _ ih =>
    cases h with
    | cons head tail => exact .cons head (ih tail)

theorem read_argument {ds x} {i : Nat} (h : Arguments ds xs vs) (got : xs[i]? = some x) :
    ∃ y, vs[i]? = some y ∧ Represents ds x y := by
  induction xs generalizing vs i with
  | nil => simp at got
  | cons _ _ ih =>
    cases h with
    | cons head tail =>
      cases i with
      | zero => cases got; exact ⟨_,rfl,head⟩
      | succ i => exact ih (vs := _) (i := i) tail got

theorem replace_argument {ds x y} (h : Arguments ds xs vs) (r : Represents ds x y) (i : Nat) :
    Arguments ds (xs.set i x) (vs.set i y) := by
  induction xs generalizing vs i with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons head tail =>
      cases i with
      | zero => exact .cons r tail
      | succ i => exact .cons head (ih tail i)

namespace Production
open CicErasureSim.Examples

def root := KName.mkSimple "entry"

def output (E : KEnv) : AnfModule :=
  ((compileKernelToAnf E root).toOption.map Prod.fst).getD ⟨[],0⟩

def accepts (E : KEnv) : Bool :=
  (compileKernelToAnf E root).toOption.isSome &&
    decide ((output E).entryFunc < (output E).funcs.length) && bodies (output E) &&
    (output E).funcs.all scalarDecl

def Accepted (E : KEnv) :=
  PureWf (output E) ∧ compileKernelToAnf E root = .ok (output E,perceusCompileModule (output E))

theorem accept {E : KEnv} (ok : accepts E = true) : Accepted E := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  have success := ok.1.1.1
  cases h : compileKernelToAnf E root with
  | error => rw [h] at success; contradiction
  | ok out =>
    obtain ⟨m,r⟩ := out
    have hp : output E = m := by rw [output,h]; rfl
    rw [hp] at ok
    unfold Accepted
    rw [hp]
    exact ⟨⟨(scoped_iff h).mpr ⟨ok.1.1.2,ok.1.2⟩,ok.2⟩,by rw [← (parameters h).1,h]⟩

def optBody := call (.mkStr2 "Option" "casesOn") [one,one]
  [nat,lam (opt one nat) nat,.bvar 0,num 5,lam nat (.bvar 0)]
def unary (ty body : KExpr) : KEnv :=
  {decls := [optionBlock,.defn root [] (piE ty nat) (lam ty body) none]}
def optEnv := unary (opt one nat) optBody
def binary (ty body : KExpr) : KEnv :=
  {decls := [.defn root [] (piE ty (piE ty ty)) (lam ty (lam ty body)) none]}
def op2 (name op : String) (a b : KExpr) := call (.mkStr2 name op) [] [a,b]
def signedEnv := binary (constE (.mkSimple "Int")) (op2 "Int" "add" (.bvar 1) (.bvar 0))
def offset := KName.mkSimple "offset"
def calcEnv : KEnv :=
  let e := KExpr.letE .anonymous nat (op2 "Nat" "add" (.bvar 1) (.bvar 0))
    (.app (lam nat (op2 "Nat" "mul" (.bvar 0) (constE offset))) (.bvar 0))
  {decls := (binary nat e).decls ++ [.defn offset [] nat (num 3) none]}
def sizeEnv := unary (constE (.mkSimple "String")) (call (.mkStr2 "String" "utf8ByteSize") [] [.bvar 0])
def arr := KExpr.app (constE (.mkSimple "Array")) nat
def pushEnv : KEnv :=
  {decls := [.defn root [] (piE arr (piE nat arr))
    (lam arr (lam nat (call (.mkStr2 "Array" "push") [one] [nat,.bvar 1,.bvar 0]))) none]}
def predEnv := unary nat (elimExpr "Nat" .cases [one] (lam nat nat) (.bvar 0)
    (num 3) (lam nat (.bvar 0)) [])

def someEnv : KEnv :=
  {decls := [optionBlock,.defn root [] (piE nat (opt one nat))
    (lam nat (call someName [one] [nat,.bvar 0])) none]}

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

theorem programs :
    Accepted optEnv ∧ Accepted someEnv ∧ Accepted signedEnv ∧ Accepted calcEnv ∧
    Accepted sizeEnv ∧ Accepted pushEnv ∧ Accepted predEnv := by
  refine ⟨accept ?_,accept ?_,accept ?_,accept ?_,accept ?_,accept ?_,accept ?_⟩ <;> decide +kernel

private def header (E : KEnv) :=
  ((CicErasureSim.decode E (.const root [])).toOption.getD ⟨.erased,[]⟩)

/-- A payload need not be a scalar. Both production programs use the
same constructor tag and the payload survives the case binder intact. -/
theorem pack_some {v : CicErasureSim.CicVal} {w : PureVal}
    (arg : CicErasureSim.Related (output someEnv).funcs v w) :
    let ev : Event := ⟨[.core v],.core (.indCtor 1 1 [v])⟩
    CicSemantics someEnv root ev ∧ Arguments (output someEnv).funcs ev.args [w] ∧
    Represents (output someEnv).funcs ev.reply (.ctor 1 [w]) ∧
    evalPureModule 12 (output someEnv) [w] = some (.ctor 1 [w]) := by
  refine ⟨.kernel (fuel := 40) (us := []) (xs := [v]) (fn := header someEnv) rfl rfl ?_,
    .cons (.core arg) .nil,.core (.box (.cons arg .nil)),?_⟩ <;> witness_refl

theorem cases_some {v : CicErasureSim.CicVal} {w : PureVal}
    (arg : CicErasureSim.Related (output optEnv).funcs v w) :
    let ev : Event := ⟨[.core (.indCtor 1 1 [v])],.core v⟩
    CicSemantics optEnv root ev ∧ Arguments (output optEnv).funcs ev.args [.ctor 1 [w]] ∧
    Represents (output optEnv).funcs ev.reply w ∧
    evalPureModule 12 (output optEnv) [.ctor 1 [w]] = some w := by
  refine ⟨.kernel (fuel := 40) (us := []) (xs := [.indCtor 1 1 [v]]) (fn := header optEnv) rfl rfl ?_,
    .cons (.core (.box (.cons arg .nil))) .nil,.core arg,?_⟩ <;> witness_refl

theorem cases_none :
    let ev : Event := ⟨[.core (.indCtor 0 1 [])],.core (.nat 5)⟩
    CicSemantics optEnv root ev ∧ Arguments (output optEnv).funcs ev.args [.scalar 0] ∧
    Represents (output optEnv).funcs ev.reply (.scalar 5) ∧
    evalPureModule 12 (output optEnv) [.scalar 0] = some (.scalar 5) := by
  refine ⟨.kernel (fuel := 40) (us := []) (xs := [.indCtor 0 1 []]) (fn := header optEnv) rfl rfl ?_,
    .cons (.core (.enum _ _)) .nil,.core (.nat _),?_⟩ <;> witness_refl

/-- Strings are measured in UTF-8 bytes. Neither stage source relation
has a reduction rule for this primitive, so the input/output relation
and the executable program are stated directly. -/
theorem utf8_size (s : String) (small : s.toUTF8.data.toList.length < 2^62)
    (args : Arguments (output sizeEnv).funcs [.string s] vs) :
    ∃ w, Represents (output sizeEnv).funcs (.nat s.toUTF8.data.toList.length) w ∧
      evalPureModule 8 (output sizeEnv) vs = some w := by
  cases args with
  | cons arg rest =>
    cases rest
    cases arg
    refine ⟨_,.nat _,?_⟩
    rw [ite_eq_left small]
    have ev : evalPureModule 8 (output sizeEnv)
        [.array (s.toUTF8.data.toList.map fun b => .scalar b.toUInt64)] =
        some (PureVal.scalar (s.toUTF8.data.toList.map fun b => PureVal.scalar b.toUInt64).length.toUInt64) := by
      witness_refl
    rw [List.length_map] at ev
    exact ev

/-- Array elements may themselves be arrays, strings or represented
closures. No equality test on elements is used. -/
theorem array_push {x : BoundaryValue}
    (args : Arguments (output pushEnv).funcs [.array xs,x] vs) :
    ∃ w, Represents (output pushEnv).funcs (.array (xs ++ [x])) w ∧
      evalPureModule 8 (output pushEnv) vs = some w := by
  cases args with
  | cons array more =>
    cases array with
    | array values =>
      cases more with
      | cons val rest =>
        cases rest
        refine ⟨_,.array (append_argument values val),?_⟩
        witness_refl

end Production
end Sinter.Assurance.Erasure
