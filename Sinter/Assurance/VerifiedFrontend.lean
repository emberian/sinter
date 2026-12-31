/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
import Sinter.Assurance.FrontendMasked
import Sinter.Assurance.FrontendNatRange

/-! Integration checks at the actual CPS boundary. These also exercise
name lookup, the two distinct major positions, beta application, and the
scalar interpreter independently of the extended numeric ANF relation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance
open Frontend Perceus

def intTerm (k : Eliminator) (negative : Bool) (n : Nat) : KExpr :=
  let ty := KExpr.const (.mkSimple "Nat") []
  let motive := KExpr.lam .anonymous (.const (.mkSimple "Int") []) ty
  let x := call (.mkStr2 "Int" (if negative then "negSucc" else "ofNat")) [] [.lit (.natVal n)]
  let pos := KExpr.lam .anonymous ty (.lit (.natVal 42))
  let neg := KExpr.lam .anonymous ty (.bvar 0)
  elimExpr "Int" k [.succ .zero] motive x pos neg []

theorem int_source (E : KEnv) (k : Eliminator) (n : Nat) :
    CicEval E [] (intTerm k true n) (.nat n) ∧
    CicEval E [] (intTerm k false n) (.nat 42) := by
  constructor
  · exact .intElim (z := .negSucc n)
      (.prim (.keep (.nat n) .nil) (.intNegSucc n)) (.nat n)
  · exact .intElim (z := .ofNat n)
      (.prim (.keep (.nat n) .nil) (.intOfNat n)) (.nat 42)

def intBody := (intRule (.var 0) 1 2 3 (.ret (.scalar 42)) (.ret (.var 3))).code

theorem int_negative (E : KEnv) (c : Representation) (k : Eliminator) (n : Nat) :
    CicEval E [] (intTerm k true n) (.nat n) ∧
    Runs [(0,integer (.negSucc n))] intBody (.done (natural n)) := by
  let s : Site := ⟨E,[],intTerm k true n,.nat n,c,[(0,integer (.negSucc n))],.done (natural n)⟩
  apply (intRule (.var 0) 1 2 3 (.ret (.scalar 42)) (.ret (.var 3))).simulation (s := s)
  let ty := KExpr.const (.mkSimple "Nat") []
  refine ⟨k,[.succ .zero],.lam .anonymous (.const (.mkSimple "Int") []) ty,
    call (.mkStr2 "Int" "negSucc") [] [.lit (.natVal n)],
    .lam .anonymous ty (.lit (.natVal 42)),.lam .anonymous ty (.bvar 0),[],.negSucc n,
    rfl,.prim (.keep (.nat n) .nil) (.intNegSucc n),.nat n,rfl,rfl,by decide,?_⟩
  simp [s,intFrame]
  exact .ret (by simp [evalPureAtom,lookup_bind])

def runFrontend (e : KExpr) (operational : Bool) : Option UInt64 := do
  let (body,st) ← (EraseM.lowerExprCps 64 [] [] e (fun a => pure (.ret a))).run
    {env := {},allowPartial := operational} |>.toOption
  let some (.scalar n) := evalPureExp 128 st.outFuncs.toList [] [] body | none
  some n

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65536 in
theorem production_int :
    runFrontend (intTerm .cases true 0) true = some 0 ∧
    runFrontend (intTerm .inductionRec true 76) false = some 76 ∧
    runFrontend (intTerm .majorFirst false 37) true = some 42 ∧
    runFrontend (intTerm .cases true (2^61-1)) false = some (2^61-1 : Nat).toUInt64 := by decide +kernel

def wrongTagRead : AnfExp :=
  .cases 0 [.mk 0 false [2] (.ret (.scalar 42)), .mk 1 false [3] (.ret (.var 3))] none

/-- #tooth. -1 is an immediate, while a boxed negative has the bigNeg
storage tag. Neither can be destructured as constructor #1 with one Nat. -/
theorem tooth_int_cases_heap_tag :
    CicEval {} [] (intTerm .cases true 0) (.nat 0) ∧
    evalPureExp 12 [] [(0,integer (-1))] [] intBody = some (.scalar 0) ∧
    evalPureExp 12 [] [(0,integer (-1))] [] wrongTagRead = none ∧
    evalPureExp 12 [] [(0,integer (Int.negSucc (2^128)))] [] wrongTagRead = none := by
  exact ⟨(int_source _ _ _).1,rfl,rfl,by
    simp [wrongTagRead,evalPureExp,integer,boxed,PureEnv.lookup?,findMatchingPureAlt,bigNegObjTag]⟩


private def wordLit (ty : String) (n : Nat) : KExpr :=
  call (.mkStr2 ty "ofNat") [] [.lit (.natVal n)]

private def wrapped (ty : String) (w : Nat) :=
  call (.mkStr2 ty "add") [] [wordLit ty (2^w-1),wordLit ty 3]

private def sumToFive :=
  let ty := KExpr.const (.mkSimple "Nat") []
  let step := KExpr.lam .anonymous ty (.lam .anonymous ty
    (call (.mkStr2 "Nat" "add") [] [.bvar 0,.bvar 1]))
  elimExpr "Nat" .inductionRec [.succ .zero] (.lam .anonymous ty ty)
    (.lit (.natVal 6)) (.lit (.natVal 0)) step []

private def arraySetGet :=
  let ty := KExpr.const (.mkSimple "Nat") []
  let arr := call (.mkStr2 "Array" "replicate") [.zero] [ty,.lit (.natVal 3),.lit (.natVal 9)]
  let ix := KExpr.lit (.natVal 1)
  let updated := call (.mkStr2 "Array" "set") [.zero] [ty,arr,ix,.lit (.natVal 71),.sort .zero]
  call (.mkStr2 "Array" "get") [.zero] [ty,updated,ix]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
theorem production_data :
    runFrontend (wrapped "UInt8" 8) false = some 2 ∧
    runFrontend (wrapped "UInt16" 16) true = some 2 ∧
    runFrontend (wrapped "UInt32" 32) false = some 2 ∧
    runFrontend sumToFive false = some 15 ∧
    runFrontend sumToFive true = some 15 ∧
    runFrontend (elimExpr "Bool" .cases [] (.sort .zero) (.const (.mkStr2 "Bool" "true") [])
      (.lit (.natVal 8)) (.lit (.natVal 13)) []) true = some 13 ∧
    runFrontend arraySetGet false = some 71 ∧
    runFrontend (call (.mkStr2 "String" "utf8ByteSize") [] [.lit (.strVal "aβ🌒")]) false =
      some 7 := by decide +kernel

private def closureCall (dom : KExpr) : KExpr :=
  let nat := KExpr.const (.mkSimple "Nat") []
  let ty := KExpr.forallE .anonymous dom (.forallE .anonymous nat nat)
  let fn := KExpr.lam .anonymous dom (.lam .anonymous nat (.bvar 0))
  .letE .anonymous ty fn (KExpr.mkApps (.bvar 0)
    [.const (.mkStr2 "True" "intro") [], .lit (.natVal 73)])

set_option maxRecDepth 32768 in
/-- #tooth. The export omits True.intro. A lifted proof lambda still
    consumes a dummy slot before the live Nat. Forcing the same missing
    name at a computational domain must continue to fail. -/
theorem tooth_closure_proof_slot :
    runFrontend (closureCall (.const (.mkSimple "True") [])) false = some 73 ∧
    runFrontend (closureCall (.const (.mkSimple "Nat") [])) false = none := by
  decide +kernel

end Sinter.Assurance
