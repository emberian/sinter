/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr

namespace Sinter.Frontend
open Sinter.Perceus

private def runPrim (op : BuiltinPrim) (xs : List UInt64) : Option UInt64 := do
  let action := EraseM.emitBuiltinCall op (xs.map AnfAtom.scalar) (fun a => pure (.ret a))
  let (body,_) ← (action.run { env := {} }).toOption
  let .scalar word ← evalPureExp 64 [] [] [] body | none
  return word

set_option maxRecDepth 32768 in
theorem word_arithmetic_witness :
    runPrim .u64Sub [0,1] = some 0xffffffffffffffff ∧
    runPrim .u32Sub [0,1] = some 0xffffffff ∧
    runPrim .natSub [0,1] = some 0 ∧
    runPrim .u32Shl [3,33] = some 6 ∧
    runPrim .u32Shr [0x80000000,63] = some 1 ∧
    runPrim .u64Mod [7,0] = some 7 ∧
    runPrim .intNegSucc [6] = some (-7) ∧
    runPrim .wordNeg [7] = some (-7) ∧
    runPrim .intLt [-1,0] = some 1 ∧
    runPrim .intLe [-1,-1] = some 1 ∧
    runPrim .intTDiv [-7,3] = some (-2) ∧
    runPrim .intTMod [-7,3] = some (-1) ∧
    runPrim .intEDiv [-7,-3] = some 3 ∧
    runPrim .intEMod [-7,-3] = some 2 ∧
    runPrim .intEMod [-7,0] = some (-7) := by decide +kernel

set_option maxRecDepth 32768 in
/-- #tooth. Reject saturation, masking the count to six bits, unsigned
    comparisons, and swapping truncating and Euclidean instructions. -/
theorem tooth_word_mutations :
    runPrim .u64Sub [0,1] ≠ runPrim .natSub [0,1] ∧
    runPrim .u32Shl [3,33] ≠ runPrim .u64Shl [3,33] ∧
    runPrim .intLt [-1,0] ≠ runPrim .u64Ult [-1,0] ∧
    runPrim .intTDiv [-7,3] ≠ runPrim .intEDiv [-7,3] ∧
    runPrim .intTMod [-7,3] ≠ runPrim .intEMod [-7,3] := by decide +kernel

#trjitt_verify_axioms word_arithmetic_witness
#trjitt_verify_axioms tooth_word_mutations

private def f := KName.mkSimple "step"
private def nat := KExpr.const (.mkSimple "Nat") []
private def opEnv : KEnv := { decls := [.opaqueDecl f [] nat none] }

private def attempt (allow explicit wrongTy : Bool) : Except EraseError Bool := do
  let n := if explicit then KName.mkSimple "stepImpl" else KName.str f "_unsafe_rec"
  let ops : OperationalBodies := {
    bodies := [.defn n [] (if wrongTy then .sort .zero else nat) (.lit (.natVal 42)) none]
    implementedBy := if explicit then [(f,n)] else [] }
  let artifact ← lowerExecutableEntries opEnv [("test",f)] #[] 12 allow ops
  return artifact.containsPartialDefs

set_option maxRecDepth 32768 in
theorem operational_body_witness :
    attempt true false false = .ok true ∧
    attempt true true false = .ok true := ⟨rfl,rfl⟩

/-- #tooth. A matching spelling cannot authorize an unsafe body or an
    incompatible implementation. -/
theorem tooth_operational_body_refused :
    attempt false false false = .error (.bodylessOpaque f) ∧
    attempt false true false = .error (.bodylessOpaque f) ∧
    attempt true true true = .error (.illFormedRecursor f) := ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms operational_body_witness
#trjitt_verify_axioms tooth_operational_body_refused

private def arrayRoundTrip (name : String) : Option (UInt64 × Nat × Nat) := do
  let elem := KExpr.const (.mkSimple name) []
  let action := EraseM.emitArrayBuiltin elem .arrayReplicate
    [.scalar 2, .scalar 0xffffffffffffffff] fun a =>
    EraseM.emitArrayBuiltin elem .arrayGet [a,.scalar 1] fun r => pure (.ret r)
  let (body,st) ← (action.run {env := {}}).toOption
  let .scalar word ← evalPureExp 32 [] [] [] body | none
  return (word, st.layout.rawCounts.length, st.layout.wide.length)

set_option maxRecDepth 16384 in
theorem wide_array_witness :
    arrayRoundTrip "UInt64" = some (0xffffffffffffffff,1,1) ∧
    arrayRoundTrip "Int" = some (0xffffffffffffffff,1,1) ∧
    arrayRoundTrip "USize" = some (0xffffffffffffffff,1,1) := by decide +kernel

/-- #tooth. Neither a truncated word nor a full-width word in a
    scanned slot without a raw box is acceptable. -/
theorem tooth_wide_array_layout :
    arrayRoundTrip "UInt64" ≠ some (0x7fffffffffffffff,1,1) ∧
    arrayRoundTrip "Int" ≠ some (0xffffffffffffffff,0,0) := by decide +kernel

#trjitt_verify_axioms wide_array_witness
#trjitt_verify_axioms tooth_wide_array_layout

private def floatCall (op : String) (xs : List UInt64) : Option UInt64 := do
  let p ← lookupBuiltinByName? (.mkStr2 "Float" op)
  guard (xs.length == p.compArity)
  runPrim p xs

set_option maxRecDepth 32768 in
/-- Exercise name lookup, erasure, full-width ANF and the raw array box. -/
theorem float_arithmetic_witness :
    floatCall "add" [0x3ff8000000000000,0x4002000000000000] = some 0x400e000000000000 ∧
    floatCall "toUInt64" [0x400e000000000000] = some 3 ∧
    floatCall "toUInt64" [0x43efffffffffffff] = some 0xfffffffffffff800 ∧
    floatCall "toUInt64" [0x7ff0000000000000] = some 0xffffffffffffffff ∧
    floatCall "ofBits" [0xfff8123456789abc] = some 0xfff8123456789abc ∧
    arrayRoundTrip "Float" = some (0xffffffffffffffff,1,1) := by decide +kernel

set_option maxRecDepth 32768 in
/-- #tooth. Unordered comparison, signed zeros, negative and NaN conversion
    and a missing operand catch integer interpretations of IEEE words. -/
theorem tooth_float_bits :
    floatCall "beq" [0x8000000000000000,0] = some 1 ∧
    floatCall "decLe" [0x7ff8000000000001,0] = some 0 ∧
    floatCall "decLt" [0xbff0000000000000,0] = some 1 ∧
    floatCall "toUInt64" [0xbff0000000000000] = some 0 ∧
    floatCall "toUInt64" [0x7ff8000000000001] = some 0 ∧
    floatCall "mul" [0] = none := by decide +kernel

#trjitt_verify_axioms float_arithmetic_witness
#trjitt_verify_axioms tooth_float_bits

private def minorTerm (idx : Nat) : KExpr :=
  let recArg := KExpr.app (.const f []) (.lit (.natVal 2))
  KExpr.mkApps (.lam f nat (.lam f nat (.bvar idx))) [.lit (.natVal 5),recArg]

theorem unused_ih_witness :
    reduceMinor 8 (minorTerm 1) = .lit (.natVal 5) ∧
    EraseM.exprHasSelfRecCall 8 f [] 0 (reduceMinor 8 (minorTerm 1)) = false := ⟨rfl,rfl⟩

/-- #tooth. A minor that selects its induction hypothesis still recurses. -/
theorem tooth_used_ih_survives :
    EraseM.exprHasSelfRecCall 8 f [] 0 (reduceMinor 8 (minorTerm 0)) = true ∧
    reduceMinor 8 (minorTerm 0) ≠ .lit (.natVal 5) := by decide +kernel

#trjitt_verify_axioms unused_ih_witness
#trjitt_verify_axioms tooth_used_ih_survives

private def runTerm (e : KExpr) : Option UInt64 := do
  let action := EraseM.lowerExprCps 64 [] [] e fun v => pure (.ret v)
  let (body,st) ← (action.run {env := {}}).toOption
  let .scalar n ← evalPureExp 128 st.outFuncs.toList [] [] body | none
  return n

private def same (a b : String) := runTerm <|
  KExpr.mkApps (.const (.mkStr2 "String" "decEq") []) [.lit (.strVal a),.lit (.strVal b)]

set_option maxRecDepth 16384 in
theorem utf8_witness : same "λx" "λx" = some 1 ∧ same "" "" = some 1 := by decide +kernel

set_option maxRecDepth 16384 in
/-- #tooth. Equal lengths and equal prefixes are individually insufficient. -/
theorem tooth_utf8_mutations :
    same "λx" "λy" = some 0 ∧ same "λ" "λx" = some 0 := by decide +kernel

#trjitt_verify_axioms utf8_witness
#trjitt_verify_axioms tooth_utf8_mutations

private def branch (n : Nat) : KExpr :=
  let idFn := KExpr.lam f nat (.bvar 0)
  KExpr.mkApps (.const (.mkStr2 "Nat" "casesOn") [])
    [.sort .zero,.lit (.natVal n),.lit (.natVal 17),idFn]

private def headValue (empty : Bool) : KExpr :=
  let nil := KExpr.app (.const (.mkStr2 "List" "nil") []) nat
  let cons := KExpr.mkApps (.const (.mkStr2 "List" "cons") []) [nat,branch 6,nil]
  let first := KExpr.lam f nat (.lam f nat (.bvar 1))
  let getHead := KExpr.mkApps (.const (.mkStr2 "List" "casesOn") [])
    [nat,.sort .zero,if empty then nil else cons,branch 0,first]
  let pair := KExpr.mkApps (.const (.mkStr2 "Prod" "mk") []) [nat,nat,getHead,.lit (.natVal 9)]
  KExpr.mkApps (.const (.mkStr2 "Prod" "fst") []) [nat,nat,pair]

set_option maxRecDepth 16384 in
theorem branch_witness : runTerm (headValue false) = some 5 ∧
    runTerm (headValue true) = some 17 := by decide +kernel

set_option maxRecDepth 16384 in
/-- #tooth. Reject swapped pair fields and a missing predecessor. -/
theorem tooth_branch_mutations :
    runTerm (headValue false) ≠ some 9 ∧ runTerm (branch 6) ≠ some 6 := by decide +kernel

#trjitt_verify_axioms branch_witness
#trjitt_verify_axioms tooth_branch_mutations

private def idPure (standard : Bool) : KExpr :=
  let ty := KExpr.const (.mkSimple "Id") [.zero]
  let inst := KExpr.const (.mkStr2 "Id" (if standard then "instMonad" else "other")) [.zero]
  let app := KExpr.mkApps (.const (.mkStr2 "Monad" "toApplicative") [.zero,.zero]) [ty,inst]
  let dict := KExpr.mkApps (.const (.mkStr2 "Applicative" "toPure") [.zero,.zero]) [ty,app]
  let e := KExpr.mkApps (.const (.mkStr2 "Pure" "pure") [.zero,.zero]) [ty,dict,nat,branch 6]
  KExpr.mkApps (.const (.mkStr2 "Id" "run") [.zero]) [nat,e]

private def choosePair (idx : Nat) : KExpr :=
  let pair := KExpr.mkApps (.const (.mkStr2 "Prod" "mk") []) [nat,nat,branch 6,branch 0]
  KExpr.mkApps (.const (.mkStr2 "Prod" "casesOn") [])
    [nat,nat,.sort .zero,pair,.lam f nat (.lam f nat (.bvar idx))]

set_option maxRecDepth 16384 in
theorem identity_and_pair_witness :
    runTerm (idPure true) = some 5 ∧ runTerm (choosePair 0) = some 17 ∧
    runPrim .intAbs [-7] = some 7 ∧ runPrim .intAbs [7] = some 7 := by decide +kernel

set_option maxRecDepth 16384 in
/-- #tooth. Reject a different implementation of pure, reversed projections
    and interpreting the signed input as an unsigned magnitude. -/
theorem tooth_identity_and_pair :
    runTerm (idPure false) = none ∧ runTerm (choosePair 1) ≠ some 17 ∧
    runPrim .intAbs [-7] ≠ some (-7) := by decide +kernel

#trjitt_verify_axioms identity_and_pair_witness
#trjitt_verify_axioms tooth_identity_and_pair
namespace ScalarSignature

/-- Every constructor that qualifies through the enum path is present,
    belongs to this inductive, and is emitted as a tagged immediate. -/
theorem enum_no_payload (env : CompileEnv) (n : KName) (us : List KLevel)
    (ordinary : ["Nat","UInt8","UInt16","UInt32","UInt64","USize","Int","Float","Bool","Char"].contains
      n.toString = false)
    (accept : taggedScalarType env (.const n us) = true) :
    ∃ ind, env.findIndType? n = some ind ∧ ind.ctors ≠ [] ∧
      ∀ c ∈ ind.ctors, ∃ cv, env.findCtor? c = some cv ∧ cv.induct = n ∧ cv.numFields = 0 ∧
        isTaggedScalar (tagScalar cv.cidx.toUInt64) = true := by
  have raw := (Bool.and_eq_true _ _).mp accept |>.2
  change (_ || (env.findIndType? n).any _) = true at raw
  rw [ordinary, Bool.false_or] at raw
  cases hi : env.findIndType? n with
  | none => simp [hi] at raw
  | some ind =>
    simp only [hi, Option.any_some, Bool.and_eq_true, List.all_eq_true] at raw
    refine ⟨ind,rfl,by simpa using raw.1,?_⟩
    intro c hc
    have test := raw.2 c hc
    cases he : env.findCtor? c with
    | none => simp [he] at test
    | some cv =>
      simp [he] at test
      exact ⟨cv,rfl,test.1,test.2,isTaggedScalar_tagScalar _⟩

#trjitt_verify_axioms enum_no_payload

private def ty (s : String) := KExpr.const (.mkSimple s) []
private def colors (missing : Bool) (fields : Nat) : KEnv :=
  let n := KName.mkSimple "Color"
  let ctors := [KName.str n "red", KName.str n "blue"]
  let t : KIndTypeVal := {
    name := n, levelParams := [], type := .sort (.succ .zero)
    all := [n], ctors, numParams := 0, numIndices := 0}
  let mk := fun (i : Nat) => KCtorVal.mk ctors[i]! [] (ty "Color") n i 0 (if i == 0 then 0 else fields)
  {decls := [.indBlock [t] (if missing then [mk 0] else [mk 0,mk 1]) []]}

/-- Inspect the real erasure result for an identity at the specified type. -/
private def facts (env : KEnv) (t : KExpr) : Option (Bool × Bool) := do
  let act := EraseM.ensureDefCompiled 32 f [] (.forallE f t t) (.lam f t (.bvar 0)) none
  let (i,s) ← (act.run {env}).toOption
  let d ← s.outFuncs[i]?
  let [(x,_)] := d.params | none
  return (d.layout.scalarParams.contains x, d.layout.scalarResult)

set_option maxRecDepth 32768 in
theorem tagged_signatures :
    ["Nat","UInt8","UInt16","UInt32","Bool","Char"].all
      (fun n => facts {} (ty n) == some (true,true)) = true ∧
    facts (colors false 0) (ty "Color") = some (true,true) := by decide +kernel

set_option maxRecDepth 32768 in
/-- #tooth Neither one nullary constructor nor an incomplete table is
    enough. Reject generic containers, open formals and raw ABI words. -/
theorem tooth_boxed_signatures :
    facts {} (.app (ty "List") nat) = some (false,false) ∧
    facts {} (.app (ty "Option") (ty "Boxed")) = some (false,false) ∧
    facts (colors true 0) (ty "Color") = some (false,false) ∧
    facts (colors false 1) (ty "Color") = some (false,false) ∧
    facts {} (.bvar 0) = some (false,false) ∧
    facts {} (ty "UInt64") = some (false,false) := by decide +kernel

#trjitt_verify_axioms tagged_signatures
#trjitt_verify_axioms tooth_boxed_signatures
/-- #tooth. A later nullary constructor is a valid default. A missing
    or payload-bearing constructor cannot be guessed from its name. -/
theorem defaults :
    let elem := ty "Color"
    let inst := KExpr.mkApps (.const (.mkStr2 "Inhabited" "mk") [])
      [elem,.const (.mkStr2 "Color" "blue") []]
    EraseM.arrayDefault? (colors false 0) elem inst = some 1 ∧
    EraseM.arrayDefault? (colors true 0) elem inst = none ∧
    EraseM.arrayDefault? (colors false 1) elem inst = none ∧
    EraseM.arrayDefault? (colors false 0) nat inst = none := by decide +kernel

#trjitt_verify_axioms defaults
private def charA := KExpr.mkApps (.const (.mkStr2 "Char" "mk") [])
  [.lit (.natVal 65),.sort .zero]

theorem char_projection :
    runTerm charA = some 65 ∧
    runTerm (.proj (.mkSimple "Char") 0 charA) = some 65 ∧
    runTerm (.app (.const (.mkStr2 "Char" "val") []) charA) = some 65 := by decide +kernel

#trjitt_verify_axioms char_projection
end ScalarSignature

end Sinter.Frontend
