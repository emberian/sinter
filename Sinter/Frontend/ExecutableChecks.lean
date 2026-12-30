/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
import Sinter.Opt.PruneRuntime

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

private def partialTarget (allow badTarget badBody supply : Bool) : Except EraseError Bool := do
  let g := KName.mkSimple "impl"
  let recName := KName.str g "_unsafe_rec"
  let env : KEnv := { decls := [.opaqueDecl g [] (if badTarget then .sort .zero else nat) none,
                                 .opaqueDecl f [] nat none] }
  let ops : OperationalBodies := {
    implementedBy := [(f,g)]
    bodies := if supply then [.defn recName [] (if badBody then .sort .zero else nat)
      (.lit (.natVal 42)) none] else [] }
  let artifact ← lowerExecutableEntries env [("test",f)] #[] 12 allow ops
  return artifact.containsPartialDefs

set_option maxRecDepth 32768 in
/-- The intermediate opaque and its generated body must both agree with
    the source. Neither a missing body nor a disabled overlay can execute. -/
theorem tooth_partial_target :
    partialTarget true false false true = .ok true ∧
    partialTarget true true false true = .error (.illFormedRecursor f) ∧
    partialTarget true false true true = .error (.illFormedRecursor f) ∧
    partialTarget true false false false = .error (.unknownConstant (.mkSimple "impl")) ∧
    partialTarget false false false true = .error (.bodylessOpaque f) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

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
    arrayRoundTrip "Int" = some (0xffffffffffffffff,0,0) ∧
    arrayRoundTrip "USize" = some (0xffffffffffffffff,1,1) := by decide +kernel

/-- #tooth. Neither a truncated word nor a full-width word in a
    scanned slot without a raw box is acceptable. -/
theorem tooth_wide_array_layout :
    arrayRoundTrip "UInt64" ≠ some (0x7fffffffffffffff,1,1) ∧
    arrayRoundTrip "Int" ≠ some (0xffffffffffffffff,1,1) := by decide +kernel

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

private def runTerm (e : KExpr) : Option UInt64 := do
  let action := EraseM.lowerExprCps 64 [] [] e fun v => pure (.ret v)
  let (body,st) ← (action.run {env := {}}).toOption
  let .scalar n ← evalPureExp 128 st.outFuncs.toList [] [] body | none
  return n

namespace Conversion

private def call (ns op : String) (xs : List KExpr) :=
  KExpr.mkApps (.const (.mkStr2 ns op) []) (nat :: xs)

private def literal (xs : List Nat) :=
  call "List" "toArray" [xs.foldr
    (fun n tl => call "List" "cons" [.lit (.natVal n),tl]) (call "List" "nil" [])]

/-- Run the frontend, generated tail loops and RC elaboration together.
    Check the concrete dynamic array payload, independent of its address. -/
private def run (xs : List Nat) : Option ObjPayload := do
  let fromArray := call "Array" "mk" [call "Array" "toList" [literal xs]]
  let term := call "List" "toArrayAux" [call "Array" "toList" [fromArray],literal [9]]
  let action := EraseM.lowerExprCps 96 [] [] term fun a => pure (.ret a)
  let (body,st) ← (action.run {env := {}}).toOption
  let entry : AnfFunDecl := { name := "convert", params := [], body }
  let m := perceusCompileModule ⟨st.outFuncs.toList ++ [entry],st.outFuncs.size⟩
  let d ← m.funcs[m.entryFunc]?
  let (.ptr a,h) ← (evalRcExp 128 m.funcs {} {} [] d.body).toOption | none
  let .live 1 payload := h.getCell a | none
  return payload

set_option maxRecDepth 32768 in
/-- #tooth. A boxed list, a reversed traversal, a lost accumulator or
    a dangling shared result all fail these equalities. -/
theorem tooth_conversion :
    run [] = some (.array [.scalar 9]) ∧
    run [1,2] = some (.array [.scalar 9,.scalar 1,.scalar 2]) := by decide +kernel

end Conversion

private def same (a b : String) := runTerm <|
  KExpr.mkApps (.const (.mkStr2 "String" "decEq") []) [.lit (.strVal a),.lit (.strVal b)]

set_option maxRecDepth 16384 in
theorem utf8_witness : same "λx" "λx" = some 1 ∧ same "" "" = some 1 := by decide +kernel

set_option maxRecDepth 16384 in
/-- #tooth. Equal lengths and equal prefixes are individually insufficient. -/
theorem tooth_utf8_mutations :
    same "λx" "λy" = some 0 ∧ same "λ" "λx" = some 0 := by decide +kernel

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

namespace ScalarSignature

/-- Every constructor that qualifies through the enum path is present,
    belongs to this inductive, and is emitted as a tagged immediate. -/
theorem enum_no_payload (env : CompileEnv) (n : KName) (args : List RepTy)
    (ordinary : TypedCore.taggedPrimitives.contains n.toString = false)
    (accept : TypedCore.namedRep env n args = .tagged63) :
    ∃ ind, env.findIndType? n = some ind ∧ ind.ctors ≠ [] ∧
      ∀ c ∈ ind.ctors, ∃ cv, env.findCtor? c = some cv ∧ cv.induct = n ∧ cv.numFields = 0 ∧
        isTaggedScalar (tagScalar cv.cidx.toUInt64) = true := by
  have raw : TypedCore.enumType env n = true := by
    simp only [TypedCore.namedRep, ordinary, Bool.false_eq_true, ↓reduceIte] at accept
    repeat' first | assumption | contradiction | split at accept
  unfold TypedCore.enumType at raw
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

private def rawSignature (t : KExpr) : Bool :=
  let act := EraseM.ensureDefCompiled 32 f [] (.forallE f t t) (.lam f t (.bvar 0)) none
  match act.run {env := {}} with
  | .error _ => false
  | .ok (i,s) => s.outFuncs[i]?.any fun d =>
    d.layout.wideResult && d.params.length == 1 && d.params.all fun p => d.layout.wide.contains p.1

set_option maxRecDepth 32768 in
theorem raw_signatures :
    ["UInt8","UInt16","UInt32","UInt64","USize"].all (fun n => rawSignature (ty n)) = true :=
  by decide +kernel

set_option maxRecDepth 32768 in
theorem tagged_signatures :
    ["Bool","Char"].all
      (fun n => facts {} (ty n) == some (true,true)) = true ∧
    facts (colors false 0) (ty "Color") = some (true,true) := by decide +kernel

set_option maxRecDepth 32768 in
/-- #tooth Neither one nullary constructor nor an incomplete table is
    enough. Reject generic containers, open formals and raw ABI words. -/
theorem tooth_boxed_signatures :
    facts {} nat = some (false,false) ∧
    facts {} (ty "Int") = some (false,false) ∧
    facts {} (.app (ty "List") nat) = some (false,false) ∧
    facts {} (.app (ty "Option") (ty "Boxed")) = some (false,false) ∧
    facts (colors true 0) (ty "Color") = some (false,false) ∧
    facts (colors false 1) (ty "Color") = some (false,false) ∧
    facts {} (.bvar 0) = some (false,false) ∧
    facts {} (ty "UInt64") = some (false,false) := by decide +kernel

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

private def charA := KExpr.mkApps (.const (.mkStr2 "Char" "mk") [])
  [.lit (.natVal 65),.sort .zero]

theorem char_projection :
    runTerm charA = some 65 ∧
    runTerm (.proj (.mkSimple "Char") 0 charA) = some 65 ∧
    runTerm (.app (.const (.mkStr2 "Char" "val") []) charA) = some 65 := by decide +kernel

/-- #tooth. Distinct de Bruijn indices aliased to the same `AnfVar` via `let y := x`
    must BOTH remain live when captured by a nested lambda (not erase `y` to `0`). -/
theorem tooth_alias_local_capture :
    let body :=
      KExpr.lam (.mkSimple "x") nat
        (.letE (.mkSimple "y") nat (.bvar 0)
          (.lam (.mkSimple "z") nat
            (KExpr.mkApps (.const (.mkStr2 "Nat" "add") []) [.bvar 2, .bvar 1])))
    let expr := KExpr.mkApps body [.lit (.natVal 5), .lit (.natVal 0)]
    runTerm expr = some 10 ∧ runTerm expr ≠ some 5 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- #tooth. Polymorphic containers (`Option UInt64`, `Prod Float UInt64`, `List UInt64`),
    `Expr.proj Prod`, polymorphic calls (`polyId UInt64`), and closures capturing `UInt64`
    must box full-width 64-bit words in 1-raw-field cells (`rawCounts`) and unbox them into
    `wide` registers so bit 63 is never truncated. -/
theorem tooth_wide_containers_and_closures_preserve_bit63 :
    let u64 := ty "UInt64"
    let flt := ty "Float"
    let hiWord : UInt64 := 0x8000000000000005
    let negOne : UInt64 := 0xbff0000000000000
    let litHi := KExpr.app (.const (.mkStr2 "UInt64" "ofNat") []) (.lit (.natVal hiWord.toNat))
    let litNeg := KExpr.app (.const (.mkStr2 "Float" "ofBits") [])
      (.app (.const (.mkStr2 "UInt64" "ofNat") []) (.lit (.natVal negOne.toNat)))
    -- 1. `Option.casesOn (Option.some UInt64 hiWord) 0 id`
    let optExpr :=
      let someE := KExpr.mkApps (.const (.mkStr2 "Option" "some") []) [u64, litHi]
      KExpr.mkApps (.const (.mkStr2 "Option" "casesOn") [])
        [u64, .sort .zero, someE, .lit (.natVal 0), .lam (.mkSimple "v") u64 (.bvar 0)]
    let optOk := match (EraseM.lowerExprCps 64 [] [] optExpr (fun a => pure (.ret a))).run { env := {} } with
      | .ok (e, st) =>
        evalPureExp 64 st.outFuncs.toList [] [] e == some (.scalar hiWord) &&
        st.layout.rawCounts.length == 1 && !st.layout.rawReads.isEmpty
      | .error _ => false
    -- 2. `let p : Prod Float UInt64 := Prod.mk Float UInt64 negOne hiWord; p.1` via `Expr.proj`
    let prodTy := KExpr.mkApps (.const (.mkSimple "Prod") []) [flt, u64]
    let prodMk := KExpr.mkApps (.const (.mkStr2 "Prod" "mk") []) [flt, u64, litNeg, litHi]
    let projFst := KExpr.letE (.mkSimple "p") prodTy prodMk (.proj (.mkSimple "Prod") 0 (.bvar 0))
    let prodFstOk := match (EraseM.lowerExprCps 64 [] [] projFst (fun a => pure (.ret a))).run { env := {} } with
      | .ok (e, st) =>
        evalPureExp 64 st.outFuncs.toList [] [] e == some (.scalar negOne) &&
        st.layout.rawCounts.length == 2 && !st.layout.rawReads.isEmpty
      | .error _ => false
    let prodSnd := KExpr.mkApps (.const (.mkStr2 "Prod" "snd") []) [flt, u64, prodMk]
    let prodSndOk := match (EraseM.lowerExprCps 64 [] [] prodSnd (fun a => pure (.ret a))).run { env := {} } with
      | .ok (e, st) =>
        evalPureExp 64 st.outFuncs.toList [] [] e == some (.scalar hiWord) &&
        st.layout.rawCounts.length == 2 && !st.layout.rawReads.isEmpty
      | .error _ => false
    -- 3. `List.casesOn (List.cons UInt64 hiWord List.nil) 0 (fun h _ => h)`
    let listExpr :=
      let nilE := KExpr.app (.const (.mkStr2 "List" "nil") []) u64
      let consE := KExpr.mkApps (.const (.mkStr2 "List" "cons") []) [u64, litHi, nilE]
      KExpr.mkApps (.const (.mkStr2 "List" "casesOn") [])
        [u64, .sort .zero, consE, .lit (.natVal 0),
         .lam (.mkSimple "h") u64 (.lam (.mkSimple "t") (.app (ty "List") u64) (.bvar 1))]
    let listOk := match (EraseM.lowerExprCps 64 [] [] listExpr (fun a => pure (.ret a))).run { env := {} } with
      | .ok (e, st) =>
        evalPureExp 64 st.outFuncs.toList [] [] e == some (.scalar hiWord) &&
        st.layout.rawCounts.length == 1 && !st.layout.rawReads.isEmpty
      | .error _ => false
    -- 4. Closure capturing `u : UInt64` with bit 63 set (`fun n => u >>> 63`)
    let capExpr :=
      KExpr.letE (.mkSimple "u") u64 litHi
        (.letE (.mkSimple "clos") (.forallE (.mkSimple "n") nat u64)
          (.lam (.mkSimple "n") nat
            (KExpr.mkApps (.const (.mkStr2 "UInt64" "shiftRight") []) [.bvar 1, .lit (.natVal 63)]))
          (.app (.bvar 0) (.lit (.natVal 0))))
    let capOk := match (EraseM.lowerExprCps 64 [] [] capExpr (fun a => pure (.ret a))).run { env := {} } with
      | .ok (e, st) =>
        evalPureExp 64 st.outFuncs.toList [] [] e == some (.scalar 1) &&
        st.layout.rawCounts.length == 1 &&
        st.outFuncs.any (fun d => !d.layout.rawReads.isEmpty && !d.layout.wide.isEmpty)
      | .error _ => false
    -- 5. Polymorphic call `polyId UInt64 hiWord`
    let polyIdNm := KName.mkSimple "polyId"
    let polyEnv : KEnv := { decls := [
      .defn polyIdNm [.mkSimple "u"]
        (.forallE (.mkSimple "α") (.sort (.param (.mkSimple "u")))
          (.forallE (.mkSimple "x") (.bvar 0) (.bvar 1)))
        (.lam (.mkSimple "α") (.sort (.param (.mkSimple "u")))
          (.lam (.mkSimple "x") (.bvar 0) (.bvar 0))) none ] }
    let polyCall := KExpr.mkApps (.const polyIdNm [.succ .zero]) [u64, litHi]
    let polyOk := match (EraseM.lowerExprCps 64 [] [] polyCall (fun a => pure (.ret a))).run { env := polyEnv } with
      | .ok (e, st) =>
        evalPureExp 64 st.outFuncs.toList [] [] e == some (.scalar hiWord) &&
        st.layout.rawCounts.length == 1 && !st.layout.rawReads.isEmpty
      | .error _ => false
    (optOk && prodFstOk && prodSndOk && listOk && capOk && polyOk) = true := by decide +kernel

/-- Unsigned division and remainder share the raw argument and result layout. -/
theorem raw_u32_div_mod_layout :
    let u32 := ty "UInt32"
    let divNm := KName.mkSimple "u32DivFn"
    let env : KEnv := { decls := [
      .defn divNm [] (.forallE (.mkSimple "a") u32 (.forallE (.mkSimple "b") u32 u32))
        (.lam (.mkSimple "a") u32 (.lam (.mkSimple "b") u32
          (KExpr.mkApps (.const (.mkStr2 "UInt32" "div") []) [.bvar 1, .bvar 0]))) none ] }
    runPrim .u32Div [17, 5] = some 3 ∧
    runPrim .u32Mod [17, 5] = some 2 ∧
    (match (EraseM.ensureDefCompiled 32 divNm []
        (.forallE (.mkSimple "a") u32 (.forallE (.mkSimple "b") u32 u32))
        (.lam (.mkSimple "a") u32 (.lam (.mkSimple "b") u32
          (KExpr.mkApps (.const (.mkStr2 "UInt32" "div") []) [.bvar 1, .bvar 0]))) none).run { env } with
     | .ok (i, st) => st.outFuncs[i]?.any (fun d => d.layout.wideResult && d.params.all fun p => d.layout.wide.contains p.1)
     | .error _ => false) = true := by decide +kernel

end ScalarSignature

namespace PruneChecks
open Sinter.Ir Sinter.Opt

private def call (id : UInt16) :=
  SinterFunc.ofSlots "caller" 1 .i64 #[.i64,.tok,.i64,.tok]
    #[⟨0,3,0,1,1⟩] #[.call .i64 2 3 id 0 1 1, .observePt 12 3, .ret .i64 2 3] #[0]

private def tail (id : UInt16) :=
  SinterFunc.ofSlots "tail" 1 .i64 #[.i64,.tok]
    #[⟨0,1,0,1,1⟩] #[.tailCall id 0 1 1] #[0]

-- Dead rows 0 and 2 surround the transitive target. A second export
-- reaches a recursive SCC outside the primary entry's call graph.
private def source : SinterModule :=
  { funcs := #[tail 0, sampleFinalizeFunc, tail 2, tail 1, tail 4, call 3, tail 4], entryFunc := 5 }

private def exercise : Bool := Id.run do
  let some p := pruneUnreachableRuntime 5 [] source | return false
  let some (.returned v _ [snap]) := (evalModule 10 p.ir [7] #[]).map p.restore | return false
  let wrong := {p with ir := {p.ir with funcs := p.ir.funcs.set! 3 (call 2)}}
  return p.oldIds == #[1,3,4,5,6] && p.rtCount == 3 && p.ir.entryFunc == 3 &&
    p.relocate? 6 == some 4 && (p.relocate? 2).isNone && v == 1007 && snap.funcId == 5 &&
    !RuntimeSlice.check source wrong && !RuntimeSlice.check source {p with oldIds := #[2,3,4,5,6]} &&
    (pruneUnreachableRuntime 5 [2] source).any (fun q => q.relocate? 2 == some 1) &&
    (pruneUnreachableRuntime 5 [7] source).isNone &&
    (pruneUnreachableRuntime 0 [] {funcs := #[tail 1], entryFunc := 0}).isNone

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
theorem tooth_prune_calls : exercise = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- Both copies have the same dead chain. Only the user copy may shrink. -/
theorem tooth_runtime_prefix :
    let f := SinterFunc.ofSlots "dead" 1 .i64 #[.i64,.tok,.i64,.i64]
      #[⟨0,3,0,1,1⟩] #[.const64 .i64 2 7, .alu .mul64 3 0 2, .ret .i64 0 1] #[0]
    let m := checkedMiddleEndFrom 1 {funcs := #[f,f], entryFunc := 1}
    Dce.exactFuncEq f m.funcs[0]! && m.funcs[1]!.numOps == 1 := by decide +kernel

end PruneChecks

end Sinter.Frontend
