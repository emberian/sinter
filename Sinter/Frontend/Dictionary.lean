/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanLower
import Sinter.Hints.RuleLaws

set_option autoImplicit false
namespace Sinter.Frontend.Dictionary

private def args? (e : KExpr) (name : KName) : Option (List KExpr) := do
  let (.const n _, args) := e.getAppFnArgs | none
  guard (n == name)
  return args

private def monad? (method : KName) (m dict : KExpr) : Option KExpr := do
  if method == .mkStr2 "Bind" "bind" then
    let [ty, inst] ← args? dict (.mkStr2 "Monad" "toBind") | none
    guard (ty == m)
    return inst
  let field := if method == .mkStr2 "Pure" "pure" then "toPure" else "toSeqRight"
  let [ty, app] ← args? dict (.mkStr2 "Applicative" field) | none
  let [mt, inst] ← args? app (.mkStr2 "Monad" "toApplicative") | none
  guard (ty == m && mt == m)
  return inst

/-- The standard Id instance binds a non-linear continuation argument
once. Keep this operational sharing rule ahead of structural reduction. -/
private def sharedId? (nm : KName) (args : List KExpr) : Option KExpr := do
  guard (nm == .mkStr2 "Pure" "pure" || nm == .mkStr2 "Bind" "bind" ||
    nm == .mkStr2 "SeqRight" "seqRight")
  let m :: dict :: rest := args | none
  let .const (.mkSimple "Id") _ := m | none
  let .const (.mkStr2 "Id" "instMonad") _ ← monad? nm m dict | none
  if nm == .mkStr2 "Pure" "pure" then
    let _ :: x :: extra := rest | none
    return betaApps x extra
  let a :: _ :: x :: f :: extra := rest | none
  if nm == .mkStr2 "Bind" "bind" then
    return .letE .anonymous a x (betaApps (liftBVar 0 1 f) (.bvar 0 :: extra.map (liftBVar 0 1)))
  let cont := betaApps f (.const (.mkStr2 "Unit" "unit") [] :: extra)
  return .letE .anonymous a x (liftBVar 0 1 cont)

/-- Transformer helpers can quantify over several types before the
effect constructor. Look at the first live argument after that prefix.
A concrete inherited instance can itself be a chain of projections. -/
private def effectDictionary (env : CompileEnv) (formers : List Bool) :
    KExpr → List KExpr → Bool
  | .forallE _ dom t, a :: args =>
    if isErasedParamType env dom then
      let former := isTypeOrMotiveFormer dom && !(binderTypes dom).isEmpty
      effectDictionary env (former :: formers) t args
    else
      let (head,params) := dom.getAppFnArgs
      let effect := params.any fun | .bvar i => formers[i]?.getD false | _ => false
      effect && (extractHeadConst? head).any fun owner =>
        (TypedCore.concrete? env owner a).isSome
  | _, _ => false

/-- These attributes instrument Lean's debug runtime. In the kernel they
    return the last argument. Inspect the actual definition before using
    this reduction, including the arity and all implicit parameters. -/
private def lastArgument : Nat → KExpr → Bool
  | 0, .bvar 0 => true
  | n+1, .lam _ _ body => lastArgument n body
  | _, _ => false

private def arrayMarker? (env : CompileEnv) (nm : KName) (args : List KExpr) : Option KExpr := do
  let arity ← match nm.toString with
    | "Array.markLinear" => some 2
    | "Array.propagateMark" => some 4
    | "ByteArray.markLinear" => some 1
    | "ByteArray.propagateMark" => some 2
    | _ => none
  guard (args.length == arity)
  let some (.defn _ _ _ val _) := env.findDecl? nm | none
  guard (lastArgument arity val)
  args.getLast?

/-- A literal string pattern is a UTF-8 byte prefix or suffix. Require
    the corresponding standard pattern instance at this exact literal.
    Bind the haystack once so both the size and extraction share it. -/
private def literalEdge? (back : Bool) (args : List KExpr) : Option KExpr := do
  let [.const ty _, text, .lit (.strVal pat), .app (.const inst _) (.lit (.strVal same))] := args
    | none
  guard (ty == .mkSimple "String" && pat == same)
  let expected := if back then "String.Slice.Pattern.BackwardSliceSearcher.instBackwardPattern_1"
                  else "String.Slice.Pattern.ForwardSliceSearcher.instForwardPattern_1"
  guard (inst.toString == expected)
  let bytes := fun e => KExpr.app (.const (.mkStr2 "String" "toUTF8") []) e
  let size := KExpr.app (.const (.mkStr2 "ByteArray" "size") []) (.bvar 0)
  let len := KExpr.lit (.natVal pat.utf8ByteSize)
  let start := if back then KExpr.mkApps (.const (.mkStr2 "Nat" "sub") []) [size,len] else .lit (.natVal 0)
  let slice := KExpr.mkApps (.const (.mkStr2 "ByteArray" "extract") []) [.bvar 0,start,if back then size else len]
  return .letE .anonymous (.const (.mkSimple "ByteArray") []) (bytes text)
    (KExpr.mkApps (.const (.mkStr2 "ByteArray" "beq") []) [slice,bytes (.lit (.strVal pat))])

namespace LiteralPrefix
open List

private theorem take_literal_prefix (s p : String) :
    (s.take p.length == p.toSlice) = true ↔ p.toList <+: s.toList := by
  rw [String.Slice.beq_eq_true_iff, String.copy_toSlice,
      ← String.toList_inj, String.toList_copy_take, List.prefix_iff_eq_take]
  exact eq_comm

private theorem bytes_prefix (s p : String) :
    p.toList <+: s.toList ↔ p.toByteArray.data.toList <+: s.toByteArray.data.toList := by
  constructor
  · rintro ⟨tail, h⟩
    refine ⟨tail.utf8Encode.data.toList, ?_⟩
    rw [← ByteArray.toList_data_append, ← String.utf8Encode_toList (b := p),
        ← List.utf8Encode_append, h, String.utf8Encode_toList]
  · rintro ⟨tail, h⟩
    apply List.isPrefix_of_utf8Encode_append_eq_utf8Encode tail.toByteArray
    rw [String.utf8Encode_toList, String.utf8Encode_toList]
    ext1
    apply Array.toList_inj.mp
    simpa using h

private theorem matches_prefix (xs p : ByteArray) :
    p.data.toList <+: xs.data.toList ↔
    (Nat.ble p.size xs.size && (List.range p.size).all fun i =>
      Nat.beq xs[i]!.toNat p[i]!.toNat) = true := by
  rw [List.prefix_iff_getElem, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h, eq⟩
    refine ⟨by simpa using h, ?_⟩
    intro i hi
    have hp := List.mem_range.mp hi
    have hs : i < xs.size := Nat.lt_of_lt_of_le hp h
    rw [getElem!_pos xs i hs, getElem!_pos p i hp]
    have same : p[i] = xs[i] := eq i hp
    simp [same]
  · rintro ⟨h,eq⟩
    have le : p.size ≤ xs.size := by simpa using h
    refine ⟨le, ?_⟩
    intro i hi
    have hp : i < p.size := hi
    have hs := Nat.lt_of_lt_of_le hp le
    have same := eq i (List.mem_range.mpr hp)
    rw [getElem!_pos xs i hs, getElem!_pos p i hp] at same
    change p[i] = xs[i]
    exact UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true same).symm

/-- One traversal describes both the unrolled comparison tree and its Boolean semantics. -/
def foldTests {α : Type} (pat : ByteArray) (enough : α) (both : α → (Unit → α) → α)
    (hit : Nat → Nat → α) : α :=
  (List.range pat.size).foldl (fun acc i => both acc (fun _ => hit i pat[i]!.toNat)) enough

/-- Length counts characters. The guard and the byte comparisons count UTF-8 bytes. -/
theorem foldTests_spec (s p : String) :
    (s.take p.length == p.toSlice) =
      foldTests p.toUTF8 (Nat.ble p.utf8ByteSize s.utf8ByteSize) (fun a b => a && b ())
        (fun i b => Nat.beq s.toUTF8[i]!.toNat b) := by
  have all (l : List Nat) (init : Bool) (hit : Nat → Bool) :
      l.foldl (fun acc i => acc && hit i) init = (init && l.all hit) := by
    induction l generalizing init with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.and_assoc]
  apply Bool.eq_iff_iff.mpr
  rw [take_literal_prefix, bytes_prefix, matches_prefix, foldTests]
  rw [all]
  rfl

end LiteralPrefix

/-- When the requested character count equals the literal's length, the
slice comparison is an exact UTF-8 prefix test. Keep the source in one
let, guard every byte read with the common bound and stop on mismatch. -/
private def literalTake? (env : CompileEnv) (args : List KExpr) : Option KExpr := do
  let [.const ty _,.const dict _,left,right] := args | none
  guard (ty == .mkStr2 "String" "Slice" && dict == .mkStr3 "String" "Slice" "instBEq")
  let [text,.lit (.natVal n)] ← args? left (.mkStr2 "String" "take") | none
  let [.lit (.strVal pat)] ← args? right (.mkStr2 "String" "toSlice") | none
  guard (pat.utf8ByteSize ≤ 16 && 0 < n && n == pat.length)
  guard ([dict,.mkStr2 "String" "take",.mkStr2 "String" "toSlice",.mkStr3 "String" "Slice" "beq"].all
    fun name => (env.findDecl? name).any (· matches .defn _ _ _ _ none))
  let app := fun (a b : String) xs => KExpr.mkApps (.const (.mkStr2 a b) []) xs
  let bytes := app "String" "toUTF8" [text]
  let size := app "ByteArray" "size" [.bvar 0]
  let enough := app "Nat" "ble" [.lit (.natVal pat.utf8ByteSize),size]
  let both := fun a (b : Unit → KExpr) => app "Bool" "and" [a,b ()]
  let test := LiteralPrefix.foldTests pat.toUTF8 enough both fun i expected =>
    let byte := app "ByteArray" "get!" [.bvar 0,.lit (.natVal i)]
    app "Nat" "beq" [app "UInt8" "toNat" [byte],.lit (.natVal expected)]
  return .letE .anonymous (.const (.mkSimple "ByteArray") []) bytes test

namespace SharedArray

/-- A local variable may be the data under inspection. Do not invoke
an unknown function supplied through the surrounding scope. -/
private def direct : KExpr → Bool
  | .app f a => (f matches .const .. | .app ..) && direct f && direct a
  | .lam _ _ b => direct b
  | .letE _ _ v b => direct v && direct b
  | .proj _ _ x => direct x
  | _ => true

/-- Unlike trace hooks, an unrelated cast elsewhere in the library says
nothing about this receiver. Check dependencies of the repeated input
and include the executable implementation of every visited declaration. -/
def independent (index : CompileEnv) (ops : OpLookup) (aliases : AliasIndex)
    (input : KExpr) : Bool := Id.run do
  let mut pending := (exprUsedConsts input).toArray
  let mut seen : NameMap Unit := {}
  let mut i := 0
  while i < pending.size do
    if pending.size > 8192 then return false
    let n := pending[i]!
    i := i+1
    if (seen.find? n).isSome then continue
    seen := seen.insert n ()
    if n == .mkSimple "unsafeCast" then return false
    if let some t := aliases.find? n then pending := pending.push t
    if let some t := ops.implementedBy n then pending := pending.push t
    let companion := KName.str n "_unsafe_rec"
    if ops.hasBody companion then pending := pending.push companion
    match index.findDecl? n with
    | some (.defn _ _ _ v none) | some (.opaqueDecl _ _ _ (some v)) =>
      pending := pending ++ (exprUsedConsts v).toArray
    | _ => pure ()
  return true


/-- Sharing an evaluated receiver changes allocations and can change
repeated debug and foreign observations. Check the whole loaded cone
before enabling it, including operational bodies and explicit redirects. -/
def allowed (env : CompileEnv) (ops : OpLookup) (aliases : AliasIndex) : Bool :=
  ops.foreignSlots.isEmpty &&
  ["dbgTrace","dbgTraceIfShared","dbgSleep","unsafeIO","unsafeBaseIO","unsafeEIO",
    "unsafePerformIO","ptrEq","ptrAddrUnsafe","isExclusiveUnsafe"].all fun k =>
      let n := KName.mkSimple k
      (env.findDecl? n).isNone && ops.keepsBody aliases n


structure Plan (nm : KName) (args : List KExpr) where
  input : KExpr
  ty : KExpr
  body : KExpr
  levels : List KLevel
  replay : substBVar0 0 input body = KExpr.mkApps (.const nm levels) args

def Plan.expr {nm args} (p : Plan nm args) :=
  KExpr.letE .anonymous p.ty p.input p.body

/-- Recover the receiver of a filter or sort in the generated default
bound. A predicate must already be a lambda, and the duplicate producer
must itself be a standard filter. Verify the entire call by substitution. -/
def plan? (safe : KExpr → Bool) (env : CompileEnv) (nm : KName) (args : List KExpr) : Option (Plan nm args) := do
  let filter := KName.mkStr2 "Array" "filter"
  let sort := KName.mkStr2 "Array" "qsort"
  guard (nm == filter || nm == sort)
  let [elem,a,b,lo,stop] := args | none
  let (xs,p) := if nm == filter then (b,a) else (a,b)
  guard (p matches .lam ..)
  let (.const producer us, [ty,.lam ..,_,_,_]) := xs.getAppFnArgs | none
  guard (producer == filter && ty == elem)
  guard ([nm,filter].all fun n => (env.findDecl? n).any (· matches .defn _ _ _ _ none))
  let plan ← EraseM.SharedBound.plan? xs [lo,stop]
  guard (direct xs && safe xs)
  let bind := fun e => liftBVar 0 1 e
  let ops := if nm == filter then [bind p,KExpr.bvar 0] else [KExpr.bvar 0,bind p]
  let inner := KExpr.mkApps (.const nm us) ([bind elem] ++ ops ++ [bind lo,plan.body])
  if replay : substBVar0 0 xs inner = KExpr.mkApps (.const nm us) args then
    some ⟨xs,plan.ty,inner,us,replay⟩
  else none

end SharedArray

/-- Specialize concrete dictionaries at the application, before erasure
    of the type and monad parameters. Unknown dictionaries fall through. -/
def reduce? (env : CompileEnv) (nm : KName) (args : List KExpr) : Option KExpr := do
  if nm == .mkStr2 "BEq" "beq" then
    if let some e := literalTake? env args then return e
  if let some v := sharedId? nm args then return v
  if let some v := TypedCore.reduceProjection? env (KExpr.mkApps (.const nm []) args) then
    return v
  if nm == .mkStr2 "HAppend" "hAppend" then
    let [a,b,c,inst,x,y] := args | none
    let [ty,dict] ← args? inst (.mkSimple "instHAppendOfAppend") | none
    let [elem] ← args? dict (.mkStr2 "List" "instAppend") | none
    guard (a == ty && b == ty && c == ty && (← args? ty (.mkSimple "List")) == [elem])
    return KExpr.mkApps (.const (.mkStr2 "List" "append") []) [elem,x,y]
  if nm == .mkStr2 "List" "rec" then return ← OleanLower.listCases? args
  if nm == .mkSimple "runST" then
    let [_,.lam _ _ body] := args | none
    return substBVar0 0 (.const (.mkSimple "Unit") []) body
  -- Resolve a lift alias before erasure. The structural projection
  -- reducer follows the concrete dictionary, including custom lifts.
  if nm == .mkSimple "liftM" then
    let some (.defn _ _ _ (.const target us) none) := env.findDecl? nm | none
    guard (target == .mkStr2 "MonadLiftT" "monadLift")
    return KExpr.mkApps (.const target us) args
  if nm == .mkStr2 "String" "startsWith" then return ← literalEdge? false args
  if nm == .mkStr2 "String" "endsWith" then return ← literalEdge? true args
  if nm == .mkStr2 "Nat" "pred" then
    let [n] := args | none
    return KExpr.mkApps (.const (.mkStr2 "Nat" "sub") []) [n,.lit (.natVal 1)]
  if let .str (.str .anonymous owner) method := nm then
    if (owner == "Array" || owner == "ByteArray") &&
        (method == "markLinear" || method == "propagateMark") then
      return ← arrayMarker? env nm args
  if nm == .mkStr2 "EmptyCollection" "emptyCollection" then
    let [_,inst] := args | none
    let [elem] ← args? inst (.mkStr2 "Array" "instEmptyCollection") | none
    return .app (.const (.mkStr2 "Array" "empty") []) elem
  -- A small, non-recursive combinator abstracted over a type constructor
  -- and a concrete dictionary can expose more method calls. Avoid unfolding
  -- ordinary data arguments and recursive workers here.
  let some (.defn _ _ ty v none) := env.findDecl? nm | none
  guard (effectDictionary env [] ty args)
  guard (!(exprUsedConsts v).contains nm)
  return betaApps v args

/-- Expose each state argument hidden by aliases using the same type
normalization as the calling convention. Leave explicit PAPs alone. -/
private def exposeState (env : CompileEnv) : Nat → KExpr → KExpr → KExpr
  | 0, _, v => v
  | k+1, ty, v =>
    if (extractHeadConst? ty).any (fun n => ["IO","BaseIO","ST","EST","EIO"].contains n.toString) then v else
    match TypedCore.typeHead env 12 ty, v with
    | .forallE _ _ t, .lam n a b => .lam n a (exposeState env k t b)
    | .forallE n dom t, _ =>
      if (match ty with | .forallE .. => true | _ => false) || isErasedParamType env dom || isPropProofType env t then v
      else .lam n dom (exposeState env k t (.app (liftBVar 0 1 v) (.bvar 0)))
    | _, _ => v

def prepare (env : CompileEnv) (ty v : KExpr) : KExpr :=
  exposeState env 64 ty (OleanLower.prepareBody env v)

/-- #tooth. An arbitrary instance for Id must not be treated as identity. -/
theorem tooth_pure_instance :
    let id := KExpr.const (.mkSimple "Id") []
    let val := KExpr.lit (.natVal 7)
    let run := fun n =>
      let app := KExpr.mkApps (.const (.mkStr2 "Monad" "toApplicative") []) [id, .const n []]
      let pureInst := KExpr.mkApps (.const (.mkStr2 "Applicative" "toPure") []) [id,app]
      reduce? {} (.mkStr2 "Pure" "pure") [id,pureInst,.const (.mkSimple "Nat") [],val]
    run (.mkStr2 "Id" "instMonad") = some val ∧ run (.mkSimple "overridden") = none := by
  decide +kernel

open Sinter.Perceus in
/-- #tooth. The dictionary pass erases only the state token. On the
    resulting heap operations Perceus must preserve both values and
    release the last reference after the get. -/
theorem tooth_swap_fresh_ref :
    let nat := KExpr.const (.mkSimple "Nat") []
    let mk := fun w => KExpr.mkApps (.const (.mkStr3 "ST" "Prim" "mkRef") [])
      [w, nat, .lit (.natVal 10)]
    let action := KExpr.lam (.mkSimple "σ") (.sort (.succ .zero)) (mk (.bvar 0))
    let anf : AnfExp :=
      .letVal 0 (.runtimeCall (.ref .new) [.scalar 10]) <|
      .letVal 1 (.runtimeCall (.ref .swap) [.var 0, .scalar 20]) <|
      .letVal 2 (.runtimeCall (.ref .get) [.var 0]) <|
      .letVal 3 (.runtimeCall (.numeric .add) [.var 1, .var 2]) (.ret (.var 3))
    let rc := perceusCompileDecl [] { name := "swap", params := [], body := anf } 12
    reduce? {} (.mkSimple "runST") [nat, action] = some (mk (.const (.mkSimple "Unit") [])) ∧
      evalRcExp 16 [] {} {} [] rc.body =
        .ok (.scalar 30, { cells := #[.free], freshAllocs := 1, freeCount := 1 }) := by
  exact ⟨rfl, rfl⟩

/-- #tooth. A self-recursive `[Monad m]` function must NOT be unfolded unconditionally by `reduce?`. -/
theorem tooth_recursive_monad_no_unroll :
    let nat := KExpr.const (.mkSimple "Nat") []
    let mRec := KName.mkSimple "monadLoop"
    let monadApp := KExpr.app (.const (.mkSimple "Monad") []) (.bvar 0)
    let ty := KExpr.forallE (.mkSimple "m") (.sort (.succ .zero))
      (.forallE (.mkSimple "inst") monadApp (.forallE (.mkSimple "n") nat nat))
    let body := KExpr.lam (.mkSimple "m") (.sort (.succ .zero))
      (.lam (.mkSimple "inst") monadApp
        (.lam (.mkSimple "n") nat
          (KExpr.mkApps (.const mRec []) [.bvar 2, .bvar 1, .bvar 0])))
    let env : KEnv := { decls := [.defn mRec [] ty body none] }
    reduce? env mRec [.const (.mkSimple "Id") [], .const (.mkStr2 "Id" "instMonad") [], .lit (.natVal 3)] = none := by
  decide +kernel

open TypedCore Sinter.Perceus

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2500000 in
/-- #tooth. An unrelated user class has a nonstandard constructor name
and the selected method is its second field. Reject the wrong owner, an
out-of-range projection and a truncated dictionary. Read both fields of
a polymorphic record through the actual eraser, retaining both high bits. -/
theorem tooth_custom_dictionary_wide_fields :
    let type1 := KExpr.sort (.succ .zero)
    let word := KExpr.const (.mkSimple "UInt64") []
    let float := KExpr.const (.mkSimple "Float") []
    let pi := KExpr.forallE .anonymous
    let lam := KExpr.lam .anonymous
    let ref := fun n => KExpr.const n []
    let cls := KName.mkSimple "InspectWord"
    let make := KName.mkSimple "supplyMethods"
    let meth := KName.mkSimple "inspectSecond"
    let inst := KName.mkSimple "floatInspector"
    let wrapper := KName.mkSimple "Envelope"
    let pack := KName.mkSimple "seal"
    let classTy := fun a => KExpr.app (ref cls) a
    let record := fun a b => KExpr.mkApps (ref wrapper) [a,b]
    let asBits := ref (.mkStr2 "Float" "toBits")
    let methods := KExpr.mkApps (ref make) [float, lam float (.lit (.natVal 0)), asBits]
    let kernel : KEnv := { decls := [
      .indBlock [⟨cls, [], pi type1 type1, [cls], [make], 1, 0, false, 0⟩]
        [⟨make, [], pi type1 (pi (pi (.bvar 0) word) (pi (pi (.bvar 1) word)
          (classTy (.bvar 2)))), cls, 0, 1, 2⟩] [],
      .defn meth [] (pi type1 (pi (classTy (.bvar 0)) (pi (.bvar 1) word)))
        (lam type1 (lam (classTy (.bvar 0)) (.proj cls 1 (.bvar 0)))) none,
      .defn inst [] (classTy float) methods none,
      .indBlock [⟨wrapper, [], pi type1 (pi type1 type1), [wrapper], [pack], 2, 0, false, 0⟩]
        [⟨pack, [], pi type1 (pi type1 (pi (.bvar 1) (pi (.bvar 1)
          (record (.bvar 3) (.bvar 2))))), wrapper, 0, 2, 2⟩] [] ] }
    let env : CompileEnv := kernel
    let lit := fun w => KExpr.app (ref (.mkStr2 "UInt64" "ofNat")) (.lit (.natVal w))
    let raw := lit 0x8000000000000005
    let neg := KExpr.app (ref (.mkStr2 "Float" "ofBits")) (lit 0xbff0000000000000)
    let value := KExpr.mkApps (ref pack) [float,word,neg,raw]
    let test := fun i w =>
      let term := KExpr.letE .anonymous (record float word) value (.proj wrapper i (.bvar 0))
      match (EraseM.lowerExprCps 64 [] [] term (fun a => pure (.ret a))).run {env} with
      | .ok (anf,st) =>
        evalPureExp 64 st.outFuncs.toList [] [] anf == some (.scalar w) &&
        st.layout.rawCounts.length == 2 && st.layout.rawReads.length == 1
      | .error _ => false
    (reduce? env meth [float,ref inst,neg] == some (.app asBits neg) &&
     (normalizeProj? env wrapper 1 methods).isNone &&
     (normalizeProj? env cls 2 methods).isNone &&
     (normalizeProj? env cls 0 (KExpr.mkApps (ref make) [float,asBits])).isNone &&
     test 0 0xbff0000000000000 && test 1 0x8000000000000005 &&
     !(test 0 0x3ff0000000000000) && !(test 1 5)) = true := by decide +kernel

/-- #tooth. A declaration which returns the first buffer is not a marker. -/
theorem tooth_markers :
    let lam := KExpr.lam .anonymous (.sort .zero)
    lastArgument 2 (lam (lam (.bvar 0))) = true ∧
    lastArgument 2 (lam (lam (.bvar 1))) = false ∧
    lastArgument 1 (lam (lam (.bvar 0))) = false := by decide +kernel

open Sinter.Hints Sinter.Hints.VerifiedRules

-- Keep the compiler ABI independent of the pretty printer and its IO
-- primitives. Preserve the diagnostic identifiers used by CLI clients.
private def explainRefusal : Refusal → String
  | .theoremRequired => "theoremRequired"
  | .unsafeCone => "unsafeCone"
  | .badEquation => "badEquation"
  | .unboundSlot => "unboundSlot"
  | .unboundUniverse => "unboundUniverse"
  | .unsupportedPattern => "unsupportedPattern"
  | .transparentDefRequired => "transparentDefRequired"
  | .prematureInline n => s!"prematureInline {n}"

/-- Validate against the kernel view, including the proof cone and
    evaluator laws. The serialized head cannot supply a rewrite. -/
def certifiedRules (env : KEnv) (tags : List RuleTag) : Except EraseError (Certified env) := do
  let rs ← tags.mapM fun t => do
    let phase : RulePhase ← match t.phase with
      | 0 => pure .high
      | 1 => pure .inlineDefs
      | 2 => pure .final
      | _ => throw (.invalidDirective t.name "invalid phase")
    let r ← (verifyExprRule env ⟨t.name,phase,t.unfoldDef⟩).mapError fun e =>
      EraseError.invalidDirective t.name (explainRefusal e)
    unless r.templates.head == t.head do throw (.invalidDirective t.name "wrong rule head")
    return r
  let prg ← (program rs).mapError fun e => EraseError.invalidDirective .anonymous (explainRefusal e)
  (certify prg).mapError fun n => EraseError.invalidDirective n "missing evaluator law"

def rewriteBody {env : KEnv} (rules : Certified env) : KExpr → KExpr
  | .lam n t b => .lam n t (rewriteBody rules b)
  | b => (runPhasedRules rules.prg b).expr

def compilerInputs (env : KEnv) (partialOK olean : Bool) (ops : OperationalBodies) :
    Except EraseError (CompileEnv × OpLookup × List (KName × KName)) := do
  let rules ← verifyAllCsimps env
  let kernel := CompileEnv.indexed env
  let index := if partialOK then kernel.overlay ops.bodies else kernel
  let opIndex := OpLookup.indexed (if partialOK then ops else
    {erasedTheorems := ops.erasedTheorems, fastPanic := ops.fastPanic})
  let mut view := index
  if olean then
    -- A state action is eligible only if all methods used to justify
    -- fusion keep their kernel implementations in this compilation.
    let redirects := indexAliases rules
    let allowed := fun n => ops.directives.isEmpty && opIndex.keepsBody redirects n
    let cache := OleanLower.StateBind.table kernel allowed env.decls
    let normalize := OleanLower.prepareIndexed kernel allowed cache
    let prepare := fun ty v => exposeState kernel 64 ty (normalize v)
    let methods := kernel.methodView opIndex redirects
    let share := ops.directives.isEmpty && SharedArray.allowed index opIndex redirects
    let safe := SharedArray.independent index opIndex redirects
    let reduce := fun nm args =>
      if share then
        (SharedArray.plan? safe methods nm args).map SharedArray.Plan.expr <|> Dictionary.reduce? methods nm args
      else Dictionary.reduce? methods nm args
    view := {index with prepareBody := prepare, reduceApp? := reduce}
    unless ops.directives.isEmpty do
      let c ← certifiedRules env ops.directives
      view := {view with prepareBody := fun ty v => prepare ty (rewriteBody c v)}
  return (view, opIndex, rules)

abbrev ErasedRows := Std.HashMap Nat ErasedUnit

/-- The erasure cache is inductively generated by successful compiler
transactions. In particular an arbitrary deserialized ANF body cannot
be passed to the checked heap pipeline as an import. -/
inductive Recorded (symbols : InternTable) : ErasedRows → Prop where
  | empty : Recorded symbols {}
  | commit {env : KEnv} {ops : OperationalBodies} {allowPartial process discover hasRuntime : Bool}
      {view : CompileEnv} {opIndex : OpLookup} {rules : List (KName × KName)}
      {entries : List (String × KName)} {fuel : Nat}
      {rows : ErasedRows} {anf : AnfModule} {names : Specialize.Exports} {used : Bool}
      {next : EraseUnits}
      (origin : Recorded symbols rows)
      (prepared : compilerInputs env allowPartial true ops = .ok (view,opIndex,rules))
      (compiled : eraseRecording {symbols,seed := rows} view entries fuel hasRuntime allowPartial
        opIndex rules process discover = .ok (anf,names,used,next)) :
      Recorded symbols next.produced

structure UnitPlan where
  symbols : InternTable := {}
  rows : ErasedRows := {}
  origin : Recorded symbols rows := by exact .empty
  lower : LowerStore := {}
  keep : String → Bool := fun _ => false

def UnitPlan.begin (p : UnitPlan) : EraseUnits := {symbols := p.symbols, seed := p.rows}

/-- Closed, indexed version of lowerExecutableEntries. Keep the same on-demand
    body preparation and dictionary reductions as ordinary olean compilation. -/
def lowerIndexed (env : KEnv) (entries : List (String × KName))
    (rt : Array Sinter.Ir.SinterFunc) (fuel : Nat) (allowPartial : Bool)
    (ops : OperationalBodies) (discover := false) (plan : UnitPlan := {}) (process := false) :
    Except EraseError ExecutableArtifact := do
  let (view, opIndex, rules) ← compilerInputs env allowPartial true ops
  let (anf, exports, used, _) ← eraseRecording plan.begin view entries fuel
    (rt.size > Sinter.Perceus.runtimeTransferIdx.toNat) allowPartial opIndex rules process discover
  let (opt, names) := Specialize.optimizeEntries anf exports
  return (lowerUnits plan.lower plan.keep opt names used rt fuel process).1

end Sinter.Frontend.Dictionary
