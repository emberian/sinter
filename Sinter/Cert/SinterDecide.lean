/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.CicErasureSim
import Sinter.Frontend.LeanExpr

/-!
Reflection for the computational fragment of a checked kernel export.
The certificate checker compares an independent decode of the actual leaf bytes
with source reduction. Neither a compiler callback nor the host's Bool is a proof.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Cert
open Sinter.Frontend
namespace ConePure

def boolTy := KExpr.const (.mkSimple "Bool") []

def refs : KExpr → List KName
  | .const n _ => [n]
  | .app a b | .lam _ a b | .forallE _ a b => refs a ++ refs b
  | .letE _ a v b => refs a ++ refs v ++ refs b
  | .proj n _ e => n :: refs e
  | _ => []

def platformBits := KName.mkStr3 "System" "Platform" "getNumBits"
def internalAppend := KName.mkStr3 "String" "Internal" "append"

private def strTy := KExpr.const (.mkSimple "String") []
/-- Check the complete Init types before substituting the pure operations.
The external symbol and the opaque fallback body are never executed. -/
def logicalDecl : KDecl → KDecl
  | .defn n ps ty body _ => .defn n ps ty body none
  | d@(.opaqueDecl n [] ty _) =>
    if n == internalAppend && CicErasureSim.alpha ty ==
        .forallE .anonymous strTy (.forallE .anonymous strTy strTy) then
      .defn n [] ty (.const (.mkStr2 "String" "append") []) none
    else if n == platformBits && CicErasureSim.alpha ty == CicErasureSim.widthType then
      .defn n [] ty (CicErasureSim.widthBody 64) none
    else d
  | d => d

def logicalEnv (env : KEnv) : KEnv :=
  {env with decls := env.decls.map logicalDecl}

theorem logicalDef (n : KName) (ps : List KName) (ty v : KExpr) (sym : Option String) :
    logicalDecl (.defn n ps ty v sym) = .defn n ps ty v none := rfl

/-- Keep proposition types, and prune only values in known proof slots.
Use the original telescope for ordinary arguments, including proofs of
bound predicates, and the instantiated result for dependent applications. -/
private def proofSlots (env : CompileEnv) (ctx : List KExpr) : KExpr → List Bool
  | .forallE _ d b => CicErasureSim.proofDomain env ctx d :: proofSlots env (d :: ctx) b
  | _ => []

private def liveRefs (env : CompileEnv) (ctx : List KExpr) : KExpr → List KName × List Bool
  | .const n us =>
    let ty := TypedCore.inferType? env [] (fun _ => none) (.const n us)
    ([n], (ty.map (proofSlots env [])).getD [])
  | .bvar i => ([], (ctx[i]?.map (proofSlots env (ctx.drop (i+1)))).getD [])
  | .app f a =>
    let (names, slots) := liveRefs env ctx f
    let skip := match slots with
      | z :: _ => z
      | [] => CicErasureSim.resultProofSlot env ctx f a
    let more := if skip then [] else (liveRefs env ctx a).1
    (names ++ more, slots.drop 1)
  | .lam _ a b | .forallE _ a b =>
    ((liveRefs env ctx a).1 ++ (liveRefs env (a :: ctx) b).1, [])
  | .letE _ t v b =>
    let more := if CicErasureSim.proofDomain env ctx t then [] else (liveRefs env ctx v).1
    ((liveRefs env ctx t).1 ++ more ++ (liveRefs env (t :: ctx) b).1, [])
  | .proj n _ e => (n :: (liveRefs env ctx e).1, [])
  | _ => ([], [])

/-- Never prune a rewrite audit or a worker quotation. -/
def dependencies (env : KEnv) (prune : Bool) : KExpr → List KName :=
  if prune && env.csimpRules.isEmpty then
    let indexed := CompileEnv.indexed env
    fun e => (liveRefs indexed [] e).1
  else refs

def recRefs (r : KRecVal) (collect : KExpr → List KName := refs) :=
  r.all ++ collect r.type ++ r.rules.flatMap fun q => q.ctor :: collect q.rhs

/-- A partial export may omit precisely these intrinsic names. A supplied
    declaration always takes precedence, including an extern or an axiom. -/
def intrinsic (n : KName) : Bool :=
  [KName.mkSimple "Bool", .mkStr2 "Bool" "true", .mkStr2 "Bool" "false",
    .mkStr2 "Bool" "rec", .mkStr2 "Bool" "not", .mkStr2 "Bool" "and", .mkStr2 "Bool" "or",
    .mkSimple "Nat", .mkStr2 "Nat" "zero", .mkStr2 "Nat" "succ", .mkStr2 "Nat" "beq",
    .mkStr2 "Nat" "shiftLeft", .mkStr2 "Nat" "shiftRight", .mkStr2 "Nat" "land",
    .mkStr2 "Nat" "lor", .mkStr2 "Nat" "xor", .mkStr2 "Nat" "mod", .mkStr2 "Nat" "div",
    .mkStr2 "Nat" "rec", .mkStr2 "Nat" "casesOn",
    .mkStr2 "String" "append", .mkSimple "String",
    internalAppend,
    .mkSimple "Eq", .mkStr2 "Eq" "refl", .mkSimple "True", .mkSimple "False"].contains n ||
    (CicErasureSim.natPrim? n).isSome

def edges (env : KEnv) (n : KName) (collect : KExpr → List KName := refs) : Except EraseError (List KName) := do
  if n == .mkStr2 "Classical" "choice" then throw (.noncomputableChoice n)
  match env.findDecl? n with
  | none => if intrinsic n then return [] else throw (.unknownConstant n)
  | some (.axiomDecl ..) => throw (.customAxiom n)
  | some (.opaqueDecl ..) => throw (.bodylessOpaque n)
  | some (.defn _ _ _ _ (some sym)) => throw (.unregisteredExtern n sym)
  | some (.defn _ ps t v none) | some (.thm _ ps t v) =>
    unless CicErasureSim.wellScoped ps 0 t && CicErasureSim.wellScoped ps 0 v do
      throw (.invalidDirective n "open declaration")
    return collect t ++ collect v
  | some (.quotDecl _ _ t _) => return collect t
  | some (.auxRec r) => return recRefs r collect
  | some (.indBlock ts cs rs) =>
    return ts.flatMap (fun t => collect t.type ++ t.all ++ t.ctors) ++
      cs.flatMap (fun c => c.induct :: collect c.type) ++ rs.flatMap (recRefs · collect)

/-- Keep the original body, all targets, and the witnesses themselves in
    the worklist. In particular an inductive block is not a trusted leaf. -/
def visit (env : KEnv) (collect : KExpr → List KName) : Nat → List KName → List KName → Except EraseError (List KName)
  | _, seen, [] => .ok seen
  | 0, _, _::_ => .error .fuelExhausted
  | k+1, seen, n::todo => do
    if seen.contains n then visit env collect k seen todo else
      let more ← edges env n collect
      let rules := env.csimpRules.filter (·.srcConst == n)
      visit env collect k (n::seen) (rules.flatMap (fun r => [r.targetConst,r.proofThm]) ++ more ++ todo)

end ConePure

structure VerifiedCone where
  env : KEnv
  goal : KName
  visited : List KName
  deriving Repr

/-- The KEnv format excludes operational overrides. Verify the theorem
    shape and its dependencies, then replay the supported reflexivity
    fragment. Unchecked rewrite statements cannot authorize substitutions. -/
def checkConePure (env : KEnv) (goal : KName) (prune := false) : Except EraseError VerifiedCone := do
  let some (.defn _ [] t _ _) := env.findDecl? goal
    | throw (.invalidDirective goal "expected a monomorphic definition")
  unless t == ConePure.boolTy do throw (.invalidDirective goal "expected Bool")
  unless decide (env.decls.flatMap CicErasureSim.declaredNames).Nodup do
    throw (.invalidDirective goal "duplicate name")
  let seen ← ConePure.visit env (ConePure.dependencies env prune) 131072 [] [goal]
  let _ ← verifyAllCsimps env
  unless CicErasureSim.checkRules env do
    throw (.invalidDirective goal "unsupported equality proof")
  return ⟨env,goal,seen⟩

/-- Normalize only the decision input. The strict checker remains available
for worker frames and complete proof audits. -/
def checkDecisionCone (env : KEnv) (goal : KName) : Except EraseError VerifiedCone :=
  checkConePure (ConePure.logicalEnv env) goal true

namespace ConePure

/-- A finite certificate of closure. Every vertex passed its local check,
    and all dependencies and both rewrite edges are vertices as well. -/
def ClosedAt (env : KEnv) (collect : KExpr → List KName) (vertices : List KName) (n : KName) : Prop :=
  ∃ deps, edges env n collect = .ok deps ∧ (∀ m ∈ deps, m ∈ vertices) ∧
    ∀ r ∈ env.csimpRules, r.srcConst = n →
      r.targetConst ∈ vertices ∧ r.proofThm ∈ vertices

theorem visit_sound {env : KEnv} {collect : KExpr → List KName} {seen todo out : List KName} {fuel : Nat}
    (h : visit env collect fuel seen todo = .ok out) :
    (∀ n ∈ seen, n ∈ out) ∧ (∀ n ∈ todo, n ∈ out) ∧
      ∀ n ∈ out, n ∉ seen → ClosedAt env collect out n := by
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | nil => cases h; simp; exact fun _ hn hf => False.elim (hf hn)
    | cons => contradiction
  | succ k ih =>
    cases todo with
    | nil => cases h; simp; exact fun _ hn hf => False.elim (hf hn)
    | cons n todo =>
      rw [visit] at h
      split at h
      · rename_i hn
        obtain ⟨s,t,c⟩ := ih h
        exact ⟨s,by simpa using And.intro (s n (List.contains_iff_mem.mp hn)) t,c⟩
      · cases he : edges env n collect with
        | error e => rw [he] at h; contradiction
        | ok deps =>
          rw [he] at h
          let rs := env.csimpRules.filter (·.srcConst == n)
          let extra := rs.flatMap fun r => [r.targetConst,r.proofThm]
          obtain ⟨s,t,c⟩ := ih (seen := n::seen) (todo := extra ++ deps ++ todo) h
          have hn := s n (by simp)
          refine ⟨fun m hm => s m (by simp [hm]),?_,?_⟩
          · simp only [List.forall_mem_cons]
            exact ⟨hn,fun m hm => t m (by simp [hm])⟩
          · intro m hm fresh
            by_cases e : m = n
            · subst m
              refine ⟨deps,he,fun d hd => t d (by simp [hd]),?_⟩
              intro r hr src
              have mem : r ∈ rs := by simp [rs,hr,src]
              have add (a : KName) (ha : a ∈ [r.targetConst,r.proofThm]) : a ∈ out := by
                have ha' : a ∈ extra := List.mem_flatMap.mpr ⟨r,mem,ha⟩
                exact t a (by simp [ha'])
              exact ⟨add _ (by simp), add _ (by simp)⟩
            · exact c m hm (by simp [fresh,e])

theorem closed_def {env : KEnv} {collect : KExpr → List KName} {names : List KName} {n d : KName} {ps : List KName}
    {ty body : KExpr} {symbol : Option String} (ok : ClosedAt env collect names n)
    (hd : env.findDecl? n = some (.defn d ps ty body symbol)) :
    symbol = none ∧ CicErasureSim.wellScoped ps 0 body = true := by
  obtain ⟨_,pass,_⟩ := ok
  unfold edges at pass
  simp only [hd] at pass
  cases symbol <;> simp only [Bind.bind,Except.bind] at pass <;>
    repeat' split at pass <;> try contradiction
  rename_i h
  exact ⟨rfl,(Bool.and_eq_true _ _ |>.mp h).2⟩

end ConePure

theorem checkConePure_sound {prune : Bool} {env : KEnv} {goal : KName} {c : VerifiedCone}
    (h : checkConePure env goal prune = .ok c) :
    c.env = env ∧ c.goal = goal ∧ goal ∈ c.visited ∧
    (∃ d v, env.findDecl? goal = some (.defn d [] ConePure.boolTy v none) ∧
      CicErasureSim.wellScoped [] 0 v = true) ∧
    (∀ n ∈ c.visited, ConePure.ClosedAt env (ConePure.dependencies env prune) c.visited n) ∧
    (∃ rules, verifyAllCsimps env = .ok rules) ∧
    CicErasureSim.checkRules env = true ∧ CicErasureSim.VerifiedCsimpEnv env := by
  unfold checkConePure at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  repeat' split at h <;> try contradiction
  cases h
  rename_i d t v sym hd ht _ _ names hv _ rules hr valid
  obtain ⟨_,roots,closed⟩ := ConePure.visit_sound hv
  have mem := roots goal (by simp)
  have all := fun n hn => closed n hn (by simp)
  obtain ⟨rfl,bodyClosed⟩ := ConePure.closed_def (all goal mem) hd
  rw [eq_of_beq ht] at hd
  exact ⟨rfl,rfl,mem,⟨d,v,hd,bodyClosed⟩,all,⟨rules,hr⟩,valid,CicErasureSim.checkRules_sound valid⟩

def tagBool (b : Bool) : UInt64 := if b then 3 else 1

namespace BoolLeaf
open CicErasureSim
abbrev Code := List UInt8

/-- x86-64 stack templates. The top three tags are major, true arm,
    false arm. CMP and CMOVE select without a data-dependent jump. -/
def push (b : Bool) : Code := [0x6a,(tagBool b).toUInt8]
def select : Code := [0x58,0x59,0x5a,0x83,0xf8,3,0x0f,0x44,0xd1,0x52]
def finishCode : Code := [0x58,0xc3]

/-- Replay the only permitted x86 instruction sequences, starting with an
    empty data stack above the return address. No unchecked trailing bytes. -/
def execute : Code → List UInt64 → Option UInt64
  | 0x6a::1::cs, s => execute cs (1::s)
  | 0x6a::3::cs, s => execute cs (3::s)
  | 0x58::0x59::0x5a::0x83::0xf8::3::0x0f::0x44::0xd1::0x52::cs, a::c::d::s =>
    execute cs ((if a == 3 then c else d)::s)
  | [0x58,0xc3], [a] => some a
  | _, _ => none

def value (b : Bool) : CicVal := .indCtor (if b then 1 else 0) 0 []

def asBool : Option CicVal → Option Bool
  | some (.indCtor 0 0 []) => some false
  | some (.indCtor 1 0 []) => some true
  | _ => none

theorem asBool_sound {v : Option CicVal} {b : Bool} (h : asBool v = some b) :
    v = some (value b) := by
  unfold asBool at h
  split at h <;> cases h <;> rfl

def source (c : VerifiedCone) :=
  evalCic 16384 c.env [] (.const c.goal [])

/-- Generate code in continuation order. Closed arithmetic comparisons
    may be evaluated at specialization time. Unsupported forms fail closed. -/
def generate (env : KEnv) : Nat → KExpr → Code → Option Code
  | 0, _, _ => none
  | k+1, e, rest => do
    match e.getAppFnArgs with
    | (.const n [], []) =>
      if n == .mkStr2 "Bool" "true" then return push true ++ rest
      if n == .mkStr2 "Bool" "false" then return push false ++ rest
      let some (.defn _ [] _ body none) := env.findDecl? (redirect env n) | none
      generate env k body rest
    | (.const n [_], [_,f,t,a]) =>
      guard (n == .mkStr2 "Bool" "rec")
      generate env k f (← generate env k t (← generate env k a (select ++ rest)))
    | (.const n [], [a]) =>
      guard (n == .mkStr2 "Bool" "not")
      return push true ++ push false ++ (← generate env k a (select ++ rest))
    | (.const n [], [a,b]) =>
      if n == .mkStr2 "Bool" "and" then
        return push false ++ (← generate env k b (← generate env k a (select ++ rest)))
      if n == .mkStr2 "Bool" "or" then
        return ← generate env k b (push true ++ (← generate env k a (select ++ rest)))
      guard (n == .mkStr2 "Nat" "beq")
      return push (← asBool (evalCic 16384 env [] e)) ++ rest
    | _ => none

structure Artifact where
  code : Code
  deriving Repr

def verify (c : VerifiedCone) (a : Artifact) : Bool :=
  a.code.length ≤ 60000 && match asBool (source c) with
  | none => false
  | some b => execute a.code [] == some (tagBool b)

theorem verified {c : VerifiedCone} {a : Artifact} {b : Bool}
    (ok : verify c a = true) (run : execute a.code [] = some (tagBool b)) :
    source c = some (value b) := by
  unfold verify at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨_,ok⟩ := ok
  split at ok
  · contradiction
  next v h =>
    have he : v = b := by
      cases v <;> cases b <;> first | rfl | (rw [run] at ok; contradiction)
    exact he ▸ asBool_sound h

end BoolLeaf

/-- A closed call outside the Boolean templates may still reduce in the
source semantics. The same independent replay checks its tag. -/
private def BoolLeaf.candidate (c : VerifiedCone) : Option BoolLeaf.Code := do
  if c.visited.contains ConePure.platformBits || c.visited.contains (.mkStr2 "USize" "toNat") then
    let other := c.env.decls.map fun
      | d@(.defn n [] ty v none) =>
        if n == ConePure.platformBits && v == CicErasureSim.widthBody 64 then
          .defn n [] ty (CicErasureSim.widthBody 32) none
        else d
      | d => d
    let b ← BoolLeaf.asBool (BoolLeaf.source c)
    guard (BoolLeaf.asBool (BoolLeaf.source {c with env := {c.env with decls := other}}) == some b)
    return BoolLeaf.push b ++ BoolLeaf.finishCode
  if let some code := BoolLeaf.generate c.env 4096 (.const c.goal []) BoolLeaf.finishCode then
    return code
  let b ← BoolLeaf.asBool (BoolLeaf.source c)
  return BoolLeaf.push b ++ BoolLeaf.finishCode

def sinterCompileDecide (c : VerifiedCone) : Option BoolLeaf.Artifact := do
  let code ← BoolLeaf.candidate c
  let a : BoolLeaf.Artifact := ⟨code⟩
  guard (BoolLeaf.verify c a)
  return a

/-- Successful reflection is an evaluation of the original, unredirected
    goal. The execution premise concerns only the RX bytes and return tag. -/
theorem sinter_decide_sound {env : KEnv} {goal : KName} {prune : Bool} {cone : VerifiedCone}
    {art : BoolLeaf.Artifact} {b : Bool}
    (pureCone : checkConePure env goal prune = .ok cone)
    (compiled : sinterCompileDecide cone = some art)
    (run : BoolLeaf.execute art.code [] = some (tagBool b)) :
    CicErasureSim.evalCic 16384 env [] (.const goal []) = some (BoolLeaf.value b) := by
  have hc := checkConePure_sound pureCone
  unfold sinterCompileDecide at compiled
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp compiled
  simp only [guard, Bind.bind] at h
  split at h <;> try contradiction
  next ok =>
    cases h
    have ev := BoolLeaf.verified ok run
    unfold BoolLeaf.source at ev
    rwa [hc.1,hc.2.1] at ev

/-- Standalone reflection, including inputs that carry code generation
attributes. The source is the original body in the logical environment. -/
theorem sinter_decide_logical_sound {env : KEnv} {goal : KName} {cone : VerifiedCone}
    {art : BoolLeaf.Artifact} {b : Bool}
    (checked : checkDecisionCone env goal = .ok cone)
    (compiled : sinterCompileDecide cone = some art)
    (run : BoolLeaf.execute art.code [] = some (tagBool b)) :
    CicErasureSim.evalCic 16384 (ConePure.logicalEnv env) [] (.const goal []) =
      some (BoolLeaf.value b) :=
  sinter_decide_sound (env := ConePure.logicalEnv env) (prune := true) checked compiled run

namespace BoolLeaf

/-- Individual x86-64 instructions used by the leaf. Stack words lie above
    the saved return PC. A RET with outstanding data, a pop of the PC,
    unknown bytes or a missing RET produce no observation. -/
def x86 : Code → List UInt64 → UInt64 → UInt64 → UInt64 → Bool → Option UInt64
  | 0x6a::i::cs, s, a,c,d,z => x86 cs (i.toInt8.toInt64.toUInt64::s) a c d z
  | 0x58::cs, w::s, _,c,d,z => x86 cs s w c d z
  | 0x59::cs, w::s, a,_,d,z => x86 cs s a w d z
  | 0x5a::cs, w::s, a,c,_,z => x86 cs s a c w z
  | 0x83::0xf8::3::cs, s, a,c,d,_ => x86 cs s a c d (a.toUInt32 == 3)
  | 0x0f::0x44::0xd1::cs, s, a,c,d,z =>
    x86 cs s a c (if z then c.toUInt32.toUInt64 else d.toUInt32.toUInt64) z
  | 0x52::cs, s, a,c,d,z => x86 cs (d::s) a c d z
  | [0xc3], [], a,_,_,_ => some a
  | _, _, _,_,_,_ => none

/-- Replay implies instruction-level execution for all initial scratch registers.
    The tag invariant justifies both the 32-bit compare and zero extension. -/
theorem execute_x86 {cs : Code} {s : List UInt64} {w : UInt64}
    (ok : execute cs s = some w) (tags : ∀ x ∈ s, x = 1 ∨ x = 3)
    (a c d : UInt64) (z : Bool) : x86 cs s a c d z = some w := by
  induction cs,s using execute.induct generalizing a c d z with
  | case1 cs s ih | case2 cs s ih =>
    rw [execute] at ok
    rw [x86]
    exact ih ok (by simp; exact tags) _ _ _ _
  | case3 cs x y v s ih =>
    rw [execute] at ok
    simp only [List.forall_mem_cons] at tags
    obtain ⟨hx,hy,hv,tail⟩ := tags
    have same : (if x.toUInt32 == 3 then y.toUInt32.toUInt64 else v.toUInt32.toUInt64) =
        (if x == 3 then y else v) := by
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hv with rfl|rfl <;> rfl
    rw [x86,x86,x86,x86,x86,x86,same]
    apply ih ok
    simp only [List.forall_mem_cons]
    exact ⟨by split <;> assumption,tail⟩
  | case4 x => exact ok
  | case5 t xs h1 h2 h3 h4 =>
    rw [execute] at ok <;> first | contradiction | assumption

end BoolLeaf

theorem sinter_decide_x86_sound {env : KEnv} {goal : KName} {prune : Bool} {cone : VerifiedCone}
    {art : BoolLeaf.Artifact} {b : Bool} {a c d : UInt64} {z : Bool}
    (pureCone : checkConePure env goal prune = .ok cone)
    (compiled : sinterCompileDecide cone = some art)
    (run : BoolLeaf.x86 art.code [] a c d z = some (tagBool b)) :
    CicErasureSim.evalCic 16384 env [] (.const goal []) = some (BoolLeaf.value b) := by
  apply sinter_decide_sound pureCone compiled
  unfold sinterCompileDecide at compiled
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp compiled
  simp only [guard, Bind.bind] at h
  split at h <;> try contradiction
  next ok =>
    cases h
    unfold BoolLeaf.verify at ok
    obtain ⟨_,he⟩ := Bool.and_eq_true _ _ |>.mp ok
    split at he <;> try contradiction
    have hs := eq_of_beq he
    exact hs.trans ((BoolLeaf.execute_x86 hs (by simp) a c d z).symm.trans run)

open Sinter.Perceus
open CicErasureSim in
/-- The same observation survives the proved erasure, at the actual entry
    and with the emitted function table. No ANF execution premise. -/
theorem sinter_decide_anf {env : KEnv} {goal : KName} {prune : Bool} {cone : VerifiedCone}
    {art : BoolLeaf.Artifact} {b : Bool}
    (pureCone : checkConePure env goal prune = .ok cone)
    (compiled : sinterCompileDecide cone = some art)
    (run : BoolLeaf.execute art.code [] = some (tagBool b)) :
    ∃ m fuel, eraseCicToAnf env [] goal = .ok m ∧
      evalPureModule fuel m [] = some (.scalar (if b then 1 else 0)) := by
  have ev := sinter_decide_sound pureCone compiled run
  obtain ⟨_,_,_,_,_,_,valid,_⟩ := checkConePure_sound pureCone
  obtain ⟨m,erased⟩ : ∃ m, eraseCicToAnf env [] goal = .ok m := by
    unfold eraseCicToAnf eraseAtLevels
    rw [ite_eq_left valid, rewritten_sound valid]
    cases hd : decode env (.const goal []) with
    | error e => unfold evalCic at ev; rw [hd] at ev; contradiction
    | ok fn =>
      change resolveAt env (lookup env) (env.decls.length+2) goal [] = .ok fn at hd
      rw [hd]
      exact ⟨_,rfl⟩
  obtain ⟨k,p,ep,_,rel⟩ := cic_erasure_simulation_sound (es := []) .nil erased ev
  cases b <;> cases rel <;> exact ⟨m,k,erased,ep⟩

namespace DecideTests
open ConePure BoolLeaf
def goal := KName.mkSimple "question"
def other := KName.mkSimple "other"
def bad := KName.mkSimple "hidden"
def theoremName := KName.mkSimple "rewrite"
def lit (b : Bool) := KExpr.const (.mkStr2 "Bool" (if b then "true" else "false")) []
def test (v : KExpr) (ds : List KDecl := []) : KEnv := ⟨.defn goal [] boolTy v :: ds,[]⟩
def rule : KCsimpRule := ⟨goal,other,theoremName⟩
def withRule (body : KExpr) (extra : List KDecl) : KEnv :=
  let lhs := KExpr.const goal []
  let rhs := KExpr.const other []
  let one := KLevel.succ .zero
  {test (lit true) (.defn other [] boolTy body ::
    .thm theoremName [] (CicErasureSim.bareEq one boolTy lhs rhs)
      (CicErasureSim.reflTerm one boolTy lhs) :: extra) with csimpRules := [rule]}

def smuggle := withRule (.const bad []) [.axiomDecl bad [] boolTy]

/-- #tooth. Visit the target even when its original is an inert literal. -/
theorem tooth_csimp_smuggling_axiom_refused :
    checkConePure smuggle goal = .error (.customAxiom bad) := rfl

theorem tooth_lying_csimp :
    (checkConePure (withRule (lit true) []) goal).toOption.isSome = true ∧
    (checkConePure (withRule (lit false) []) goal).toOption.isSome = false := ⟨rfl,rfl⟩

theorem tooth_cone_rejections :
    (checkConePure (test (.bvar 0)) goal).toOption.isSome = false ∧
    (checkConePure (test (.fvar bad)) goal).toOption.isSome = false ∧
    (checkConePure (test (.proj bad 0 (lit true)) [.axiomDecl bad [] boolTy]) goal).toOption.isSome = false ∧
    (checkConePure (test (.const bad []) [.opaqueDecl bad [] boolTy (some (lit true))]) goal).toOption.isSome = false ∧
    (checkDecisionCone (test (.const bad []) [.defn bad [] boolTy (.bvar 0) (some "lie")]) goal).toOption.isSome = false ∧
    (checkConePure (test (.const bad [])) goal).toOption.isSome = false ∧
    (checkConePure (test (.const (.mkStr2 "Classical" "choice") [])) goal).toOption.isSome = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def yes := test (.app (.const (.mkStr2 "Bool" "not") []) (lit false))

def checked (env : KEnv) : Option Artifact :=
  (checkConePure env goal).toOption.bind sinterCompileDecide

private def reflected (env : KEnv) : Option UInt64 := do
  let c ← (checkDecisionCone env goal).toOption
  let art ← sinterCompileDecide c
  execute art.code []

private def tagged (value : KExpr) : KEnv :=
  ⟨[.defn goal [] boolTy (.const other []) (some "entry"),
    .defn other [] boolTy value (some "implementation")], []⟩

theorem tooth_logical_body :
    reflected (tagged (lit true)) = some 3 ∧ reflected (tagged (lit false)) = some 1 ∧
    checkDecisionCone (tagged (.const bad [])) goal = .error (.unknownConstant bad) ∧
    checkDecisionCone {tagged (.const bad []) with
      decls := .axiomDecl bad [] boolTy :: (tagged (.const bad [])).decls} goal =
        .error (.customAxiom bad) := ⟨rfl,rfl,rfl,rfl⟩

private def proofCall (ty : KExpr) : KEnv :=
  test (.app (.const other []) (.const bad []))
    [.defn other [] (.forallE .anonymous ty boolTy) (.lam .anonymous ty (lit false)),
     .axiomDecl bad [] ty]

-- Opaque fallback bodies cannot supply a bit or override the Init types.
#guard
  let call := KExpr.mkApps (.const internalAppend []) [.lit (.strVal "λ"),.lit (.strVal "界")]
  let ty := KExpr.forallE .anonymous strTy (.forallE .anonymous strTy strTy)
  let env := test (.letE .anonymous strTy call (lit true))
    [.opaqueDecl internalAppend [] ty none]
  reflected env == some 3 && (checkConePure env goal).toOption.isNone
#guard
  let fake := fun n => test (.const n []) [.opaqueDecl n [] boolTy (some (lit true))]
  (checkDecisionCone (fake internalAppend) goal).toOption.isNone &&
    (checkDecisionCone (fake platformBits) goal).toOption.isNone

-- A universe-polymorphic type alias is proof-valued only at level zero.
private def wrappedDomain (l : KLevel) (t : KExpr) : KEnv :=
  let u := KName.mkSimple "u"
  let ty := KExpr.sort (.param u)
  let wrap := KDecl.defn theoremName [u] (.forallE .anonymous ty ty) (.lam .anonymous ty (.bvar 0))
  let env := proofCall (.app (.const theoremName [l]) t)
  {env with decls := wrap :: env.decls}

#guard reflected (wrappedDomain .zero (.const (.mkSimple "True") [])) == some 1
#guard (checkDecisionCone (wrappedDomain (.succ .zero) boolTy) goal).toOption.isNone

-- Type-level lets can hide proofs. A wrapped predicate must be saturated.
#guard reflected (proofCall (.letE .anonymous boolTy (lit true) (.const (.mkSimple "True") []))) ==
  some 1
#guard (checkDecisionCone (proofCall (.letE .anonymous boolTy (lit true) boolTy)) goal).toOption.isNone
#guard
  let level := KLevel.succ .zero
  let pred := KExpr.forallE .anonymous boolTy (.sort .zero)
  let env := wrappedDomain level pred
  let ty := KExpr.app (.const theoremName [level]) pred
  let slot := CicErasureSim.proofDomain env [ty]
  slot (.app (.bvar 0) (lit true)) && !slot (.bvar 0) &&
    !slot (.app (.app (.bvar 0) (lit true)) (lit true))

-- An unknown projected telescope cannot turn a data operand into a proof.
#guard
  let f := KExpr.proj other 0 (.bvar 0)
  let slot := fun t => CicErasureSim.resultProofSlot (proofCall t) [boolTy] f (.const bad [])
  slot (.const (.mkSimple "True") []) && !slot boolTy && !slot (.sort .zero)
#guard (CicErasureSim.reduce 4 [] (.app true (.lam false (.nat 0)) .erased)).isNone

-- The same name in a live slot, or in an extra argument following an
-- erased slot, must still be resolved. A proposition itself stays live.
#guard reflected (proofCall (.const (.mkSimple "True") [])) == some 1
#guard (checkDecisionCone (proofCall boolTy) goal).toOption.isNone
#guard (checkDecisionCone (proofCall (.sort .zero)) goal).toOption.isNone
#guard (checkDecisionCone smuggle goal).toOption.isNone
#guard
  let ty := KExpr.const (.mkSimple "True") []
  let call := KExpr.mkApps (.const other []) [.const bad [], .const bad []]
  let env := test call [.defn other [] (.forallE .anonymous ty boolTy)
    (.lam .anonymous ty (lit false)), .axiomDecl bad [] ty]
  (checkDecisionCone env goal).toOption.isNone

/-- #tooth. Mutation of the immediate reverses the result. A different
    CMOV, stack underflow, and extra bytes after RET are all refused. -/
theorem tooth_bad_leaf :
    (checked yes).isSome = true ∧
    (checked (test (lit false))).isSome = true ∧
    verify ⟨yes,goal,[]⟩ ⟨push false ++ finishCode⟩ = false ∧
    execute (push true ++ push false ++ push false ++ select.set 7 0x45 ++ finishCode) [] = none ∧
    execute (select ++ finishCode) [] = none ∧
    execute (push true ++ finishCode ++ [0x90]) [] = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option exponentiation.threshold 512
set_option maxRecDepth 8192
def arithmetic : KEnv :=
  let num := fun n => KExpr.lit (.natVal n)
  let mul := KExpr.mkApps (.const (.mkStr2 "Nat" "mul") []) [num (2^130),num (2^129)]
  test (KExpr.mkApps (.const (.mkStr2 "Nat" "beq") []) [mul,num (2^259)])

theorem tooth_bignat_reflect :
    ((checked arithmetic).bind fun a => execute a.code []) = some 3 := by decide +kernel

end DecideTests
end Sinter.Cert
