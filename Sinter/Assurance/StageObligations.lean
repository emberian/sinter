/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ClosureResult
import Sinter.Assurance.RcPath
import Sinter.Assurance.WorkerResults
import Sinter.Assurance.ElfDebug
import Sinter.Object.DarwinPort
import Sinter.Cert.ApexCorrectness
import Sinter.Cert.HeapInjection
import Sinter.Cert.LogicalRelation
import Sinter.Frontend.OleanGraph
import Sinter.Memory.X86Tso
import Sinter.Memory.ArmV8Mca
import Sinter.Runtime.RuntimeWf

/-! Specifications at the production compiler boundaries. Open classes are explicit
proof arguments. Only classes with actual proofs get global instances. -/
set_option autoImplicit false
namespace Sinter.Assurance
open Sinter.Ir Sinter.Frontend Sinter.Perceus Sinter.Cert Sinter.Object Sinter.Backend
open Sinter.Perceus.RcSound
open Sinter.Frontend.CicErasureSim
open Sinter.Cert.CertifiedDualIsaArtifact

/-- A pure exported cone has a computational entry and no foreign or
uninspectable declarations. Typing remains the exporting kernel's job. -/
def Transparent : KDecl → Prop
  | .axiomDecl .. | .opaqueDecl .. | .defn _ _ _ _ (some _) => False
  | _ => True

structure ConePure (env : KEnv) (entry : KName) : Prop where
  defined : ∃ ps ty body, env.findDecl? entry = some (.defn entry ps ty body none)
  declarations : ∀ d ∈ env.decls, Transparent d
  names : (env.decls.flatMap declaredNames).Nodup
  rewrites : VerifiedCsimpEnv env

/-- A call carries exact CIC values or mathematical inputs from the extended
semantics, including full UTF-8 payloads and nested arrays. -/
inductive BoundaryValue where
  | core (v : CicVal)
  | nat (v : Nat)
  | int (v : Int)
  | string (v : String)
  | array (xs : List BoundaryValue)

def magnitude (tag : UInt16) (n : Nat) : PureVal :=
  .ctor tag ((Runtime.BigNat.digits n).map PureVal.scalar)

mutual
inductive Represents (ds : List AnfFunDecl) : BoundaryValue → PureVal → Prop where
  | core {a b} : Related ds a b → Represents ds (.core a) b
  | nat (n) : Represents ds (.nat n)
      (if n < 2^62 then .scalar n.toUInt64 else magnitude bigNatObjTag n)
  | int (i : Int) : Represents ds (.int i)
      (if -(2^61) ≤ i ∧ i < 2^61 then .scalar i.toInt64.toUInt64
       else magnitude (if i < 0 then bigNegObjTag else bigNatObjTag) i.natAbs)
  | string (s : String) : Represents ds (.string s)
      (.array (s.toUTF8.data.toList.map fun b => .scalar b.toUInt64))
  | array {xs vs} : Arguments ds xs vs → Represents ds (.array xs) (.array vs)
inductive Arguments (ds : List AnfFunDecl) : List BoundaryValue → List PureVal → Prop where
  | nil : Arguments ds [] []
  | cons {x v xs vs} : Represents ds x v → Arguments ds xs vs →
      Arguments ds (x :: xs) (v :: vs)
end

/-- Production closures may differ in layout when they agree on calls,
fields and values. Incoming functions retain the reference convention. -/
inductive ReturnedValue (ds : List AnfFunDecl) : BoundaryValue → PureVal → Prop where
  | value {a b} : Represents ds a b → ReturnedValue ds a b
  | core {a b} : Observed ds a b → ReturnedValue ds (.core a) b

/-- Range of each input and result of the scalar signed runtime operation. -/
def Erasure.Fits (i : Int) := -(2^61) ≤ i ∧ i < 2^61

/-- Additional mathematical reduction rules for kernel bodies over large
values. Variables range over arbitrary data, including functional values.
The separate CIC rule below handles general higher-order applications. -/
inductive MathEval (env : KEnv) : List BoundaryValue → KExpr → BoundaryValue → Prop where
  | var {ρ i v} : ρ[i]? = some v → MathEval env ρ (.bvar i) v
  | nat {ρ} (n) : MathEval env ρ (.lit (.natVal n)) (.nat n)
  | str {ρ} (s) : MathEval env ρ (.lit (.strVal s)) (.string s)
  | letE {ρ name ty x body a v} : MathEval env ρ x a → MathEval env (a::ρ) body v →
      MathEval env ρ (.letE name ty x body) v
  | beta {ρ name ty x body a v} : MathEval env ρ x a → MathEval env (a::ρ) body v →
      MathEval env ρ (.app (.lam name ty body) x) v
  | delta {ρ n ty body v} : env.findDecl? n = some (.defn n [] ty body none) →
      MathEval env [] body v → MathEval env ρ (.const n []) v
  | add {ρ l r a b} : MathEval env ρ l (.nat a) → MathEval env ρ r (.nat b) →
      MathEval env ρ (.app (.app (.const (.mkStr2 "Nat" "add") []) l) r) (.nat (a+b))
  | mul {ρ l r a b} : MathEval env ρ l (.nat a) → MathEval env ρ r (.nat b) →
      MathEval env ρ (.app (.app (.const (.mkStr2 "Nat" "mul") []) l) r) (.nat (a*b))
  | signed {ρ l r a b} : MathEval env ρ l (.int a) → MathEval env ρ r (.int b) →
      Erasure.Fits a → Erasure.Fits b → Erasure.Fits (a+b) →
      MathEval env ρ (.app (.app (.const (.mkStr2 "Int" "add") []) l) r) (.int (a+b))

inductive Invoke (env : KEnv) : List BoundaryValue → KExpr → List BoundaryValue → BoundaryValue → Prop where
  | done {ρ e v} : MathEval env ρ e v → Invoke env ρ e [] v
  | bind {ρ n ty body x xs v} : Invoke env (x::ρ) body xs v →
      Invoke env ρ (.lam n ty body) (x::xs) v

/-- The I/O of a pure exported entry is a sequence of calls and replies. -/
structure Event where
  args : List BoundaryValue
  reply : BoundaryValue

/-- The mask and values are in binder order. Only the call boundary drops
zero-quantity slots. Source evaluation still sees the entire telescope. -/
def liveArgs {α : Type} (wrap : α → BoundaryValue) (mask : Mask) (xs : List α) :=
  (mask.zip xs).filterMap fun (erased,v) => if erased then none else some (wrap v)

def runtimeArgs := liveArgs BoundaryValue.core

/-- Use exactly the lambda classifier and context extension of readExpr.
The extended evaluator also accepts bodies outside the decoder's language,
so inspecting binders must be independent of decoding the body. -/
def invokeMask (env : KEnv) (ctx : List Binder) : KExpr → Mask
  | .lam _ ty body =>
    let x := binder env ctx ty
    x.zero :: invokeMask env (x :: ctx) body
  | _ => []

/-- Every consumed lambda contributes exactly one bit. Thus zip cannot
silently discard a live suffix, even for a dependent telescope. -/
theorem Invoke.mask_length {env ρ body xs v} (call : Invoke env ρ body xs v)
    (ctx : List Binder) : (invokeMask env ctx body).length = xs.length := by
  induction call generalizing ctx with
  | done ev => cases ev <;> rfl
  | bind _ ih => simp only [invokeMask,List.length_cons,ih]

def mathArgs (env : KEnv) (body : KExpr) (xs : List BoundaryValue) :=
  liveArgs id (invokeMask env [] body) xs

/-- Like CIC closure application, keep one de Bruijn slot per binder but
give zero-quantity binders their unique erased value. Preserve even an
unmatched suffix so that Invoke.mask_length still rejects extra actuals. -/
def mathSlots : Mask → List BoundaryValue → List BoundaryValue
  | z :: zs, x :: xs => (if z then .core .erasedTypeOrProp else x) :: mathSlots zs xs
  | _, xs => xs

theorem mathSlots_length (ms : Mask) (xs : List BoundaryValue) :
    (mathSlots ms xs).length = xs.length := by
  induction ms generalizing xs with
  | nil => rfl
  | cons z zs ih => cases xs <;> simp [mathSlots,ih]

theorem mathSlots_live (ms : Mask) (xs : List BoundaryValue) :
    liveArgs id ms (mathSlots ms xs) = liveArgs id ms xs := by
  induction ms generalizing xs with
  | nil => rfl
  | cons z zs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases z
      · exact congrArg (List.cons x) (ih xs)
      · exact ih xs

inductive CicSemantics (env : KEnv) (entry : KName) : Event → Prop where
  | kernel {fuel xs v us fn} :
      CicErasureSim.decode env (.const entry us) = .ok fn → fn.mask.length = xs.length →
      evalCicApp fuel env entry xs us = some v →
      CicSemantics env entry ⟨runtimeArgs fn.mask xs, .core v⟩
  | math {ps ty body xs v} : env.findDecl? entry = some (.defn entry ps ty body none) →
      Invoke env [] body (mathSlots (invokeMask env [] body) xs) v →
      CicSemantics env entry ⟨mathArgs env body xs,v⟩

/- Source scoping is independent of RC insertion and all SSA validators. -/
namespace Syntax
abbrev Scope := List AnfVar
abbrev Joins := List (Nat × Nat)

def atom (Γ : Scope) : AnfAtom → Bool
  | .var x => Γ.contains x
  | .scalar _ => true

def arity (p : AnfModule) (i n : Nat) :=
  p.funcs[i]?.any fun d => d.params.length == n

def rhs (p : AnfModule) (Γ : Scope) : AnfRhs → Bool
  | .atom a | .arrayReserve a => atom Γ a
  | .prim _ a b | .arrayReplicate a b => atom Γ a && atom Γ b
  | .ctorBox _ xs | .returnFields _ xs | .mkArray xs | .runtimeCall _ xs => xs.all (atom Γ)
  | .directCall i xs => arity p i xs.length && xs.all (atom Γ)
  | .mkPap i n xs => arity p i n && xs.length < n && xs.all (atom Γ)
  | .papData tag targets n xs => targets[tag.toNat]?.any (fun (i,k) => arity p i k && k == n) &&
      xs.all (atom Γ)
  | .applyN f xs => atom Γ f && xs.all (atom Γ)
  | .dispatch targets f xs => targets.all (fun (i,n) => arity p i n) && atom Γ f && xs.all (atom Γ)
  | .projField x _ | .readResult x .. | .arrayLen x => Γ.contains x
  | .arrayGet x i _ | .arrayPushCow x i => Γ.contains x && atom Γ i
  | .arraySwapCow x i j | .arraySetCow x i j => Γ.contains x && atom Γ i && atom Γ j
  | .reuseCtor .. => false

mutual
def body (p : AnfModule) (Γ : Scope) (js : Joins) (e : AnfExp) (strict := true) : Bool :=
  match e with
  | .ret a => atom Γ a
  | .jmp i xs => js.lookup i == some xs.length && xs.all (atom Γ)
  | .tailCall i xs => arity p i xs.length && xs.all (atom Γ)
  | .letVal x r b _ => rhs p Γ r && body p (x::Γ) js b strict
  | .ifScalar c a b => atom Γ c && body p Γ js a strict && body p Γ js b strict
  | .jp j ps a b => (!strict || (js.lookup j).isNone) && decide ps.Nodup &&
      body p (ps++Γ) ((j,ps.length)::js) a strict &&
      body p Γ ((j,ps.length)::js) b strict
  | .cases x as d => Γ.contains x && arms p Γ js as strict && match d with
      | none => true
      | some b => body p Γ js b strict
  | _ => false
def arms (p : AnfModule) (Γ : Scope) (js : Joins) (as : List AnfAlt) (strict := true) : Bool :=
  match as with
  | [] => true
  | .mk _ _ ps b :: bs => decide ps.Nodup && body p (ps++Γ) js b strict && arms p Γ js bs strict
end

/-- Only a direct call to a multiple-result worker introduces a snapshot
whose lanes can be read. The scalar pass has no such slots. Track their
names separately from ordinary owners. NoShadowDecl makes this environment
unambiguous, including in join bodies and case arms. -/
def resultBinder (worker : Nat → Bool) (slots : Scope) (x : AnfVar) : AnfRhs → Scope
  | .directCall i _ => if worker i then x :: slots else slots
  | _ => slots

/-- The malformed-call path emits the reserved procedure index. In
particular a table size bound cannot make a missing operand valid.
The pure linker uses `runtimeFuncs`, which ends just before the process
port. Only `processRuntime` supplies that additional call target. -/
def runtimeShape (n : Nat) (op : RuntimeOp) (processPort := false) : Bool :=
  match op with
  | .numeric op => n == op.arity
  | .scalarFp op => n == op.arity
  | .bytes op => n == op.abi.2.length
  | .process _ => processPort && n ≤ 2
  | .literal _ => n == 0
  | .natLiteral _ => true
  | .atomicLoadU64 | .atomicFenceSeqCst | .objectTag | .arrayPop
  | .ref .new | .ref .get | .ref .take | .promoteShared | .recvLinear => n == 1
  | .atomicStoreU64 | .atomicFetchAddU64 | .atomicFetchOrU64 | .ref _ => n == 2
  | .atomicCasU64 | .sendLinear => n == 3
  | .perform => n == 4
  | .flat k op => 1 ≤ k && k ≤ 8 && match op with
    | .reserve => n == 1
    | .literal => n % k == 0
    | .replicate | .push => n == k + 1
    | .set => n == k + 2
    | .swap => n == 3
    | .read field _ => field < k && n == 2

def resultOp (scalar : Bool) (slots : Scope) : AnfRhs → Bool
  | .runtimeCall op xs => !scalar || runtimeShape xs.length op
  | .readResult x .. => slots.contains x
  | .returnFields .. | .papData .. | .dispatch .. => !scalar
  | _ => true

/-- The RC pass never releases an aggregate snapshot. A call whose
result is discarded cannot use the worker convention. -/
def resultUsed (worker : Nat → Bool) (x : AnfVar) (b : AnfExp) : AnfRhs → Bool
  | .directCall i _ => !worker i || expMentionsVar x b
  | _ => true

mutual
def results (scalar : Bool) (worker : Nat → Bool) (slots : Scope) : AnfExp → Bool
  | .letVal x r b _ => resultOp scalar slots r && resultUsed worker x b r &&
      results scalar worker (resultBinder worker slots x r) b
  | .jp _ ps a b => (!scalar || decide (ps.length ≤ 255)) &&
      results scalar worker slots a && results scalar worker slots b
  | .ifScalar _ a b => results scalar worker slots a && results scalar worker slots b
  | .cases _ as d => resultArms scalar worker slots as && match d with
      | none => true
      | some b => results scalar worker slots b
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => results scalar worker slots b
  | _ => true
def resultArms (scalar : Bool) (worker : Nat → Bool) (slots : Scope) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ b :: bs => results scalar worker slots b && resultArms scalar worker slots bs
end
end Syntax

/-- Scope before alpha conversion and without the live-label check.
Kept for the necessity proofs and raw-source theorems. -/
def LexicalScope (p : AnfModule) : Prop :=
  p.entryFunc < p.funcs.length ∧ ∀ d ∈ p.funcs,
    (d.params.map Prod.fst).Nodup ∧ Syntax.body p (d.params.map Prod.fst) [] d.body false = true

/-- The frontend freshens value names before insertion. Labels are not
renamed, so a new join must also be fresh among its lexical ancestors.
Self-jumps in the step and continuation are still in scope. -/
def PureScope (p : AnfModule) : Prop :=
  p.entryFunc < p.funcs.length ∧ ∀ d ∈ p.funcs,
    NoShadowDecl d = true ∧ Syntax.body p (d.params.map Prod.fst) [] d.body = true

/-- Lexical provenance and the producer/consumer protocol are separate.
A mention on an unexecuted path cannot transfer any payload. -/
def ResultSources (p : AnfModule) : Prop :=
  ∀ d ∈ p.funcs, (Syntax.results false (fun i => p.funcs[i]?.any fun w =>
    w.signature.returns.isSome) [] d.body && WorkerResults.check p d) = true

/-- A scanned value can carry either an aligned pointer or an immediate.
A raw word, vector, floating register or local scratch pointer has a
different calling convention. -/
def taggedSlot : SlotRep → Bool
  | .tagged63 | .scannedPtr _ => true
  | _ => false

/-- One public result and one tagged word per formal. Apply to every
procedure, including non-entry workers. The scalar lowerer also rejects
vector locals and encodes the parameter count in one byte. -/
def scalarSignature (d : AnfFunDecl) : Bool :=
  taggedSlot d.signature.result && d.signature.returns.isNone &&
    d.paramReps.all taggedSlot && decide (d.params.length ≤ 255) &&
    !d.layout.slots.any (fun (_,rep,_) => rep == .v128)

/-- A scalar interface has no result lanes. Closure data and dispatch
pseudo-operations must have been expanded, and every join needs a
representable block parameter count. -/
def scalarDecl (d : AnfFunDecl) : Bool :=
  scalarSignature d && Syntax.results true (fun _ => false) [] d.body

def ScalarABI (p : AnfModule) := p.funcs.all scalarDecl = true

namespace Syntax

mutual
theorem results_of_scalar (e : AnfExp)
    (ok : results true (fun _ => false) [] e = true) : results false (fun _ => false) [] e = true := by
  cases e with
  | letVal x r b rep =>
    rw [results,Bool.and_eq_true] at ok ⊢
    have nil : resultBinder (fun _ => false) [] x r = [] := by cases r <;> rfl
    rw [nil] at ok ⊢
    obtain ⟨allowed,used⟩ := Bool.and_eq_true_iff.mp ok.1
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,used⟩,results_of_scalar b ok.2⟩
    cases r <;> first | rfl | contradiction
  | jp _ _ a b =>
    simp only [results,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨rfl,results_of_scalar a ok.1.2⟩,results_of_scalar b ok.2⟩
  | ifScalar _ a b =>
    rw [results,Bool.and_eq_true] at ok ⊢
    exact ⟨results_of_scalar a ok.1, results_of_scalar b ok.2⟩
  | cases _ as d =>
    cases d with
    | none =>
      simp only [results,Bool.and_true] at ok ⊢
      exact arms_of_scalar as ok
    | some b =>
      simp only [results,Bool.and_eq_true] at ok ⊢
      exact ⟨arms_of_scalar as ok.1,results_of_scalar b ok.2⟩
  | dup _ b | drop _ b | dropReuse _ b | reset _ _ _ _ b => exact results_of_scalar b ok
  | _ => rfl

theorem arms_of_scalar (as : List AnfAlt)
    (ok : resultArms true (fun _ => false) [] as = true) : resultArms false (fun _ => false) [] as = true := by
  match as with
  | [] => rfl
  | .mk _ _ _ b :: bs =>
    rw [resultArms,Bool.and_eq_true] at ok ⊢
    exact ⟨results_of_scalar b ok.1, arms_of_scalar bs ok.2⟩
end
end Syntax

theorem ScalarABI.single {p : AnfModule} (abi : ScalarABI p) (d) (hd : d ∈ p.funcs) :
    d.signature.returns = none := by
  have ok := List.all_eq_true.mp abi d hd
  simp only [scalarDecl,scalarSignature,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  exact ok.1.1.1.1.2

/-- No extra admission check at the apex. The scalar ABI already rules
out the reads for which ownership needs a multiple-result producer. -/
theorem ScalarABI.resultSources {p : AnfModule} (abi : ScalarABI p) : ResultSources p := by
  have ordinary : (fun i : Nat => p.funcs[i]?.any fun d => d.signature.returns.isSome) =
      (fun _ => false) := by
    funext i
    cases h : p.funcs[i]? with
    | none => rfl
    | some d => simp [abi.single d (List.mem_of_getElem? h)]
  intro d hd
  have noWorkers : p.funcs.any (·.signature.returns.isSome) = false := by
    apply List.any_eq_false.mpr
    intro w hw
    simp [abi.single w hw]
  rw [ordinary,WorkerResults.check,noWorkers,Bool.not_false,Bool.true_or,Bool.and_true]
  exact Syntax.results_of_scalar _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp abi d hd)).2

/-- Erasure and ownership concern lexical scope even for programs that
require another ABI. The SSA stages additionally need scalar signatures. -/
def PureWf (p : AnfModule) := PureScope p ∧ ScalarABI p

namespace Lowering

/-- A narrow primitive reads unsigned payloads and produces another
payload. Check the RC words before the tag shift can discard their high
bit. Wide locals and signed runtime operations have their own encodings. -/
def Point.inRange : Point → Prop
  | .exp _ e _ (.letVal _ (.prim op a b) _ rep) _ =>
    rep.wide = false → ∀ x y, e.peekAtom a = .ok (.scalar x) →
      e.peekAtom b = .ok (.scalar y) →
      x.toNat < 2^63 ∧ y.toNat < 2^63 ∧ (evalAnfPrim op x y).toNat < 2^63
  | _ => True

/-- The bound applies along the actual source path, including calls,
joins, and dead intermediate results. It makes no claim about SSA. -/
def Along (ds : List AnfFunDecl) (start : Point) (P : Point → Prop) :=
  ∀ q, Walk (Edge ds) start q → P q

abbrev InRange (ds : List AnfFunDecl) (start : Point) := Along ds start Point.inRange

def TaggedSteps (rc : AnfModule) (xs : List PureVal) :=
  ∀ d, rc.funcs[rc.entryFunc]? = some d → d.params.length = xs.length →
    InRange rc.funcs (initial rc xs d)

/-- The immediate form admitted by the signed and unsigned scalar ABIs.
Only the unsigned part can be read back by a logical shift for arithmetic. -/
def Taggable (x : UInt64) : Prop :=
  x.toNat < 2^63 ∨ -(2^61) ≤ x.toInt64.toInt ∧ x.toInt64.toInt < 0

/-- At a tagged use, inspect the source value, including one carried
through a join, a formal, a projection or a previous binding. -/
def FitsAtom (e : RcEnv) (a : AnfAtom) :=
  ∀ x, e.peekAtom a = .ok (.scalar x) → Taggable x

def FitsAtoms (e : RcEnv) (as : List AnfAtom) :=
  ∀ a ∈ as, FitsAtom e a

/-- Check transfers into tagged slots. A constructor's unscanned suffix
and a wide local keep their bits. PAP arguments have their own boxing
adapter. Literal conditions are tested directly before any tag shift. -/
def Point.representable : Point → Prop
  | .exp _ e _ (.ret a) _ => FitsAtom e a
  | .exp _ e _ (.ifScalar (.var x) ..) _
  | .exp _ e _ (.cases x ..) _ => FitsAtom e (.var x)
  | .exp _ e _ (.jmp _ as) _
  | .exp _ e _ (.tailCall _ as) _
  | .exp _ e _ (.letVal _ (.directCall _ as) ..) _
  | .exp _ e _ (.letVal _ (.mkArray as) ..) _ => FitsAtoms e as
  | .exp _ e _ (.letVal _ (.atom a) _ rep) _ => rep.wide = false → FitsAtom e a
  | .exp _ e _ (.letVal _ (.ctorBox _ as) _ rep) _
  | .exp _ e _ (.letVal _ (.reuseCtor _ _ as) _ rep) _ =>
    FitsAtoms e (as.take (as.length - rep.rawCount))
  | .exp _ e _ (.letVal _ (.arrayReplicate _ a) ..) _
  | .exp _ e _ (.letVal _ (.arraySetCow _ _ a) ..) _
  | .exp _ e _ (.letVal _ (.arrayPushCow _ a) ..) _ => FitsAtom e a
  | _ => True

/-- Source-only obligations, separate from validation and from execution
of the image. The primitive condition alone misses literal transfers. -/
def ScalarSteps (rc : AnfModule) (xs : List PureVal) :=
  TaggedSteps rc xs ∧ ∀ d, rc.funcs[rc.entryFunc]? = some d → d.params.length = xs.length →
    Along rc.funcs (initial rc xs d) Point.representable

end Lowering

structure FrontendCicErasureSound : Prop where
  erase : ∀ {env entry p rc}, ConePure env entry →
    compileKernelToAnf env entry = .ok (p,rc) →
    PureScope p ∧ rc = perceusCompileModule p ∧
      ∀ e xs, CicSemantics env entry e → Arguments p.funcs e.args xs →
        ∃ v, ReturnedValue p.funcs e.reply v ∧ ∃ fuel, evalPureModule fuel p xs = some v

structure Owned (rc : AnfModule) (xs : List PureVal) (v : PureVal)
    (r : RcVal) (h : RcHeap) : Prop where
  stable : ∃ bound, ∀ k ≥ bound, evalRcModule k rc xs = .ok (r,h)
  safe : ∀ k a, evalRcModule k rc xs ≠ .error (.useAfterFree a) ∧
    evalRcModule k rc xs ≠ .error (.zeroRefCount a)
  value : ValRel h r v
  exactCounts : Exact h r

structure PerceusRcHeapSound : Prop where
  insert : ∀ {p xs v k}, PureScope p → ResultSources p → evalPureModule k p xs = some v →
    ∃ r h, Owned (perceusCompileModule p) xs v r h

abbrev Arenas := Array ArenaView
abbrev AbiWords := List UInt64
def linked (rc : AnfModule) := Tmc.lower rc Runtime.runtimeFuncs
def optimized (rc : AnfModule) := checkedMiddleEndFrom Runtime.runtimeFuncs.size (linked rc)

open LogicalRelation
/-- A signed small value uses the same low 63 bits as the native
integer ABI. Full-width words may instead occupy an unscanned box. -/
def EncodedWord (w : World) (ρ : HeapInjection.Injection) : RcVal → UInt64 → Prop
  | .ptr a, y => y = ρ a
  | .scalar x, y =>
    (Lowering.Taggable x ∧ y = tagScalar x) ∨
    ∃ b, w.At y b ∧ b.scan = [] ∧ b.raw = [x]

def EncodedList (w : World) (ρ : HeapInjection.Injection) : List RcVal → AbiWords → Prop
  | [], [] => True
  | x::xs, y::ys => EncodedWord w ρ x y ∧ EncodedList w ρ xs ys
  | _, _ => False

/-- Dynamic objects use size, capacity and payload at +8, +16, +24.
Their allocation must fit before the next live header. The two static
count bytes on the header do not bound a limb or byte array. -/
def Buffer (w : World) (p : UInt64) (b : LogicalRelation.Block) (len stride : Nat) :=
  let cap := (Ir.Slab.baReadU64LE w.heap.bytes (p.toNat+16)).toNat
  let stop := p.toNat + 24 + cap*stride
  b.fields = [] ∧ (Ir.Slab.baReadU64LE w.heap.bytes (p.toNat+8)).toNat = len ∧
    len ≤ cap ∧ stop ≤ w.heap.byteLen.toNat ∧
    ∀ q c, w.At q c → p < q → stop ≤ q.toNat

/-- Raw rows have no per-row pointer or header. Length and capacity count rows,
while the high byte counts words per row. Every initialized word is untagged. -/
def RawBuffer (w : World) (p : UInt64) (b : LogicalRelation.Block)
    (k : Nat) (rows : List AbiWords) :=
  b.tag = rawArrayObjTag ∧ b.stride = k.toUInt8 ∧ 1 ≤ k ∧ k ≤ 8 ∧
  (∀ row ∈ rows, row.length = k) ∧ Buffer w p b rows.length (k*8) ∧
  Stored w.heap (p+24) rows.flatten

def PayloadWith (w : World) (p : UInt64) (encode : List RcVal → AbiWords → Prop)
    (b : LogicalRelation.Block) : ObjPayload → Prop
  | .ctor t fs => b.tag = t ∧
      if t = bigNatObjTag ∨ t = bigNegObjTag then
        ∃ limbs : AbiWords, fs = limbs.map RcVal.scalar ∧ Buffer w p b limbs.length 8 ∧
          Stored w.heap (p+24) limbs
      else encode fs b.fields
  | .pap f n fs => b.tag = closureObjTag ∧ f < 2^16 ∧ n < 2^16 ∧ fs.length < 2^16 ∧
      ∃ words, b.fields = packPapMeta f.toUInt64 n.toUInt64 fs.length.toUInt64 :: words ∧
        encode fs words
  | .array vs =>
      (b.tag = arrayObjTag ∧ Buffer w p b vs.length 8 ∧
        ∃ words, encode vs words ∧ Stored w.heap (p+24) words) ∨
      (b.tag = byteArrayTag ∧ Buffer w p b vs.length 1 ∧
        ∀ i v, vs[i]? = some v → ∃ x : UInt8, v = .scalar x.toUInt64 ∧
          w.heap.bytes[p.toNat+24+i]? = some x) ∨
      (vs = [] ∧ ∃ k, RawBuffer w p b k [])

abbrev Payload (w : World) (p : UInt64) (ρ : HeapInjection.Injection) :=
  PayloadWith w p (EncodedList w ρ)

structure Physical (h : RcHeap) (ρ : HeapInjection.Injection) (w : World) : Prop where
  valid : HeapOK w
  distinct : ∀ i j, h.getCell i ≠ .free → h.getCell j ≠ .free → ρ i = ρ j → i = j
  cells : ∀ a n pl, h.getCell a = .live n pl →
    ∃ b, w.At (ρ a) b ∧ w.rc (ρ a) b = n ∧ Payload w (ρ a) ρ b pl

def PackedImage (xs : List PureVal) (args : AbiWords) (w : World) : Prop :=
  let (vs,h) := encodeArgs {} xs
  ∃ ρ, Physical h ρ w ∧ EncodedList w ρ vs args

/-- The limit must occupy a full control word within the declared arena,
not merely in the padding of its backing storage. -/
def HeapLimit (w : World) :=
  16 ≤ w.heap.byteLen.toNat ∧ Ir.Slab.baReadU64LE w.heap.bytes 8 = w.heap.byteLen

def PackedArgs (xs : List PureVal) (args : AbiWords) (w : World) :=
  HeapLimit w ∧ PackedImage xs args w

/-- A generic decoder also accepts boxes of small scalars. The calling
convention must select their immediate representation before a guard or
primitive reads the payload. Pointers and large boxes retain their usual
physical interpretation. -/
def CanonicalWords : List RcVal → AbiWords → Prop
  | [], [] => True
  | .ptr _ :: xs, _ :: ys => CanonicalWords xs ys
  | .scalar x :: xs, y :: ys =>
    (Lowering.Taggable x → y = tagScalar x) ∧ CanonicalWords xs ys
  | _, _ => False

/-- Enforce the same representation on roots and nested inputs. Reuse
the layout relation so raw limbs and byte buffers are never tagged. -/
def ScalarArgs (xs : List PureVal) (args : AbiWords) (w : World) :=
  HeapLimit w ∧
  let (vs,h) := encodeArgs {} xs
  ∃ ρ, Physical h ρ w ∧ EncodedList w ρ vs args ∧ CanonicalWords vs args ∧
    ∀ a n pl, h.getCell a = .live n pl →
      ∃ b, w.At (ρ a) b ∧ PayloadWith w (ρ a)
        (fun fs ws => EncodedList w ρ fs ws ∧ CanonicalWords fs ws) b pl

theorem ScalarArgs.packed {xs args w} (ok : ScalarArgs xs args w) : PackedArgs xs args w := by
  refine ⟨ok.1,?_⟩
  obtain ⟨ρ,im,words,_⟩ := ok.2
  exact ⟨ρ,im,words⟩

/-- The public heap and worklist retain their address extents. Guest
memory is framed byte-for-byte on this pure path, including on failure. -/
def Preserved (a b : Arenas) : Prop :=
  Isolated b ∧ a.size = b.size ∧ ∀ i v, a[i]? = some v →
    ∃ u, b[i]? = some u ∧ v.basePtr = u.basePtr ∧ v.byteLen = u.byteLen ∧
      v.maskPow2Minus1 = u.maskPow2Minus1 ∧ (2 ≤ i → u.bytes = v.bytes)

/-- Only allocator exhaustion is a resource trap in the SSA semantics.
Stack limits are checked against native stack-pointer transitions below. -/
inductive Result where
  | answer (word : UInt64)
  | outOfMemory

def Result.outcome (mem : Arenas) (log : List ObserveSnap) : Result → StepOutcome
  | .answer n => .returned n mem log
  | .outOfMemory => .trapped 10 mem log

/-- An observed trap code alone cannot establish a clean failure. Require
an execution prefix entering an allocator's failure block. In buildAlloc
the edge from block 10 to 20 is the failed retry after the final drain.
The other edge into that block is a bad layout, which is excluded. -/
def OomEdge (s t : ExecState) :=
  (s.funcId = Runtime.procAllocIdx ∧ s.blkId = 10 ∧ t.funcId = s.funcId ∧ t.blkId = 20) ∨
  (s.funcId = ArrayLayout.alloc ∧ t.funcId = s.funcId) ∨
  (s.funcId = ByteOp.idx .reserve ∧ t.funcId = s.funcId)

/-- Reachability with heap boundaries checked at each step. The relation
keeps the state just before a terminal instruction to distinguish failure
paths which share a trap code. -/
inductive SafeSteps (m : SinterModule) (baseViews : Arenas) :
    Nat → ExecState → ExecState → Prop where
  | zero (s) : Preserved baseViews s.arenas → SafeSteps m baseViews 0 s s
  | step {k s t u} : stepState m s = some (.next t) → Preserved baseViews s.arenas →
      SafeSteps m baseViews k t u → SafeSteps m baseViews (k+1) s u

structure Run where
  args : AbiWords
  initial : World
  fuel : Nat
  final : Arenas
  log : List ObserveSnap
  result : Result

def Run.exec (r : Run) (m : SinterModule) :=
  evalModule r.fuel m r.args r.initial.views = some (r.result.outcome r.final r.log)

def Run.safeWith (r : Run) (m : SinterModule) (edge : ExecState → ExecState → Prop) : Prop :=
  ∃ start, LogicalRelation.start (CompositionalLink.closedEnv m) m.entryFunc r.args #[]
    r.initial.views = some start ∧
    match r.result with
    | .answer n => ∃ k s, k < r.fuel ∧ SafeSteps m r.initial.views k start s ∧
        stepState m s = some (.returned n r.final r.log)
    | .outOfMemory => ∃ k s t, k+1 < r.fuel ∧ SafeSteps m r.initial.views k start s ∧
        stepState m s = some (.next t) ∧ edge s t ∧
        stepState m t = some (.trapped 10 r.final r.log)

def Run.safe (r : Run) (m : SinterModule) := r.safeWith m OomEdge

def Run.decoded (r : Run) (v : RcVal) (h : RcHeap) : Prop :=
  Preserved r.initial.views r.final ∧
  ∃ w : World, w.views = r.final ∧ HeapOK w ∧
    match r.result with
    | .answer n => ∃ ρ, Physical h ρ w ∧ EncodedWord w ρ v n
    | .outOfMemory => (Ir.Slab.baReadU64LE w.heap.bytes 8) = w.heap.byteLen

/-- Count the entire linked table, including runtime and generated workers.
Overflow is signalled by the empty table, which also satisfies the upper bound. -/
def TableFits (rc : AnfModule) : Prop :=
  0 < (linked rc).funcs.size ∧ (linked rc).funcs.size ≤ 65535

structure AnfToSsaLoweringSound : Prop where
  wf : ∀ p, PureWf p → TableFits (perceusCompileModule p) →
    checkModuleWf (linked (perceusCompileModule p)) = true
  lower : ∀ {p xs v h k args w}, PureWf p → TableFits (perceusCompileModule p) →
    Lowering.ScalarSteps (perceusCompileModule p) xs →
    evalRcModule k (perceusCompileModule p) xs = .ok (v,h) → ScalarArgs xs args w →
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec (linked (perceusCompileModule p))

structure AllocatorRuntimeHeapSound : Prop where
  heap : ∀ {p xs v h k} (r : Run), PureWf p → TableFits (perceusCompileModule p) →
    Lowering.ScalarSteps (perceusCompileModule p) xs →
    evalRcModule k (perceusCompileModule p) xs = .ok (v,h) →
    ScalarArgs xs r.args r.initial → r.exec (linked (perceusCompileModule p)) →
    r.safe (linked (perceusCompileModule p)) ∧ r.decoded v h

def Equivalence (m n : SinterModule) : Prop :=
  ∀ args mem o, (∀ k, evalModule k m args mem = some o → evalModule k n args mem = some o) ∧
    ((∃ k, evalModule k n args mem = some o) ↔ ∃ k, evalModule k m args mem = some o)

class MiddleEndRegionSound : Prop where
  region : ∀ m r cache k (s : ExecState), Core.evalRegion m cache (Core.elaborateRegion s.regs.size r) k s =
    Core.evalRegion m cache r k s
  /-- Before compaction even fuel exhaustion agrees with the structured evaluator. -/
  lower : ∀ start k m args mem, evalModule k (Core.RegionLower.lowerFrom start m) args mem =
    Core.evalFunc k m args mem
  /-- Evaluation preservation does not depend on a successful validator. -/
  equivalent : ∀ start m, Equivalence m (checkedMiddleEndFrom start m)
  preserve : ∀ {m} start, checkModuleWf m = true →
    checkModuleWf (checkedMiddleEndFrom start m) = true ∧ Equivalence m (checkedMiddleEndFrom start m)
  wasm : ∀ {raw entry m}, Wasm.compileWasmBinary raw entry = some m →
    ∃ n, Wasm.compileWasmBinaryTier2 raw entry = some n ∧ checkModuleWf n = true ∧ Equivalence m n

open DebugSym Elf64Exe

open ZellicX86 in
def ElfLayout (img code : ByteArray) (cfg : Launch) :=
  let rd := Elf64Host.rdByte img
  let h := ElfHeader.read rd
  let p := Phdr.read rd h.phoff
  elfMagic rd = true ∧ h.type = ET_EXEC ∧ h.machine = EM_X86_64 ∧
  (readPhdrs rd h.phoff h.phnum).map Phdr.type = [PT_LOAD,stackType] ∧
  p.flags = 5 ∧ p.offset = 0 ∧ p.filesz = img.size ∧ p.memsz = img.size ∧
  p.vaddr + startOff = h.entry ∧ h.entry < p.vaddr + p.filesz ∧
  img.extract codeOff img.size = code ∧ cfg.arity ≤ 5 ∧
  (∃ stub, startBytes cfg = some stub ∧
    img.extract startOff (startOff + stub.length) = ByteArray.mk ⟨stub⟩) ∧
  ∀ off ∈ cfg.targets, base + codeOff + off < base + img.size ∧ base + codeOff + off < 2^32

open NativePorts.Darwin in
def MachLayout (img : ByteArray) :=
  u32 img 0 = 0xfeedfacf ∧ u32 img 4 = 0x0100000c ∧ u32 img 12 = 2 ∧
  u32 img 16 = 13 ∧ u32 img 20 = 776 ∧ 32 + u32 img 20 < img.size ∧
  u64 img 280 % page = 0 ∧ u64 img 296 % page = 0 ∧
  u64 img 288 = page ∧ u64 img 296 + page ≤ img.size ∧
  u32 img 720 = 0x80000028 ∧ u64 img 728 = NativePorts.Darwin.codeOff ∧
  u32 img 792 = 29 ∧ u32 img 796 = 16 ∧
  u32 img 536 + 16*u32 img 540 = u32 img 544 ∧ u32 img 544 + u32 img 548 ≤ u32 img 800 ∧
  u32 img 800 % 16 = 0 ∧ u32 img 800 + u32 img 804 = img.size ∧
  u32 img 800 + 128 + 32 * big img (u32 img 800 + 52) = img.size ∧
  ∃ body : ByteArray, ∃ header : List UInt8, body.size = u32 img 800 ∧ header.length = 128 ∧
    img.data.toList = body.data.toList ++ header ++ digestBytes body

class ContainerLoaderSound : Prop where
  elf : ∀ {cfg code img xs}, writeWithSymbols cfg code xs = some img →
    ElfLayout (img.extract 0 (codeOff+code.size)) code cfg ∧ ElfSymbols img (xs.size+1)
  elfDebug : ∀ {cfg code img xs m wit heap sources runtime},
    writeWithDebug cfg code xs m wit heap sources runtime = some img →
    ElfDebugLayout img code cfg xs m wit heap sources runtime ∧ ElfSymbols img (xs.size+1) 10
  static : ∀ {cfg code img}, writeStandaloneElf64Exe cfg code = some img →
    ElfLayout img code cfg ∧ img.size = codeOff + code.size ∧
      ∃ stub pad, startBytes cfg = some stub ∧ startOff + stub.length + pad = codeOff ∧
        img.data.toList = exeHeader (codeOff + code.size) ++ stub ++ List.replicate pad 0 ++ code.data.toList
  darwin : ∀ {cfg code names img}, NativePorts.Darwin.executable cfg code names = some img →
    MachLayout img
  mach : ∀ {code xs entry img}, NativePorts.writeStandaloneMachO64Exe code xs entry = some img →
    MachLayout img
  symbols : ∀ {xs start addr size m}, emitMachO64Symtab xs start addr size = some m →
    u32 m.command 12 = xs.size ∧ ∀ i < xs.size,
      start + 16*i + 16 ≤ u32 m.command 16 ∧ u32 m.command 16 ≤ start + m.payload.size
  elfHost : ∀ exports code rodata,
    let h := ZellicX86.ElfHeader.read (Elf64Host.rdByte (Elf64Host.writeHostElf64So exports code rodata))
    h.type = ZellicX86.ET_DYN ∧ h.machine = ZellicX86.EM_X86_64 ∧
      h.phoff = 64 ∧ h.phentsize = 56 ∧ h.phnum = 5
  staticHost : ∀ exports code rodata,
    let img := Elf64Host.writeHostElf64So exports code rodata
    img.size < 2^64 → ElfAudit img
  machHost : ∀ name exports code,
    let img := MachO64Host.writeHostMachO64Dylib name exports code
    0 < exports.length ∧ exports.length < 2^32 → img.size < 2^32 → DarwinAudit img

/-- A machine history has to account for every changed byte at the step
where the change occurs. Initial writes may precede the call. -/
abbrev ReadByte := BitVec 64 → BitVec 8
def Projection {E : Type} (g : Memory.ImmExec E) (n : Nat) (mem : Nat → ReadByte) :=
  (∀ k < n, ∀ a, mem k a ≠ mem (k+1) a →
    ∃ i, g.Write a.toNat i ∧ g.sn i = k+1 ∧ ((g.ev i).byte a.toNat).toBitVec = mem (k+1) a) ∧
  (∀ c i, g.Write c i → g.sn i ≤ n ∧ c < 2^64 ∧
    ((g.ev i).byte c).toBitVec = mem (g.sn i) (BitVec.ofNat 64 c)) ∧
  (∀ c i, g.Read c i → 0 < g.sn i ∧ g.sn i ≤ n ∧ c < 2^64 ∧
    ((g.ev i).byte c).toBitVec = mem (g.sn i-1) (BitVec.ofNat 64 c))

def ImageAt (read : ReadByte) (baseAddr : Nat) (bs : ByteArray) :=
  ∀ i b, bs[i]? = some b → read (BitVec.ofNat 64 (baseAddr+i)) = b.toBitVec

def Contents (read : ReadByte) (vs : Arenas) :=
  ∀ (i : Nat) (v : ArenaView), vs[i]? = some v → ImageAt read v.basePtr.toNat v.bytes

def TableAt (read : BitVec 64 → BitVec 64) (table : BitVec 64) (vs : Arenas) :=
  ∀ i v, vs[i]? = some v →
    let a := table + BitVec.ofNat 64 (32*i)
    read a = v.basePtr.toBitVec ∧ read (a+8) = v.maskPow2Minus1.toBitVec ∧ read (a+16) = v.byteLen.toBitVec

def InArena (vs : Arenas) (a : BitVec 64) :=
  ∃ v ∈ vs.toList, v.basePtr.toNat ≤ a.toNat ∧ a.toNat < v.basePtr.toNat + v.bytes.size

/-- A protected red zone below the caller's stack. No intermediate step,
including the last step before a trap, may modify unrelated memory. -/
def Framed (before after : ReadByte) (low high : BitVec 64) (vs : Arenas) :=
  ∀ a, ¬ InArena vs a → (a < low ∨ high ≤ a) → after a = before a

def XRead (s : ZellicX86.State) : ReadByte := s.proc.mm.mem.readByte
def ARead (s : ArmState) : ReadByte := fun a => read_mem_bytes 1 a s
def xBase := base + codeOff
def aBase := NativePorts.Darwin.base + NativePorts.Darwin.codeOff + NativePorts.Darwin.userOff

namespace Placement

/-- A half-open physical byte interval. Zero-length tables and argument
areas occupy no addresses, including inside another interval. -/
structure Span where
  start : Nat
  bytes : Nat

def Span.apart (a b : Span) :=
  a.bytes = 0 ∨ b.bytes = 0 ∨ a.start + a.bytes ≤ b.start ∨ b.start + b.bytes ≤ a.start

def Span.clear (a : Span) (vs : Arenas) :=
  a.start + a.bytes ≤ 2^64 ∧ ∀ (i : Nat) (v : ArenaView), vs[i]? = some v →
    a.apart ⟨v.basePtr.toNat,v.bytes.size⟩

/-- File and text may coincide or nest. Each must be separate from the
descriptor table, the caller's stack and every byte of every arena.
Isolated accounts for the remaining pairs of arenas. -/
structure Separated (vs : Arenas) (file text table stack : Span) : Prop where
  image : file.clear vs
  code : text.clear vs
  descriptors : table.clear vs
  window : stack.clear vs
  imageTable : file.apart table
  imageStack : file.apart stack
  codeTable : text.apart table
  codeStack : text.apart stack
  tableStack : table.apart stack

/-- The caller reserves space below SP. Above it are the incoming words,
including the x86 return address. The reservation is independent of the
monitor's budget, which remains universally quantified. -/
def layout (origin textBase : Nat) (img code : ByteArray) (vs : Arenas)
    (reserve incoming : Nat) (table sp : BitVec 64) :=
  reserve ≤ sp.toNat ∧
  Separated vs ⟨origin,img.size⟩ ⟨textBase,code.size⟩ ⟨table.toNat,32 * vs.size⟩
    ⟨sp.toNat - reserve,reserve + 8 * incoming⟩

def x64 (origin : Nat) (img code : ByteArray) (args : AbiWords) (vs : Arenas)
    (reserve : Nat) (table sp : BitVec 64) :=
  sp.toNat % 16 = 8 ∧ layout origin xBase img code vs reserve (1 + (args.length - 5)) table sp

def arm64 (origin : Nat) (img code : ByteArray) (args : AbiWords) (vs : Arenas)
    (reserve : Nat) (table sp : BitVec 64) :=
  sp.toNat % 16 = 0 ∧ layout origin aBase img code vs reserve (args.length - 7) table sp

end Placement

def XEntry (origin : Nat) (img code : ByteArray) (entry : Nat) (args : AbiWords) (vs : Arenas)
    (s : ZellicX86.State) :=
  let r := s.cpu.gpr
  let read := Cfg.X.word s.proc.mm.mem
  ImageAt (XRead s) origin img ∧ ImageAt (XRead s) xBase code ∧
    s.cpu.rip.toNat = xBase + entry ∧ Contents (XRead s) vs ∧ TableAt read r.rdi vs ∧
    r.rsp.toNat % 16 = 8 ∧
    ∀ i a, args[i]? = some a →
      ([r.rsi,r.rdx,r.rcx,r.r8,r.r9][i]?.getD (read (r.rsp + BitVec.ofNat 64 (8*(i-4))))) = a.toBitVec

/-- X0 is the view table. User arguments occupy X1 through X7, then
eight-byte stack slots starting at SP. The return address is in X30. -/
def AEntry (origin : Nat) (img code : ByteArray) (entry : Nat) (args : AbiWords) (vs : Arenas) (s : ArmState) :=
  let sp := read_gpr 64 31 s
  ImageAt (ARead s) origin img ∧
    (∀ i, 4*i < code.size → fetch_inst (BitVec.ofNat 64 (aBase+4*i)) s =
      some (Ir.Slab.baReadU32LE code (4*i)).toBitVec) ∧
    (read_pc s).toNat = aBase + entry ∧ read_pc s ≠ read_gpr 64 30 s ∧ Contents (ARead s) vs ∧
    TableAt (fun a => read_mem_bytes 8 a s) (read_gpr 64 0 s) vs ∧ sp.toNat % 16 = 0 ∧
    ∀ i a, args[i]? = some a →
      (if i < 7 then read_gpr 64 (BitVec.ofNat 5 (i+1)) s
       else read_mem_bytes 8 (sp + BitVec.ofNat 64 (8*(i-7))) s) = a.toBitVec

def XExit (s t : ZellicX86.State) : StepOutcome → Prop
  | .returned v mem _ =>
    let a := s.cpu.gpr
    let b := t.cpu.gpr
    b.rax = v.toBitVec ∧ t.cpu.rip = Cfg.X.word s.proc.mm.mem a.rsp ∧ b.rsp = a.rsp + 8 ∧
      b.rbx = a.rbx ∧ b.rbp = a.rbp ∧ b.r12 = a.r12 ∧ b.r13 = a.r13 ∧ b.r14 = a.r14 ∧
      b.r15 = a.r15 ∧ Contents (XRead t) mem
  | .trapped _ mem _ => XRead t t.cpu.rip = 0x0f ∧ XRead t (t.cpu.rip + 1) = 0x0b ∧ Contents (XRead t) mem
  | .next _ => False

def AExit (s t : ArmState) : StepOutcome → Prop
  | .returned v mem _ => read_gpr 64 0 t = v.toBitVec ∧ read_pc t = read_gpr 64 30 s ∧
      read_gpr 64 31 t = read_gpr 64 31 s ∧
      (∀ i : Fin 11, read_gpr 64 (BitVec.ofNat 5 (19+i.val)) t =
        read_gpr 64 (BitVec.ofNat 5 (19+i.val)) s) ∧
      (∀ i : Fin 8, read_sfp 64 (BitVec.ofNat 5 (8+i.val)) t =
        read_sfp 64 (BitVec.ofNat 5 (8+i.val)) s) ∧ Contents (ARead t) mem
  | .trapped _ mem _ => fetch_inst (read_pc t) t = some Arm64.encBrk.toBitVec ∧ Contents (ARead t) mem
  | .next _ => False

/-- A stack monitor stops before committing a transition which would
cross the caller's byte budget. No arbitrary timeout qualifies. Choosing
a budget of 2^64 rules out this alternative altogether. -/
def StackLimit (top next : BitVec 64) (budget : Nat) :=
  next.toNat + budget < top.toNat

def profile : ZellicX86.Profile :=
  { Scalar.baseProfile with feat := { Scalar.baseProfile.feat with bmi1 := true, sse41 := true } }

/-- Replay a closed call from the entry inside the executable mapping.
The arbitrary cursor and quiet oracle still determine all choices inside
instructions. Memory observations must admit a FIFO/locked replay. -/
def XExecutionFrom (origin : Nat) (img code : ByteArray) (entry : Nat) (args : AbiWords)
    (vs : Arenas) (o : StepOutcome) (s : ZellicX86.State) :=
  XEntry origin img code entry args vs s ∧
  ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor budget,
    ∃ n, ∃ states : Nat → ZellicX86.State, ∃ events, ∃ g : Memory.ImmExec (Fin events),
      states 0 = s ∧
      (∀ k ≤ n, ∃ j, ZellicX86.run profile oracle k s cursor = (.running (states k),[],j) ∧
        ¬ StackLimit s.cpu.gpr.rsp (states k).cpu.gpr.rsp budget ∧
        (∃ j ≤ k, Framed (XRead s) (XRead (states k)) (states j).cpu.gpr.rsp s.cpu.gpr.rsp vs)) ∧
      (XExit s (states n) o ∨ ∃ t j,
        ZellicX86.run profile oracle (n+1) s cursor = (.running t,[],j) ∧
        StackLimit s.cpu.gpr.rsp t.cpu.gpr.rsp budget) ∧
      Projection g n (fun k => XRead (states k)) ∧
      Nonempty (Memory.TsoMachine.Replay g)

def XExecution (origin : Nat) (img code : ByteArray) (entry : Nat) (args : AbiWords)
    (vs : Arenas) (o : StepOutcome) :=
  ∃ s, XExecutionFrom origin img code entry args vs o s

def AExecutionFrom (origin : Nat) (img code : ByteArray) (entry : Nat) (args : AbiWords)
    (vs : Arenas) (o : StepOutcome) (s : ArmState) :=
  AEntry origin img code entry args vs s ∧ ∀ budget,
    ∃ n events, ∃ g : Memory.ImmExec (Fin events),
      (∀ k ≤ n, let t := _root_.run k s
        read_err t = .None ∧ ¬ StackLimit (read_gpr 64 31 s) (read_gpr 64 31 t) budget ∧
        ∃ j ≤ k, Framed (ARead s) (ARead t) (read_gpr 64 31 (_root_.run j s)) (read_gpr 64 31 s) vs) ∧
      (AExit s (_root_.run n s) o ∨
        (read_err (_root_.run (n+1) s) = .None ∧
         StackLimit (read_gpr 64 31 s) (read_gpr 64 31 (_root_.run (n+1) s)) budget)) ∧
      Projection g n (fun k => ARead (_root_.run k s)) ∧
      Memory.ArmV8Consistent g ∧ Memory.Arm.Compiled g

def AExecution (origin : Nat) (img code : ByteArray) (entry : Nat) (args : AbiWords)
    (vs : Arenas) (o : StepOutcome) :=
  ∃ s, AExecutionFrom origin img code entry args vs o s

/-- A raw mapping is available for every emission, including procedures
whose signatures exceed the CLI argument limit. A file-backed mapping
additionally relates the exact executable to that same emission. -/
inductive XMapping (code : ByteArray) (entry : Nat) : Nat → ByteArray → Prop where
  | raw : XMapping code entry xBase code
  | static {cfg : Launch} {img} : cfg.entry = entry →
      writeStandaloneElf64Exe cfg code = some img → XMapping code entry base img
  | file {cfg : Launch} {names img} : cfg.entry = entry →
      writeWithSymbols cfg code names = some img → XMapping code entry base img
  | debug {cfg : Launch} {names img m wit heap sources runtime} : cfg.entry = entry →
      writeWithDebug cfg code names m wit heap sources runtime = some img →
      XMapping code entry base img

inductive AMapping (code : ByteArray) (entry : Nat) : Nat → ByteArray → Prop where
  | raw : AMapping code entry aBase code
  | file {cfg : Launch} {names img} : cfg.entry = entry →
      NativePorts.Darwin.executable cfg code names = some img →
      AMapping code entry NativePorts.Darwin.base img

structure X64UniversalIsaSound : Prop where
  simulate : ∀ {m code w}, checkModuleWf m = true → X64.emitModuleX64 m = some (code,w) →
    ∀ {origin img}, XMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img →
      ∀ {args vs k o reserve}, Isolated vs →
        (∃ table sp, Placement.x64 origin img code args vs reserve table sp) →
        evalModule k m args vs = some o →
        ∃ s : ZellicX86.State,
          Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
          XExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o s

structure Arm64UniversalIsaSound : Prop where
  simulate : ∀ {m code w}, checkModuleWf m = true → Arm64.emitModuleArm64 m = some (code,w) →
    ∀ {origin img}, AMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img →
      ∀ {args vs k o reserve}, Isolated vs →
        (∃ table sp, Placement.arm64 origin img code args vs reserve table sp) →
        evalModule k m args vs = some o →
        ∃ s : ArmState,
          Placement.arm64 origin img code args vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
          AExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o s

/- These are Lean classes. Register the open contracts after generating
their projections so each projection takes an explicit proof argument.
Ordinary class syntax inserts an instance binder on every projection,
which would require a global instance before a discharge exists. -/
attribute [class] FrontendCicErasureSound PerceusRcHeapSound AnfToSsaLoweringSound
  AllocatorRuntimeHeapSound X64UniversalIsaSound Arm64UniversalIsaSound

end Sinter.Assurance
