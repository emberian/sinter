/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendOperator
import Sinter.Assurance.WholeSystemSpec

/-! Production arithmetic certification on decoded input files. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Arithmetic
open Frontend Perceus Erasure

structure Package (src : Source) (entry : KName) where
  env : KEnv
  module : AnfModule
  rc : AnfModule
  read : src.read entry = some env
  cone : ConePure env entry
  compiled : src.compile entry = some (module,rc)
  checked : Checked env entry module rc

/-- The source reader and compiler each run once. The returned package
retains their equations, so an unrelated table cannot be substituted. -/
def install (src : Source) (entry : KName) : Option (Package src entry) := do
  match read : src.read entry with
  | none => none
  | some env =>
    if h : checkCone env entry then
      match compiled : compileKernelToAnf env entry with
      | .error _ => none
      | .ok (m,r) => do
        let cert ← check compiled
        return ⟨env,m,r,read,checkCone_sound h,by
          rw [Source.compile,read]
          change (compileKernelToAnf env entry).toOption = _
          rw [compiled]; rfl,cert⟩
    else none

variable {src : Source} {entry : KName}

theorem Package.realized (pkg : Package src entry) :
    Realized pkg.env entry pkg.module pkg.rc := pkg.checked.proof

private theorem natArgs (ds : List AnfFunDecl) (xs : List Nat) :
    Arguments ds (xs.map (fun a => .core (.nat a))) (xs.map PureVal.nat) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.core (.nat _)) ih

/-- No source-run hypothesis is needed. In particular, a decoder which
never produces a CIC answer could not implement this interface. -/
theorem Package.evaluate (pkg : Package src entry) (xs : List Nat)
    (arity : xs.length = pkg.checked.arity) :
    let vs := xs.map PureVal.nat
    ∃ n, CicSemantics pkg.env entry
        ⟨xs.map (fun a => .core (.nat a)),.core (.nat n)⟩ ∧
      (∃ k, evalPureModule k pkg.module vs = some (.nat n)) ∧
      ∃ r h, Owned pkg.rc vs (.nat n) r h := by
  intro vs
  obtain ⟨n,src⟩ := pkg.checked.total xs arity
  obtain ⟨w,rep,k,run⟩ := pkg.realized.2.2 _ _ src (natArgs _ _)
  cases rep with
  | core related =>
    cases related
    exact ⟨n,src,⟨k,run⟩,pkg.checked.ownership run⟩

/-- The package discharges erasure, ABI shape, and RC insertion. The
four remaining stage arguments govern SSA execution, the heap and the
two installed files. Calls may contain arbitrary represented values. -/
theorem Package.trace (pkg : Package src entry)
    (lower : AnfToSsaLoweringSound) (heap : AllocatorRuntimeHeapSound)
    (x86 : X64UniversalIsaSound) (arm : Arm64UniversalIsaSound)
    {b : Images} {fmt : ElfFormat} (built : Built (optimized pkg.rc) b fmt)
    (capacity : TableFits pkg.rc) (calls : List Call)
    (valid : ∀ c ∈ calls, c.valid pkg.env entry pkg.module)
    (ranges : ∀ c ∈ calls, Lowering.ScalarSteps pkg.rc c.values)
    (placed : ∀ c ∈ calls, c.placed b) :
    Installation (optimized pkg.rc) b fmt ∧
      ∃ runs, Replay (Delivered pkg.module pkg.rc b) calls runs := by
  obtain ⟨wf,simulate⟩ := lowering_and_heap_iff.mp ⟨lower,heap⟩
  have pureWf := pkg.checked.wf
  have rcEq := pkg.realized.2.1
  have mid : Ir.checkModuleWf (optimized pkg.rc) = true := by
    rw [rcEq] at capacity ⊢
    exact (middleEnd.preserve Runtime.runtimeFuncs.size (wf _ pureWf capacity)).1
  refine ⟨built.install mid,replay_map ?_⟩
  intro c hc
  obtain ⟨source,input,packed⟩ := valid c hc
  obtain ⟨v,rep,k,run⟩ := pkg.realized.2.2 _ _ source input
  obtain ⟨rv,h,owned⟩ := pkg.checked.ownership run
  obtain ⟨bound,stable⟩ := owned.stable
  have exec := stable bound (Nat.le_refl _)
  have range := ranges c hc
  have safe : ∃ r : Run, r.args = c.words ∧ r.initial = c.world ∧
      r.safe (linked pkg.rc) ∧ r.decoded rv h := by
    rw [rcEq] at capacity range exec ⊢
    exact simulate pureWf capacity range exec packed
  obtain ⟨r,args,world,safety,decoded⟩ := safe
  have ready : Executed pkg.module pkg.rc c r :=
    Executed.of_safe rep run owned args world safety decoded
  obtain ⟨_,_,im,_⟩ := packed.packed
  exact ⟨r,Executed.deliver ready built mid im.valid.spatial (placed c hc) x86 arm⟩


namespace Dictionary
open CicErasureSim (evalCicApp)
open CicErasureSim.Examples

private def addName := KName.mkStr2 "HAdd" "hAdd"
private def adapter := KName.mkSimple "instHAdd"
private def std := KName.mkSimple "instAddNat"
private def root := KName.mkSimple "addViaClass"

private def projected (defs : List KDecl) : KEnv :=
  let d := call adapter [.zero] [nat,constE std]
  let body := call addName [.zero,.zero,.zero] [nat,nat,nat,d,.bvar 1,.bvar 0]
  {decls := .defn root [] (piE nat (piE nat nat)) (lam nat (lam nat body)) none :: defs}

private def ty := KExpr.app (.const (.mkSimple "Add") [.zero]) nat
private def replace := KDecl.defn std [] ty
  (call (.mkStr2 "Add" "mk") [.zero] [nat,constE (.mkStr2 "Nat" "sub")]) none

/-- The method and instance names remain identical in the two calls.
Only the presence of a transparent dictionary changes their meaning. -/
theorem precedence (a b : Nat) :
    evalCicApp 12 (projected []) root [.nat a,.nat b] = some (.nat (a+b)) ∧
    evalCicApp 12 (projected [replace]) root [.nat a,.nat b] = some (.nat (a-b)) ∧
    evalCicApp 12 (projected [.opaqueDecl std [] ty none]) root [.nat a,.nat b] = none ∧
    evalCicApp 12 (projected [.opaqueDecl adapter [] ty none]) root [.nat a,.nat b] = none ∧
    evalCicApp 12 (projected [.opaqueDecl addName [] ty none]) root [.nat a,.nat b] = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tooth_override :
    let openExport := projected []
    let supplied := projected [replace]
    (install (.kernel openExport) root).isSome = true ∧
    (install (.kernel supplied) root).isSome = true ∧
    evalCicApp 12 openExport root [.nat 7,.nat 3] ≠
      evalCicApp 12 supplied root [.nat 7,.nat 3] := by
  dsimp only
  refine ⟨by witness_refl,by witness_refl,?_⟩
  rw [(precedence 7 3).1,(precedence 7 3).2.1]
  intro bad
  cases bad

end Dictionary

end Sinter.Assurance.Arithmetic
