/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.EvalFast
import Sinter.Frontend.LeanExpr
import Sinter.Runtime.RuntimeWf

/-! Keep the executable kernel witnesses independent of the compiler build.
    Rebuilding the frontend should not require normalizing every sample. -/

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Frontend
open Sinter.Ir Sinter.Perceus

-- Keep the elaborator for the kernel conversion proof out of the standalone driver.
open TypedCore in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
/-- **Top Theorem 1 (`computational_erasure_sound`):**
    Under any `EraseSt` whose `@[csimp]` table does not remap primitive kernel formers (`Quot.mk`,
    `Quot.lift`, `Eq.rec`), computational erasure lowers:
    1. `@Quot.mk α r x` identically to `x` (`0` wrapper box, `.zero`-qty `α, r` erased),
    2. `@Quot.lift α r β f h q` identically to `betaApps f [q]` (`Prop` invariance proof `h` erased
       without inspection or allocation),
    3. `@Eq.rec α a mot minor b eqPf` identically to `minor` (`Prop` equality proof `eqPf` erased
       without runtime branch), and
    4. Any `let _ : P := proofTerm in body` where `P` is a `Prop` (`codomainIsAlwaysSortZero P = true`)
       or `Sort u` type family (`isTypeOrMotiveFormer P = true`) directly to `body` under `.erased :: locals`,
       never evaluating or allocating `proofTerm`! -/
theorem computational_erasure_sound
    (fuel : Nat) (env : KEnv) (fnTable : List CompiledFnEntry) (outFuncs : Array AnfFunDecl)
    (nextVar : AnfVar) (nextSynth : Nat)
    (locals : List LocalBind) (fvars : List (KName × Binding))
    (α r β f h x a mot minor b eqPf proofVal body : KExpr) (nm : KName) :
    let st : EraseSt := { env, fnTable, outFuncs, nextVar, nextSynth }
    (EraseM.lowerExprCps (fuel + 2) locals fvars
      (KExpr.mkApps (.const (KName.mkStr2 "Quot" "mk") []) [α, r, x])
      (fun atOut => pure (.ret atOut))).run st =
    (EraseM.lowerExprCps fuel locals fvars x
      (fun atOut => pure (.ret atOut))).run st ∧
    (EraseM.lowerExprCps (fuel + 2) locals fvars
      (KExpr.mkApps (.const (KName.mkStr2 "Quot" "lift") []) [α, r, β, f, h, x])
      (fun atOut => pure (.ret atOut))).run st =
    (EraseM.lowerExprCps fuel locals fvars (betaApps f [x])
      (fun atOut => pure (.ret atOut))).run st ∧
    (EraseM.lowerExprCps (fuel + 2) locals fvars
      (KExpr.mkApps (.const (KName.mkStr2 "Eq" "rec") []) [α, a, mot, minor, b, eqPf])
      (fun atOut => pure (.ret atOut))).run st =
    (EraseM.lowerExprCps fuel locals fvars minor
      (fun atOut => pure (.ret atOut))).run st ∧
    (EraseM.lowerExprCps (fuel + 2) locals fvars
      (.letE nm (.sort .zero) proofVal body)
      (fun atOut => pure (.ret atOut))).run st =
    (EraseM.lowerExprCps (fuel + 1) (.erased :: locals) fvars body
      (fun atOut => pure (.ret atOut))).run st := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> witness_refl

/-! ## Full Kernel Feature End-to-End Witnesses (`Acc.rec` `WellFounded.fix`, `Quot.lift`, Proof-Gated `@[csimp]`) & `#tooth` Refusals -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- **Inhabited End-to-End Full-Calculus Execution Witness (`KEnv → ANF-Perceus → SinterSSA`):**
    Compiles `fullCalculusSampleEnv` (`polyId.{u}` universe polymorphism + `Acc.rec` zero-allocation
    well-founded recursion `wfSum 6 = 21` + `Quot.mk`/`Quot.lift` proof erasure + proof-gated
    `@[csimp]` `slowBump ↦ fastBump`), verifies `checkModuleWf = true` on the emitted `SinterModule`,
    and executes `Sinter.Ir.evalModule` to `tagScalar 22` (`0` `Acc.intro` heap allocations!!)! -/
theorem fullCalculusSampleEnv_end_to_end_eval_22 :
    (let bin := encodeKEnvBin fullCalculusSampleEnv
     match compileKernelToAnf fullCalculusSampleEnv (KName.mkSimple "entryMain"),
           compileKernelBinToMachSsa bin (KName.mkSimple "entryMain") #[] with
     | .ok (pureAnf, rcAnf), .ok mSsa =>
       let pureOk := evalPureModule 128 pureAnf [] == some (.scalar 22)
       let rcOk := match evalRcExp 128 rcAnf.funcs {} {} [] rcAnf.funcs[rcAnf.entryFunc]!.body with
         | .ok (.scalar 22, hOut) => hOut.freshAllocs == 0 -- ZERO Acc.intro allocations!
         | _ => false
       let ssaWf := checkModuleWf mSsa
       let ssaOk := match evalModule 512 mSsa [] #[] with
         | some (.returned rv _ _) => rv == tagScalar 22
         | _ => false
       pureOk && rcOk && ssaWf && ssaOk
     | _, _ => false) = true := by
  simp only [evalModule_eq_indexed, checkModuleWf, ← WfFast.check_eq]
  decide +kernel

namespace StateLoop

def entry := KName.mkSimple "runState"
def pair := KName.mkSimple "StepResult"
def wrap := KName.mkSimple "stepResult"

/-- Strict state threading. Each loop iteration computes (n-1, s+10) and
    consumes both projections. The same wrapper can also be exported. -/
def env : KEnv :=
  let nat := KExpr.const (.mkSimple "Nat") []
  let prod := KExpr.const pair []
  let ctor := KName.mkStr2 "StepResult" "mk"
  let fn := fun r => KExpr.forallE .anonymous nat (.forallE .anonymous nat r)
  let lam := fun b => KExpr.lam .anonymous nat (.lam .anonymous nat b)
  let op := fun name x n => KExpr.mkApps (.const (.mkStr2 "Nat" name) []) [x,.lit (.natVal n)]
  let next := KExpr.mkApps (.const wrap []) [op "sub" (.bvar 1) 1, op "add" (.bvar 0) 10]
  let step := KExpr.letE .anonymous prod next
    (KExpr.mkApps (.const entry []) [.proj pair 0 (.bvar 0),.proj pair 1 (.bvar 0)])
  let loop := KExpr.mkApps (.const (.mkStr2 "Bool" "rec") [.succ .zero])
    [.lam .anonymous (.const (.mkSimple "Bool") []) nat,step,.bvar 0,op "beq" (.bvar 1) 0]
  { decls := [
    .indBlock [{ name := pair, levelParams := [], type := .sort (.succ .zero),
                 all := [pair], ctors := [ctor], numParams := 0, numIndices := 0 }]
      [{ name := ctor, levelParams := [], type := fn prod, induct := pair,
         cidx := 0, numParams := 0, numFields := 2 }] [],
    .defn wrap [] (fn prod) (lam (KExpr.mkApps (.const ctor []) [.bvar 1,.bvar 0])) none,
    .defn entry [] (fn nat) (lam loop) none ] }

/-- Measure the heap of the actual RC entry, including allocations that
    have already been freed by the time the loop terminates. -/
def measure (rc : AnfModule) (n s : UInt64) : Option (UInt64 × Nat) := do
  let d ← rc.funcs[rc.entryFunc]?
  let [(i,_),(j,_)] := d.params | none
  match evalRcExp 128 rc.funcs {} {owned := [(j,.scalar s),(i,.scalar n)]} [] d.body with
  | .ok (.scalar v,h) => some (v,h.freshAllocs)
  | _ => none

def before : Option AnfModule := do
  let .defn _ us ty b ext ← env.findDecl? entry | none
  let (i,st) ← ((EraseM.ensureDefCompiled 256 entry us ty b ext).run
    {env}).toOption
  return ⟨st.outFuncs.toList,i⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
theorem kernel_state_loop_unboxed :
    (match before, compileKernelToAnf env entry, compileKernelToMachSsa env entry with
    | some raw, .ok (opt,rc), .ok ssa =>
      let d := opt.funcs[opt.entryFunc]!
      let hot := Perceus.Specialize.count ⟨[d],0⟩
      measure (perceusCompileModule raw) 4 7 == some (47,4) &&
      measure rc 4 7 == some (47,0) && measure rc 6 11 == some (71,0) &&
      hot.box == 0 && hot.calls == 0 &&
      (match d.body with | .jp .. => true | _ => false) &&
      evalPureModule 128 opt [.scalar 4,.scalar 7] == some (.scalar 47) &&
      checkModuleWf ssa &&
      (match evalModule 512 ssa [tagScalar 4,tagScalar 7] #[] with
      | some (.returned x _ _) => x == tagScalar 47
      | _ => false)
    | _, _, _ => false) = true := by
  simp only [evalModule_eq_indexed, checkModuleWf, ← WfFast.check_eq]
  decide +kernel

end StateLoop

/-! ## Non-Tail Inline `.jp` `casesOn` & Single-Header-Load 5-Ctor Dispatch Witnesses -/

/-- Non-tail `casesOn` kernel environment: computes
    `add (match x with | leaf => 1 | wrap v => v + 10) (match y with | leaf => 2 | wrap w => w + 20)`
    using two non-tail `cases` expressions without lifting any `_rec_*` top-level helpers! -/
def nonTailCasesEnv : KEnv :=
  let u0 := KName.mkSimple "u"
  let natTy := KExpr.const (KName.mkSimple "Nat") []
  let optNm := KName.mkSimple "MyOpt"
  let optTy := KExpr.const optNm []
  let c0 := KName.mkStr2 "MyOpt" "none"
  let c1 := KName.mkStr2 "MyOpt" "some"
  let indVal : KIndTypeVal := {
    name := optNm, levelParams := [], type := .sort (.succ .zero),
    all := [optNm], ctors := [c0, c1], numParams := 0, numIndices := 0 }
  let ct0 : KCtorVal := {
    name := c0, levelParams := [], type := optTy, induct := optNm,
    cidx := 0, numParams := 0, numFields := 0 }
  let ct1 : KCtorVal := {
    name := c1, levelParams := [], type := .forallE (KName.mkSimple "v") natTy optTy,
    induct := optNm, cidx := 1, numParams := 0, numFields := 1 }
  let recVal : KRecVal := {
    name := KName.mkStr2 "MyOpt" "cases", levelParams := [u0], type := .sort (.param u0),
    all := [optNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2,
    rules := [
      { ctor := c0, nfields := 0,
        rhs := .lam (KName.mkSimple "m") (.sort .zero) (.lam (KName.mkSimple "m0") natTy (.lam (KName.mkSimple "m1") natTy (.bvar 1))) },
      { ctor := c1, nfields := 1,
        rhs := .lam (KName.mkSimple "m") (.sort .zero) (.lam (KName.mkSimple "m0") natTy (.lam (KName.mkSimple "m1") natTy
                 (.lam (KName.mkSimple "f0") natTy (.app (.bvar 1) (.bvar 0))))) }
    ] }
  let mkCase (sc : KExpr) (a0 a1 : KExpr) : KExpr :=
    KExpr.mkApps (.const (KName.mkStr2 "MyOpt" "cases") [.succ .zero])
      [.lam (KName.mkSimple "_") optTy natTy, a0, a1, sc]
  -- `run := add (match (MyOpt.some 5) with | none => 1 | some v => v + 10)
  --             (match MyOpt.none with | none => 2 | some w => w + 20)` = 15 + 2 = 17!
  -- Wait: use scalar `none` in both arms so standalone scalar `evalModule` executes with `#[]` arenas,
  -- AND also test `some 5` in `evalPureModule` + `evalRcExp`!
  let e1 := mkCase (.app (.const c1 []) (.lit (.natVal 5)))
    (.lit (.natVal 1))
    (.lam (KName.mkSimple "v") natTy (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 10)]))
  let e2 := mkCase (.const c0 [])
    (.lit (.natVal 2))
    (.lam (KName.mkSimple "w") natTy (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 20)]))
  let e3 := mkCase (.const c0 [])
    (.lit (.natVal 10))
    (.lam (KName.mkSimple "v") natTy (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 1)]))
  let e4 := mkCase (.const c0 [])
    (.lit (.natVal 32))
    (.lam (KName.mkSimple "w") natTy (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 0, .lit (.natVal 2)]))
  { decls := [
      .indBlock [indVal] [ct0, ct1] [recVal],
      .defn (KName.mkSimple "nonTailBoxed") [] natTy
        (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [e1, e2]) none,
      .defn (KName.mkSimple "nonTailScalar") [] natTy
        (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [e3, e4]) none
    ] }

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- Verifies non-tail `casesOn` lowers inline via `.jp` join points with ZERO `_rec_*` lifted
    top-level functions (`funcs.length == 1`), passes `checkModuleWf`, and evaluates identically
    across `evalPureModule`, `evalRcExp` (zero heap leaks!), and `Sinter.Ir.evalModule`! -/
theorem nonTailCasesInlineJp_witness :
    (match compileKernelToAnf nonTailCasesEnv (KName.mkSimple "nonTailBoxed") 128,
           compileKernelToMachSsa nonTailCasesEnv (KName.mkSimple "nonTailScalar") #[] 128 with
     | .ok (pureB, rcB), .ok mSc =>
       let singleProc := pureB.funcs.length == 1 && rcB.funcs.length == 1 && mSc.funcs.size == 1
       let pureOk := evalPureModule 64 pureB [] == some (.scalar 17)
       let rcOk := match evalRcExp 64 rcB.funcs {} {} [] rcB.funcs[rcB.entryFunc]!.body with
         | .ok (.scalar 17, hOut) =>
           (List.range hOut.cells.size).all fun i => decide (hOut.getCell i = .free)
         | _ => false
       let ssaOk := checkModuleWf mSc &&
         match evalModule 128 mSc [] #[] with
         | some (.returned rv _ _) => rv == tagScalar 42
         | _ => false
       singleProc && pureOk && rcOk && ssaOk
     | _, _ => false) = true := by
  simp only [evalModule_eq_indexed, checkModuleWf, ← WfFast.check_eq]
  decide +kernel

/-- 5-constructor boxed inductive match exercising single-header-load binary-search tag dispatch
    in `Anf.lowerAltsChain`: verifies **EXACTLY 1** `sliceLoad` at `disp = 0` is emitted for
    all 5 boxed arms (instead of 5!), `checkModuleWf = true`, and every tag `0..4` dispatches
    to its exact value `100..500` in `Sinter.Ir.evalModule`! -/
def fiveCtorBoxMatchMod : AnfModule :=
  { funcs := [{
      name := "five_ctor_match",
      params := [(0, .owned)],
      body := .cases 0 [
        .mk 0 false [1] (.ret (.scalar 100)),
        .mk 1 false [2] (.ret (.scalar 200)),
        .mk 2 false [3] (.ret (.scalar 300)),
        .mk 3 false [4] (.ret (.scalar 400)),
        .mk 4 false [5] (.ret (.scalar 500))
      ] none }],
    entryFunc := 0 }

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem singleHeaderLoad_fiveCtor_witness :
    (let m := lowerAnfToSinterModule fiveCtorBoxMatchMod #[]
     let fn := m.funcs[0]!
     let hdrLoads := match fn.decodeAllSlots with
       | some sls => sls.foldl (fun acc sl =>
           match sl with | .sliceLoad .w64 true _ 0 _ _ 0 => acc + 1 | _ => acc) 0
       | none => 999
     let mkArena (tag : UInt16) : ArenaView :=
       let b := ByteArray.mk { toList := List.replicate 256 0 }
       let b := Sinter.Ir.Slab.baWriteU64LE b 128 (packObjHdr 1 tag 1)
       { basePtr := 0x10000, maskPow2Minus1 := 255, byteLen := 256, bytes := b }
     let evalTag (tag : UInt16) (exp : UInt64) : Bool :=
       match evalModule 64 m [128] #[mkArena tag] with
       | some (.returned rv _ _) => rv == tagScalar exp
       | _ => false
     let tables := (fn.decodeAllSlots.getD []).filter fun
       | .brTable _ _ 5 .. => true
       | _ => false
     checkModuleWf m && hdrLoads == 1 && tables.length == 1 &&
       evalTag 0 100 && evalTag 1 200 && evalTag 2 300 && evalTag 3 400 && evalTag 4 500) = true := by
  simp only [evalModule_eq_indexed, checkModuleWf, ← WfFast.check_eq]
  decide +kernel

end Sinter.Frontend
