/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringScope

/-! User-to-user tail calls under the production linker. A caller needs
the callee's address and signature, independently of its body. This makes
the argument apply equally to forward edges and mutually recursive ones. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Perceus.LowerM Sinter.Runtime Cert

def forward (name : String) (i : Nat) : AnfFunDecl :=
  {name,params := [],body := .tailCall i []}

variable (name : String) (i j : Nat) (ds : List AnfFunDecl) (a : CallTable) (c : LowerContext)

private theorem tail_rc (n fresh : Nat) (known : VarBits) (info : LiveInfo) :
    elabLive false (n+1) (fun i => ds[i]?) {} known [] fresh info (.tailCall i []) =
      (.tailCall i [],fresh) := by
  rw [elabLive]
  cases ds[i]? with
  | none => rfl
  | some d => cases d; simp only [List.zip_nil_right]; rfl

private theorem forward_rc : perceusCompileDecl ds (forward name i) = forward name i := by
  unfold perceusCompileDecl compileDeclWith
  let r := elabLive false (255+1) (fun i => ds[i]?) {} {} [] 1000
    (.build (.tailCall i [])) (.tailCall i [])
  change {forward name i with body := r.1, nextFreshId := r.2} = _
  unfold r
  rw [tail_rc]
  rfl

private theorem forwardEligible : Tmc.eligible j (forward name i) = false := by
  change ((if i != j || true then some false else none) == some true) = false
  simp

private theorem forward_lower :
    (lowerWithOrigins c.enabled c.table runtimeFuncs.size (forward name i) c.fuel Scalar.fuse
      c.applyOne none a.wide none a.stubs c.applyTwo c.applyThree c.drop).2.1 =
      lowerAnfDecl runtimeFuncs (forward name i) := by witness_refl

-- Preserve the control flow of the terminal check in WfFast.block so
-- kernel conversion reduces all but the lookup in the open call table.
private def targetCheck (n : UInt16) (mods : List SinterFunc) : Bool :=
  if let some f := mods[n.toNat]? then true && f.arity == 0 && f.retTy == .i64 && true else false

private theorem forward_check (mods : List SinterFunc) :
    WfFast.check mods (lowerAnfDecl runtimeFuncs (forward name i)) =
      (targetCheck (runtimeFuncs.size+i).toUInt16 mods && true) := by witness_refl

-- A lowering error produces an empty block array. Even this case must
-- still be located at its own ordinal and fail the actual row check.
private theorem output_header (d : AnfFunDecl) :
    let f := (lowerOne Scalar.fuse Tmc.eligible a c d).1
    f.retTy = .i64 ∧ (f.arity.toNat = d.params.length ∨
      (f.arity = 0 ∧ f.blocks = #[] ∧ ∀ mods, WfFast.check mods f = false)) := by
  unfold lowerOne lowerOneWithOrigins lowerWithOrigins
  dsimp only
  by_cases small : d.params.length ≤ 255
  · split
    · exact ⟨rfl,.inr ⟨rfl,rfl,fun _ => rfl⟩⟩
    · refine ⟨rfl,.inl ?_⟩
      change (d.params.map Prod.fst).length.toUInt8.toNat = d.params.length
      rw [List.length_map,Nat.toUInt8,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  · have large : (d.params.map Prod.fst).length > 255 := by simpa using Nat.lt_of_not_ge small
    simp only [ite_eq_left large]
    exact ⟨rfl,.inr ⟨rfl,rfl,fun _ => rfl⟩⟩

variable {p : AnfModule} {f : SinterFunc}

/-- A source call resolves to a real slot with the declared ABI or to
an empty procedure which fails validation. This covers every arity and
arbitrary caller and callee bodies, without an SSA validity assumption. -/
theorem target_header (fit : TableFits (perceusCompileModule p))
    {n : Nat} (valid : Syntax.arity p i n = true) :
    ∃ t, (image p).funcs.toList[(runtimeFuncs.size+i).toUInt16.toNat]? = some t ∧
      t.retTy = .i64 ∧ (t.arity.toNat = n ∨
        (t.arity = 0 ∧ t.blocks = #[] ∧ ∀ mods, WfFast.check mods t = false)) := by
  obtain ⟨d,get,arity⟩ := (Option.any_eq_true _ _).mp valid
  have someTable : (image p).funcs ≠ #[] := by
    intro h
    have pos := fit.1
    change 0 < (image p).funcs.size at pos
    rw [h] at pos
    exact Nat.lt_irrefl _ pos
  have index : (perceusCompileModule p).funcs[i]? = some (perceusCompileDecl p.funcs d) := by
    simp only [perceusCompileModule,compileDeclsIndexed_eq,List.getElem?_map,get,Option.map_some]
  obtain ⟨t,atT,c,_,_,_,rfl⟩ := linked_at someTable index
  have lt := (Array.getElem?_eq_some_iff.mp atT).choose
  have bound := fit.2
  rw [Nat.toUInt16,UInt16.toNat_ofNat',Nat.mod_eq_of_lt (by omega),Array.getElem?_toList,
      ← beq_iff_eq.mp arity]
  exact ⟨_,atT,output_header _ _ (perceusCompileDecl p.funcs d)⟩

/-- For a nullary target even the failure header has the correct ABI.
The separate obligation on the callee still rejects a failed body. -/
theorem nullary_target (fit : TableFits (perceusCompileModule p))
    (valid : Syntax.arity p i 0 = true) :
    ∃ t, (image p).funcs.toList[(runtimeFuncs.size+i).toUInt16.toNat]? = some t ∧
      t.arity = 0 ∧ t.retTy = .i64 := by
  obtain ⟨t,atT,result,h⟩ := target_header i fit valid
  exact ⟨t,atT,h.elim (fun eq => UInt8.toNat_inj.mp eq) And.left,result⟩

def choose (name : String) (i k : Nat) : AnfFunDecl :=
  {name,params := [(0,.borrowed)],signature := .scalars [0] true
   body := .ifScalar (.var 0) (.tailCall i []) (.tailCall k [])}

variable (k : Nat)

private theorem choose_rc : perceusCompileDecl ds (choose name i k) = choose name i k := by
  unfold perceusCompileDecl compileDeclWith
  let info := LiveInfo.build (choose name i k).body
  let known := VarBits.ofList [0]
  let r := elabLive false (255+1) (fun i => ds[i]?) {} known [] 1000
    info (.ifScalar (.var 0) (.tailCall i []) (.tailCall k []))
  change {choose name i k with body := r.1, nextFreshId := r.2} = _
  unfold r
  rw [elabLive]
  simp only [Bool.false_eq_true,↓reduceIte,tail_rc (n := 254)]
  rfl

private theorem chooseEligible (ni : i ≠ j) (nk : k ≠ j) : Tmc.eligible j (choose name i k) = false := by
  change ((((· || ·) <$> (if i != j || false then some false else none)) <*>
    (if k != j || false then some false else none)) == some true) = false
  simp [ni,nk]
  decide

private theorem lower_without_loop (d : AnfFunDecl) (eligible : Tmc.eligible c.self d = false)
    (other : hasSelfTail c.self d.body = false) :
    (lowerOne Scalar.fuse Tmc.eligible a c d).1 =
      (lowerWithOrigins c.enabled c.table c.runtimeSize d c.fuel Scalar.fuse
      c.applyOne none a.wide none a.stubs c.applyTwo c.applyThree c.drop).2.1 := by
  unfold lowerOne lowerOneWithOrigins
  rw [eligible]
  unfold lowerWithOrigins
  simp only [Bool.false_eq_true,↓reduceIte,other]

private theorem choose_check (mods : List SinterFunc) :
    WfFast.check mods
      (lowerWithOrigins c.enabled c.table runtimeFuncs.size (choose name i k) c.fuel Scalar.fuse
      c.applyOne none a.wide none a.stubs c.applyTwo c.applyThree c.drop).2.1 =
       (targetCheck (runtimeFuncs.size+i).toUInt16 mods && (targetCheck (runtimeFuncs.size+k).toUInt16 mods && true)) := by
  witness_refl

private theorem check_target (fit : TableFits (perceusCompileModule p)) (ok : Syntax.arity p i 0 = true) :
    targetCheck (runtimeFuncs.size+i).toUInt16 (image p).funcs.toList = true := by
  obtain ⟨t,h,a,r⟩ := nullary_target i fit ok
  simp only [targetCheck,h,a,r]
  rfl

/-- A forwarding edge targets a different row. Direct self recursion
uses a loop header instead. A unary branch may target the same nullary
procedure on both edges. -/
inductive Routed (j : Nat) : AnfFunDecl → Prop where
  | worker {d} : Worker d → Routed j d
  | forward (name : String) (i : Nat) : i ≠ j → Routed j (Lowering.forward name i)
  | choose (name : String) (i k : Nat) : Routed j (Lowering.choose name i k)

variable {j : Nat} {d : AnfFunDecl}

theorem Routed.wf (route : Routed j d) (wf : PureWf p)
    (fit : TableFits (perceusCompileModule p))
    (atD : p.funcs[j]? = some d)
    (em : Emits (perceusCompileModule p) (perceusCompileDecl p.funcs d,j) f) :
    WfFast.check (image p).funcs.toList f = true := by
  obtain ⟨c,base,id,_,rfl⟩ := em
  change c.self = j at id
  have ok := (wf.1.2 d (List.mem_of_getElem? atD)).2
  cases route with
  | worker src => exact src.wf _ _ _ _ base
  | forward name i ne =>
    change (Syntax.arity p i 0 && true) = true at ok
    rw [Bool.and_true] at ok
    have otherTail : hasSelfTail c.self (Lowering.forward name i).body = false := by
      simp [Lowering.forward,hasSelfTail,id,ne]
    rw [forward_rc,lower_without_loop _ _ _ (forwardEligible name i _) otherTail, base, forward_lower,forward_check,
      check_target _ fit ok]
    rfl
  | choose name i k =>
    change (true && (Syntax.arity p i 0 && true) && (Syntax.arity p k 0 && true)) = true at ok
    simp only [Bool.and_true,Bool.true_and,Bool.and_eq_true] at ok
    have other : ∀ x, Syntax.arity p x 0 = true → x ≠ c.self := by
      rw [id]
      rintro _ isNull rfl
      simp [Syntax.arity,atD] at isNull
      cases isNull
    have ni := other i ok.1
    have nk := other k ok.2
    have otherTail : hasSelfTail c.self (Lowering.choose name i k).body = false := by
      simp [Lowering.choose,hasSelfTail,ni,nk]
    rw [choose_rc,lower_without_loop _ _ _ (chooseEligible name i _ k ni nk)
      otherTail, base, choose_check, check_target _ fit ok.1,
      check_target _ fit ok.2]
    rfl

theorem Routed.no_apply (route : Routed j d) (ds : List AnfFunDecl) :
    expHasApplyN (perceusCompileDecl ds d).body = false := by
  cases route with
  | worker src => exact src.no_apply _
  | forward => rw [forward_rc]; rfl
  | choose => rw [choose_rc]; rfl

theorem Routed.check (route : Routed j d) (wf : PureWf p) (hd : d ∈ p.funcs) :
    checkDecl p.funcs d (perceusCompileDecl p.funcs d) = true := by
  obtain ⟨clean,source⟩ := wf.1.2 d hd
  have finish (prog : Ownership.Program d.body) := (prog.structured wf.2.single source).check clean
  cases route with
  | worker src => exact src.check wf hd
  | forward => exact finish (.tail _ _)
  | choose => exact finish (.branch (.tail _ _) (.tail _ _))

/-- Callers can be discharged in mixed tables even when proving the
callees themselves or validating extra dispatchers is still pending. -/
theorem wf_routed_remaining (wf : PureWf p) (fit : TableFits (perceusCompileModule p)) :
    checkModuleWf (image p) = true ↔ RemainingExcept p Routed :=
  wf_except wf fit Routed (fun _ _ _ atD route => route.wf wf fit atD)

private theorem routed_no_apply (src : ∀ j d, p.funcs[j]? = some d → Routed j d) :
    modHasApplyN (perceusCompileModule p) = false := by
  simp only [modHasApplyN,perceusCompileModule,compileDeclsIndexed_eq,List.any_eq_false,List.forall_mem_map]
  intro d hd
  obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp hd
  rw [(src j _ (List.getElem?_eq_getElem h)).no_apply]
  decide

/-- The stage conclusion for arbitrary mixtures and arbitrary call depth.
The only bound concerns the actual representable linked table. -/
theorem routed_stages (wf : PureWf p)
    (src : ∀ j d, p.funcs[j]? = some d → Routed j d) :
    (TableFits (perceusCompileModule p) ↔ checkModuleWf (image p) = true) ∧
    ∀ {xs v k}, evalPureModule k p xs = some v →
      ∃ r h, Owned (perceusCompileModule p) xs v r h := by
  refine ⟨⟨fun fit => (wf_routed_remaining wf fit).mpr ⟨?_,?_⟩,TableFits.of_wf⟩,?_⟩
  · exact fun i d _ atD bad _ _ => (bad (src i d atD)).elim
  · rw [routed_no_apply src]
    intro app
    contradiction
  · intro xs v k run
    apply owned_of_sound
    refine Production.table_sound ?_ run
    intro d hd
    obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp hd
    exact (src j _ (List.getElem?_eq_getElem h)).check wf hd

/-- One extra slot suffices even without inspecting the number of drop
sites in the elaborated workers. -/
theorem routed_wf (wf : PureWf p)
    (src : ∀ j d, p.funcs[j]? = some d → Routed j d)
    (room : runtimeFuncs.size + p.funcs.length + 1 ≤ 65535) :
    checkModuleWf (image p) = true := by
  apply (routed_stages wf src).1.mp
  apply tableFits_no_apply (routed_no_apply src)
  simpa only [perceusCompileModule,compileDeclsIndexed_eq,List.length_map] using room

namespace Routed

def branch (x y : UInt64) : AnfModule :=
  ⟨[Lowering.choose "branch" 1 2, Lowering.forward "left" 3, Lowering.forward "right" 4,
    {name := "x", params := [], body := .ret (.scalar x)},
    {name := "y", params := [], body := .ret (.scalar y)}],0⟩

variable (x y : UInt64)

private theorem domain : PureWf (branch x y) := by
  refine ⟨⟨Nat.zero_lt_succ _,?_⟩,rfl⟩
  intro d hd
  simp only [branch,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_,rfl⟩ <;>
    simp [Lowering.choose,Lowering.forward,NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,
      AlphaHygiene.scan,BitSet.contains_empty]

private theorem routed (j d) (atD : (branch x y).funcs[j]? = some d) : Routed j d := by
  match j with
  | 0 => cases atD; exact .choose _ _ _
  | 1 => cases atD; exact .forward _ _ (by decide)
  | 2 => cases atD; exact .forward _ _ (by decide)
  | 3 | 4 => cases atD; exact .worker (.literal _ _)
  | j + 5 => simp [branch] at atD

/-- Exercise both linked paths through a branch, a forwarder and a
literal worker. Validation uses the source proof, independently of the
actual execution and the initial arenas. -/
theorem branch_stages (vs : Arenas) :
    let p := branch x y
    checkModuleWf (image p) = true ∧
    (∃ r h, Owned (perceusCompileModule p) [.scalar 0] (.scalar y) r h) ∧
    (∃ r h, Owned (perceusCompileModule p) [.scalar 1] (.scalar x) r h) ∧
    Scalar.Checks.returnedWord (evalModule 20 (image p) [tagScalar 0] vs) = some (tagScalar y) ∧
    Scalar.Checks.returnedWord (evalModule 20 (image p) [tagScalar 1] vs) = some (tagScalar x) := by
  dsimp only
  have stages := routed_stages (domain x y) (routed x y)
  refine ⟨routed_wf (domain x y) (routed x y) ?_,stages.2 (k := 6) rfl,stages.2 (k := 6) rfl,?_,?_⟩
  · change runtimeFuncs.size + 5 + 1 ≤ 65535
    decide +kernel
  · rw [evalModule_eq_indexed]; witness_refl
  · rw [evalModule_eq_indexed]; witness_refl

end Routed
end Sinter.Assurance.Lowering
