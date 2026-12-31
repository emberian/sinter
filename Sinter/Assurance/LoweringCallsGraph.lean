/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringCalls
import Sinter.Assurance.LoweringWorkers

/-! A graph of scalar procedures using ordinary calls. Each comparison
needs both return values, so the first one is live across the second
call. The two edges may have the same target. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

namespace Sinter.Assurance.Lowering.Calls
open Ir Perceus Perceus.LowerM Perceus.RcSound ScalarFlow Cert Cert.LogicalRelation Sinter.Runtime

def leaf (name : String) (x : UInt64) : AnfFunDecl :=
  {name,params := [],signature := .scalars [] true,body := .ret (.scalar x)}

private def compareBody : AnfExp :=
  .letVal 2 (.prim .eq (.var 0) (.var 1)) (.drop 1 (.drop 0 (.ret (.var 2))))

def node (name : String) (i j : Nat) : AnfFunDecl :=
  {name,params := [],signature := .scalars [] true
   body := .letVal 0 (.directCall i []) (.letVal 1 (.directCall j []) compareBody)}

private def stub := (CallABI.mk [] [] .tagged63 none).stub

private theorem direct (s : LowerSt) (i x : Nat) (h : s.decls[i]? = some stub) :
    (lowerRhs true (.directCall i []) x).run s =
    (emitCallSlot (s.baseFuncs+i).toUInt16 []).run s := by
  simp only [lowerRhs,Bind.bind,MonadState.get,pure]
  erw [h]
  rfl

private def initialState (c : LowerContext) (a : CallTable) (d : AnfFunDecl) : LowerSt :=
  let act : LowerM Unit := do
    let (b,ps,tok,off,cnt) ← allocBlockHeader []
    startAllocatedBlock b [] ps tok off cnt
    emitObs
  (act.run { baseFuncs := runtimeFuncs.size, applyFnIdx := c.applyOne,
             applyTwo := c.applyTwo, applyThree := c.applyThree, wideArgs := a.wide,
             decls := a.stubs, dropFn := c.drop, closed := { enabled := c.enabled, table := c.table },
             layout := d.layout.index }).2

private def invoke (s : LowerSt) (i x : Nat) : LowerSt :=
  let (r,t) := (lowerRhs true (.directCall i []) x).run s
  let scalar := t.decls[i]?.any fun d =>
    0 == d.params.length && (d.signature.scalarResult || d.signature.wideResult || d.signature.returns.isSome)
  ((bindAnfVar x r scalar).run t).2

private def plain (s : LowerSt) (i x : Nat) : LowerSt :=
  let (r,t) := (emitCallSlot (s.baseFuncs+i).toUInt16 []).run s
  ((bindAnfVar x r true).run t).2

private theorem invoke_eq (s : LowerSt) (i x : Nat) (h : s.decls[i]? = some stub) :
    invoke s i x = plain s i x := by
  unfold invoke
  rw [direct s i x h]
  dsimp only
  erw [h]
  rfl

variable (c : LowerContext) (a : CallTable) (name : String) (i j : Nat)

private def second := AnfExp.letVal 1 (.directCall j []) compareBody

private def ready :=
  {initialState c a (node name i j) with scalarPool := some []}

private theorem first_eq :
    (lowerExpInBlock true (node name i j).body Scalar.fuse).run (initialState c a (node name i j)) =
      (lowerExpInBlock true (second j) Scalar.fuse).run (invoke (ready c a name i j) i 0) := by
  witness_refl

private theorem second_eq :
    (lowerExpInBlock true (second j) Scalar.fuse).run (plain (ready c a name i j) i 0) =
      (lowerExpInBlock true compareBody Scalar.fuse).run
        (invoke (plain (ready c a name i j) i 0) j 1) := by
  witness_refl

private theorem tmc : Tmc.eligible c.self (node name i j) = false := by
  change ((if i == c.self then (none : Option Bool)
    else if j == c.self then none else some false) == some true) = false
  split <;> first | rfl | (split <;> rfl)

def address (i : Nat) : UInt16 := (runtimeFuncs.size+i).toUInt16

private def nodeRow (name : String) (i j : Nat) :=
  SinterFunc.ofSlots name 0 .i64 #[.tok,.i64,.tok,.i64,.tok,.i64,.i64,.i64] #[⟨0,7,0,0,0⟩]
    #[.observePt 100 0,.call .i64 1 2 (address i) 0 0 0,.call .i64 3 4 (address j) 0 0 2,
      .cmp .eq false 5 1 3,.aluImm .shl64 6 5 1,.aluImm .or64 7 6 1,.ret .i64 7 4] #[]

private theorem emit (base : c.runtimeSize = runtimeFuncs.size)
    (hi : a.stubs[i]? = some stub) (hj : a.stubs[j]? = some stub) :
    (lowerOne Scalar.fuse Tmc.eligible a c (node name i j)).1 = nodeRow name i j := by
  have eq := first_eq c a name i j
  rw [invoke_eq _ i 0 hi,second_eq,invoke_eq _ j 1 hj] at eq
  unfold lowerOne lowerOneWithOrigins
  rw [tmc,base]
  unfold lowerWithOrigins
  dsimp -iota only
  conv =>
    lhs
    arg 1; arg 1
    arg -2
    tactic =>
      refine Eq.trans ?_ eq
      witness_refl
  witness_refl

private def leafRow (name : String) (x : UInt64) :=
  SinterFunc.ofSlots name 0 .i64 #[.tok,.i64] #[⟨0,3,0,0,0⟩]
    #[.observePt 100 0,.const64 .i64 1 (tagScalar x),.ret .i64 1 0] #[]

private theorem emit_leaf (x : UInt64) (base : c.runtimeSize = runtimeFuncs.size) :
    (lowerOne Scalar.fuse Tmc.eligible a c (leaf name x)).1 = leafRow name x := by
  unfold lowerOne lowerOneWithOrigins
  rw [base]
  witness_refl

variable {m : SinterModule} {id : UInt16} {x y : UInt64} {name : String} {i j : Nat}

private theorem returns_leaf (row : m.funcs[id.toNat]? = some (leafRow name x)) :
    Procedure m id [] (tagScalar x) := by
  refine ⟨_,⟨0,3,0,0,0⟩,[],row,rfl,rfl,rfl,?_⟩
  refine .prepend row (Nat.zero_lt_succ 0) (op := .observePt 100 0) (by unfold Slot; witness_refl) .observe ?_
  refine .prepend row (Nat.zero_lt_succ 0) (op := .const64 .i64 1 (tagScalar x)) (by unfold Slot; witness_refl) .const ?_
  exact .ret (ty := .i64) (r := 1) (tok := 0) row (Nat.zero_lt_succ 0) (by unfold Slot; witness_refl) rfl

private theorem comparison (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    evalCmp .eq false (tagScalar x) (tagScalar y) = evalAnfPrim .eq x y := by
  have eq : tagScalar x = tagScalar y ↔ x = y := by
    refine ⟨fun h => ?_,fun h => congrArg _ h⟩
    exact (untagScalar_tagScalar x hx).symm.trans
      ((congrArg untagScalar h).trans (untagScalar_tagScalar y hy))
  simp [evalCmp,evalAnfPrim,eq]

private theorem returns_node (row : m.funcs[id.toNat]? = some (nodeRow name i j))
    (hx : x.toNat < 2^63) (hy : y.toNat < 2^63)
    (left : Procedure m (address i) [] (tagScalar x))
    (right : Procedure m (address j) [] (tagScalar y)) :
    Procedure m id [] (tagScalar (evalAnfPrim .eq x y)) := by
  rw [← comparison hx hy]
  refine ⟨_,⟨0,7,0,0,0⟩,[],row,rfl,rfl,rfl,?_⟩
  refine .prepend row (Nat.zero_lt_succ 0) (op := .observePt 100 0) (by unfold Slot; witness_refl) .observe ?_
  refine .call (ty := .i64) (dst := 1) (tok := 2) (off := 0) (cnt := 0) (input := 0)
    (actuals := []) row (Nat.zero_lt_succ 0) (by unfold Slot; witness_refl) rfl left ?_
  refine .call (ty := .i64) (dst := 3) (tok := 4) (off := 0) (cnt := 0) (input := 2)
    (actuals := []) row (Nat.zero_lt_succ 0) (by unfold Slot; witness_refl) rfl right ?_
  refine .prepend row (Nat.zero_lt_succ 0) (op := .cmp .eq false 5 1 3) (by unfold Slot; witness_refl) .cmp ?_
  refine .prepend row (Nat.zero_lt_succ 0) (op := .aluImm .shl64 6 5 1) (by unfold Slot; witness_refl)
    (.imm (x := (evalCmp .eq false (tagScalar x) (tagScalar y)) <<< 1) rfl) ?_
  refine .prepend row (Nat.zero_lt_succ 0) (op := .aluImm .or64 7 6 1) (by unfold Slot; witness_refl)
    (.imm (x := tagScalar (evalCmp .eq false (tagScalar x) (tagScalar y))) rfl) ?_
  exact .ret (ty := .i64) (r := 7) (tok := 4) row (Nat.zero_lt_succ 0) (by unfold Slot; witness_refl) rfl

/-- A successful ordinary call splits into a callee under fresh joins
and a continuation in the retained environment. The source fuel strictly
decreases on both pieces, with no assumption about target steps. -/
theorem direct_inv {k : Nat} {ds : List AnfFunDecl} {e : RcEnv} {js : List RcJp}
    {dst : Nat} {args : List AnfAtom} {b : AnfExp} {rep : SlotRep} {h v g}
    (run : evalRcExp k ds h e js (.letVal dst (.directCall i args) b rep) = .ok (v,g)) :
    ∃ n d callee rest result mid,
      k = n+2 ∧ ds[i]? = some d ∧ prepareCallArgs e d.params args = .ok (callee,rest) ∧
      evalRcExp n ds h callee [] d.body = .ok (result,mid) ∧
      evalRcExp (n+1) ds mid (rest.bindOwned dst result) js b = .ok (v,g) := by
  rcases k with _|_|n
  · contradiction
  · contradiction
  rw [evalRcExp,evalRcRhs] at run
  all_goals try solve | intros; contradiction
  cases get : ds[i]? with
  | none => rw [get] at run; contradiction
  | some d =>
    simp only [get] at run
    cases take : prepareCallArgs e d.params args with
    | error => rw [take] at run; contradiction
    | ok pair =>
      obtain ⟨callee,rest⟩ := pair
      simp only [take,Bind.bind,Except.bind] at run
      cases ev : evalRcExp n ds h callee [] d.body with
      | error => rw [ev] at run; contradiction
      | ok pair =>
        obtain ⟨result,mid⟩ := pair
        rw [ev] at run
        exact ⟨n,d,callee,rest,result,mid,rfl,rfl,take,ev,run⟩

/-- The reachable part of the RC table. No topological order or
uniqueness of targets is required. Other entries are unconstrained. -/
inductive Row (live : Nat → Prop) : AnfFunDecl → Prop where
  | literal (name : String) (x : UInt64) : x.toNat < 2^63 → Row live (leaf name x)
  | compare (name : String) (i j : Nat) : live i → live j → Row live (node name i j)

def Graph (rc : AnfModule) : Prop :=
  ∃ live : Nat → Prop, live rc.entryFunc ∧
    ∀ i d, live i → rc.funcs[i]? = some d → Row live d

variable {rc : AnfModule} {live : Nat → Prop} {d : AnfFunDecl}

private theorem Row.empty (row : Row live d) : d.params = [] := by
  cases row <;> rfl

private theorem Row.header (row : Row live d) (hit : rc.funcs[i]? = some d) :
    (CallTable.make rc.funcs).stubs[i]? = some stub := by
  simp only [CallTable.make,List.getElem?_toArray,List.getElem?_map,hit,Option.map_some]
  cases row <;> rfl

private theorem fetch (fit : TableFits rc) (hit : rc.funcs[i]? = some d) :
    ∃ f, (linked rc).funcs[(address i).toNat]? = some f ∧ Emits rc (d,i) f := by
  have nonempty : (linked rc).funcs ≠ #[] := by
    intro eq
    have pos := fit.1
    rw [eq] at pos
    exact Nat.lt_irrefl _ pos
  obtain ⟨f,here,em⟩ := linked_at nonempty hit
  have lt := (Array.getElem?_eq_some_iff.mp here).choose
  have bound := fit.2
  rw [address,Nat.toUInt16,UInt16.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  exact ⟨f,here,em⟩

private theorem call_nil {k : Nat} {ds : List AnfFunDecl} {e : RcEnv}
    {dst : Nat} {b : AnfExp} {rep : SlotRep} {v g}
    (empty : ∀ d, ds[i]? = some d → d.params = [])
    (run : evalRcExp k ds {} e [] (.letVal dst (.directCall i []) b rep) = .ok (v,g)) :
    ∃ n d result mid, k = n+2 ∧ ds[i]? = some d ∧
      evalRcExp n ds {} {} [] d.body = .ok (result,mid) ∧
      evalRcExp (n+1) ds mid (e.bindOwned dst result) [] b = .ok (v,g) := by
  obtain ⟨n,d,callee,rest,result,mid,h,get,prep,body,tail⟩ := direct_inv run
  rw [empty _ get] at prep
  cases prep
  exact ⟨n,d,result,mid,h,get,body,tail⟩

private theorem compare_result {k : Nat} {v g}
    (run : evalRcExp k rc.funcs {} ((({} : RcEnv).bindOwned 0 (.scalar x)).bindOwned 1 (.scalar y))
      [] compareBody = .ok (v,g)) :
    v = .scalar (evalAnfPrim .eq x y) ∧ g = {} := by
  rcases k with _|_|_|_|k <;> cases run <;> exact ⟨rfl,rfl⟩

/-- Every successful evaluation of a reachable procedure supplies its
own summary, including the height-independent caller frame invariant.
In particular a cyclic graph needs no acyclicity certificate. -/
theorem procedure (fit : TableFits rc)
    (rows : ∀ i d, live i → rc.funcs[i]? = some d → Row live d)
    {k : Nat} {v g} (reach : live i) (hit : rc.funcs[i]? = some d)
    (run : evalRcExp k rc.funcs {} {} [] d.body = .ok (v,g)) :
    ∃ x : UInt64, v = .scalar x ∧ g = {} ∧ x.toNat < 2^63 ∧
      Procedure (linked rc) (address i) [] (tagScalar x) := by
  induction k using Nat.strongRecOn generalizing i d v g with
  | ind k ih =>
    obtain ⟨f,row,c,base,_,_,rfl⟩ := fetch fit hit
    cases rows i d reach hit with
    | literal name x bound =>
      cases k with
      | zero => contradiction
      | succ =>
        cases run
        rw [emit_leaf _ _ _ _ base] at row
        exact ⟨x,rfl,rfl,bound,returns_leaf row⟩
    | compare name a b left right =>
      obtain ⟨n,p,_,_,kn,hp,first,rest⟩ := call_nil
        (i := a) (fun d h => (rows a d left h).empty) run
      obtain ⟨x,rfl,rfl,hx,l⟩ := ih n (by omega) left hp first
      obtain ⟨u,q,_,_,un,hq,second,tail⟩ := call_nil
        (i := b) (fun d h => (rows b d right h).empty) rest
      obtain ⟨y,rfl,rfl,hy,r⟩ := ih u (by omega) right hq second
      obtain ⟨rfl,rfl⟩ := compare_result (rc := rc) tail
      rw [emit _ _ _ _ _ base ((rows a p left hp).header (rc := rc) hp) ((rows b q right hq).header (rc := rc) hq)] at row
      refine ⟨_,rfl,rfl,?_,returns_node row hx hy l r⟩
      simp only [evalAnfPrim]
      split <;> decide

/-- The linked and optimized modules execute at the same budget, with
the original views and a decoded answer for the actual RC result. -/
theorem Graph.simulate {k : Nat} {v : RcVal} {h : RcHeap} {args : AbiWords} {w : World}
    (graph : Graph rc) (fit : TableFits rc) (run : evalRcModule k rc [] = .ok (v,h))
    (packed : ScalarArgs [] args w) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec (linked rc) ∧ r.exec (optimized rc) ∧
      r.safe (linked rc) ∧ r.decoded v h := by
  obtain ⟨live,root,rows⟩ := graph
  obtain ⟨limit,ρ,im,_⟩ := packed.packed
  have nil : args = [] := (scalar_args im.valid limit [] (by simp) args).mp packed
  subst args
  unfold evalRcModule at run
  split at run
  · contradiction
  rename_i d hit
  have empty := (rows _ d root hit).empty
  rw [empty,entryBody,empty] at run
  change evalRcExp k rc.funcs {} {} [] d.body = _ at run
  obtain ⟨x,rfl,rfl,small,proc⟩ := procedure fit rows root hit run
  have entry : (linked rc).entryFunc = address rc.entryFunc := by
    rcases linked_layout rc with ⟨eq,_⟩ | ⟨_,_,_,ok⟩
    · have pos := fit.1
      rw [eq] at pos
      exact False.elim (Nat.lt_irrefl _ pos)
    · unfold address
      rw [← (ok (List.getElem?_eq_some_iff.mp hit).choose).1]
      simp
  rw [← entry] at proc
  obtain ⟨r,a,b,result,final,exec,safe⟩ := proc.safe im.valid
  refine ⟨r,a,b,exec,(middle_equivalence runtimeFuncs.size (linked rc) _ _ _).1 _ exec,safe,?_⟩
  rw [Run.decoded,b,result,final]
  exact ⟨Preserved.refl im.valid.spatial,w,rfl,im.valid,ρ,im,.inl ⟨.inl small,rfl⟩⟩

end Sinter.Assurance.Lowering.Calls
