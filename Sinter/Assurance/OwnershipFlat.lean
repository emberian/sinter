/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipBoundary
import Sinter.Core.FlatStructArray

/-! Ownership after the production flat-array transformation. End-to-end
examples compare the retained and updated snapshots against the actual
word layout, including out-of-range updates and defaulted reads. -/
set_option autoImplicit false
namespace Sinter.Assurance.OwnershipFlat
open Perceus Perceus.RcSound Core Core.FlatArrayRep

/-- The source evaluation may precede representation selection. Neither
a successful execution of the transformed code nor a fuel bound for it
is an input to this theorem. -/
theorem transform_owned {m : AnfModule} {exports : List Nat} {xs : List PureVal}
    {v : PureVal} {fuel : Nat}
    (scope : PureScope (transform m exports))
    (single : ∀ d ∈ (transform m exports).funcs, d.signature.returns = none)
    (src : ∀ d ∈ (transform m exports).funcs, Ownership.Covered (transform m exports).funcs d)
    (ev : evalPureModule fuel m xs = some v) :
    ∃ r h, Owned (perceusCompileModule (transform m exports)) xs v r h := by
  obtain ⟨n,run⟩ := (FlatArrayRep.sound m exports m.entryFunc xs v).mp ⟨fuel,ev⟩
  exact Ownership.insert (k := n) scope single src run

variable {k : Nat}

def columns (x : TupleK k) := x.toArray.toList.map AnfAtom.scalar

private theorem columns_scope (Γ) (v : TupleK k) : (columns v).all (Syntax.atom Γ) = true := by
  apply List.all_eq_true.mpr
  intro u hu
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
  rfl

def editBody (xs : Array (TupleK k)) (x y : TupleK k) (i j atRow : UInt64)
    (col : Fin k) (fallback : UInt64) : AnfExp :=
    .letVal 0 (.runtimeCall (.flat k .literal) (xs.toList.flatMap columns))
      (.letVal 1 (.runtimeCall (.flat k .push) (.var 0 :: columns x))
      (.letVal 2 (.runtimeCall (.flat k .set) (.var 1 :: .scalar i :: columns y))
      (.letVal 3 (.runtimeCall (.flat k .swap) [.var 2,.scalar i,.scalar j])
      (.letVal 4 (.runtimeCall (.flat k (.read col.val (some fallback))) [.var 3,.scalar atRow])
      (.letVal 5 (.arrayLen 3)
      (.letVal 6 (.ctorBox 0 [.var 0,.var 3,.var 4,.var 5]) (.ret (.var 6))))))))

def edit (xs : Array (TupleK k)) (x y : TupleK k) (i j atRow : UInt64)
    (col : Fin k) (fallback : UInt64) : AnfModule :=
  ⟨[{name := "edit", params := [], body := editBody xs x y i j atRow col fallback}],0⟩

private theorem scalarAtoms (ρ : PureEnv) (xs : List UInt64) :
    evalPureAtoms ρ (xs.map AnfAtom.scalar) = some (xs.map PureVal.scalar) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,evalPureAtoms,ih]; rfl

private theorem literalAtoms (ρ : PureEnv) (xs : List (TupleK k)) :
    evalPureAtoms ρ (xs.flatMap columns) = some (xs.flatMap (FlatValue.tuple k).rep.pack) := by
  unfold columns
  rw [← List.map_flatMap,scalarAtoms,List.map_flatMap]
  rfl

private theorem bindFlat {op : FlatOp} {ρ : PureEnv} {args : List AnfAtom} {ps : List PureVal}
    {v : PureVal} (width : FlatStride k) (vals : evalPureAtoms ρ args = some ps)
    (step : FlatOp.eval k op ps = some v) (fuel : Nat) (ds : Decls) (dst : Nat) (b : AnfExp) :
    evalPureExp (fuel+2) ds ρ [] (.letVal dst (.runtimeCall (.flat k op) args) b) =
      evalPureExp (fuel+1) ds (ρ.bind dst v) [] b := by
  simp only [evalPureExp,evalPureRhs,vals,RuntimeOp.evalPure,Option.bind_eq_bind,
    Option.bind_some,ite_eq_left width,step]

def observe (a : FlatStructArray k) (row : UInt64) (col : Fin k) (fallback : UInt64) :=
  if h : row.toNat < a.size then a.read ⟨row.toNat,h⟩ col else fallback

def answer (a : FlatStructArray k) (x y : TupleK k) (i j atRow : UInt64)
    (col : Fin k) (fallback : UInt64) :=
  let dst := swap ((a.push x).set! i.toNat y) i.toNat j.toNat
  PureVal.ctor 0 [logical a,logical dst,.scalar (observe dst atRow col fallback),.scalar dst.size.toUInt64]

variable (a : FlatStructArray k) (x y : TupleK k) (i j atRow : UInt64)
    (col : Fin k) (fallback : UInt64)

theorem edit_eval :
    evalPureModule 9 (edit a.toArray x y i j atRow col fallback) [] =
      some (answer a x y i j atRow col fallback) := by
  let m := edit a.toArray x y i j atRow col fallback
  let set := (a.push x).set! i.toNat y
  let dst := swap set i.toNat j.toNat
  have read : FlatOp.eval k (.read col.val (some fallback)) [logical dst,.scalar atRow] =
      some (.scalar (observe dst atRow col fallback)) := by
    rw [slab_read,observe]
    split <;> rfl
  change evalPureExp 9 m.funcs [] [] (editBody a.toArray x y i j atRow col fallback) = _
  unfold editBody
  rw [bindFlat a.stride (literalAtoms _ _) (literal_layout a.stride a.toArray).2 7]
  rw [bindFlat a.stride _ (slab_push a x) 6]
  · rw [bindFlat a.stride _ (slab_set (a.push x) i y) 5]
    · rw [bindFlat a.stride _ (slab_swap set i j) 4]
      · rw [bindFlat a.stride _ read 3]
        · have len : (dst.toArray.toList.map (FlatValue.tuple k).rep.box).length = dst.size := by simp
          change _ = some (PureVal.ctor 0 [logical a,logical dst,.scalar (observe dst atRow col fallback),
            .scalar dst.size.toUInt64])
          rw [← len]
          rfl
        · rfl
      · rfl
    · rw [evalPureAtoms,evalPureAtoms,columns,scalarAtoms]
      rfl
  · rw [evalPureAtoms,columns,scalarAtoms]
    rfl

/-- The original array stays live across every edit. Both snapshots,
the selected field and the logical length escape in the final result. -/
theorem edit_owned :
    ∃ r h, Owned (perceusCompileModule (edit a.toArray x y i j atRow col fallback)) []
      (answer a x y i j atRow col fallback) r h := by
  refine Ownership.insert ?_ ?_ ?_ (edit_eval a x y i j atRow col fallback)
  · apply OwnershipBoundary.single_scope
    · simp [NoShadowDecl,editBody,AlphaHygiene.markAll,AlphaHygiene.scan,
        AlphaHygiene.mark,BitSet.contains_empty,BitSet.contains_insert]
    · have rows : (a.toArray.toList.flatMap columns).all (Syntax.atom []) = true := by
        apply List.all_eq_true.mpr
        intro u hu
        obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp hu
        exact List.all_eq_true.mp (columns_scope [] v) _ hit
      simp only [editBody,Syntax.body,Syntax.rhs,List.all_cons,List.map_nil,rows,columns_scope]
      rfl
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    rfl
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .inl (.bind (.flat _ _ _ a.stride) (.bind (.flat _ _ _ a.stride)
      (.bind (.flat _ _ _ a.stride) (.bind (.flat _ _ _ a.stride)
      (.bind (.flat _ _ _ a.stride) (.bind (.length _) (.bind (.ctor _ _) (.ret _))))))))

/-- Before slab selection the producer constructs boxed pairs, swaps the
two rows, and changes an input-selected row. -/
def pairs : AnfModule :=
  ⟨[{name := "pairs",params := [(0,.owned)],
     body := .letVal 1 (.ctorBox 0 [.scalar 11,.scalar 12])
       (.letVal 2 (.ctorBox 0 [.scalar 41,.scalar 42])
       (.letVal 3 (.mkArray [.var 1,.var 2])
       (.letVal 4 (.arraySwapCow 3 (.scalar 0) (.scalar 1))
       (.letVal 5 (.arraySetCow 4 (.var 0) (.var 1))
       (.letVal 6 (.arrayGet 5 (.scalar 0))
       (.letVal 7 (.projField 6 1) (.ret (.var 7))))))))}],0⟩

/-- Check the selected representation as well as the observation. A
    no-op pass would leave the boxed constructors in place. -/
theorem pairs_flat :
    transform pairs =
      ⟨[{name := "pairs",params := [(0,.owned)],
         body := .letVal 3 (.runtimeCall (.flat 2 .literal) [.scalar 11,.scalar 12,.scalar 41,.scalar 42])
           (.letVal 4 (.runtimeCall (.flat 2 .swap) [.var 3,.scalar 0,.scalar 1])
           (.letVal 5 (.runtimeCall (.flat 2 .set) [.var 4,.var 0,.scalar 11,.scalar 12])
           (.letVal 7 (.runtimeCall (.flat 2 (.read 1 none)) [.var 5,.scalar 0]) (.ret (.var 7)))))}],0⟩ := by
  witness_refl

private theorem pairs_eval :
    evalPureModule 9 pairs [.scalar i] = some (.scalar (if i.toNat = 0 then 12 else 42)) := by
  let l := PureVal.ctor 0 [.scalar 11,.scalar 12]
  let r := PureVal.ctor 0 [.scalar 41,.scalar 42]
  let rest := AnfExp.letVal 6 (.arrayGet 5 (.scalar 0))
    (.letVal 7 (.projField 6 1) (.ret (.var 7)))
  let env : PureEnv := [(4,.array [r,l]),(3,.array [l,r]),(2,r),(1,l),(0,.scalar i)]
  let op := AnfRhs.arraySetCow 4 (.var 0) (.var 1)
  have step : evalPureRhs 4 pairs.funcs env op =
      if i.toNat < 2 then some (.array ([r,l].set i.toNat l)) else some (.array [r,l]) := rfl
  change evalPureExp 5 pairs.funcs env [] (.letVal 5 op rest) = _
  rw [evalPureExp,step]
  generalize i.toNat = n
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Start with the boxed source, run the actual transformation and
    ownership elaborator. The result is scalar and no row remains live. -/
theorem pairs_owned :
    let w : UInt64 := if i.toNat = 0 then 12 else 42
    ∃ h, Owned (perceusCompileModule (transform pairs)) [.scalar i] (.scalar w) (.scalar w) h ∧
      ∀ a, h.getCell a = .free := by
  intro w
  have wf : PureWf (transform pairs) := by
    rw [pairs_flat]
    refine ⟨OwnershipBoundary.single_scope ?_ rfl,rfl⟩
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      BitSet.contains_empty,BitSet.contains_insert]
  have covered : ∀ d ∈ (transform pairs).funcs, Ownership.Covered (transform pairs).funcs d := by
    rw [pairs_flat]
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    have width : FlatStride 2 := by decide
    exact .inl (.bind (.flat _ _ _ width) (.bind (.flat _ _ _ width)
      (.bind (.flat _ _ _ width) (.bind (.flat _ _ _ width) (.ret _)))))
  obtain ⟨r,h,own⟩ := transform_owned wf.1 wf.2.single covered (pairs_eval i)
  have val := own.value
  cases val
  exact ⟨h,own,own.exactCounts.free_of_scalar⟩

def repeatRow (v : TupleK k) : AnfModule :=
  ⟨[{name := "repeatRow",params := [(0,.owned)],
     body := .letVal 1 (.runtimeCall (.flat k .replicate) (.var 0 :: columns v))
       (.ret (.var 1))}],0⟩

theorem repeat_owned (width : FlatStride k) (count : UInt64) (v : TupleK k) :
    ∃ r h, Owned (perceusCompileModule (repeatRow v)) [.scalar count]
      (logical (.ofArray (Array.replicate count.toNat v) width)) r h := by
  refine Ownership.insert (k := 3) ?_ ?_ ?_ ?_
  · apply OwnershipBoundary.single_scope
    · simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
        BitSet.contains_empty,BitSet.contains_insert]
    · change ((true && (columns v).all (Syntax.atom [0])) && true) = true
      rw [columns_scope]
      rfl
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    rfl
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .inl (.bind (.flat _ _ _ width) (.ret _))
  · change evalPureExp 3 (repeatRow v).funcs [(0,.scalar count)] []
      (.letVal 1 (.runtimeCall (.flat k .replicate) (.var 0 :: columns v)) (.ret (.var 1))) = _
    rw [bindFlat width _ (slab_replicate width count v) 1]
    · rfl
    · rw [evalPureAtoms,columns,scalarAtoms]
      rfl

/-- A partial row is invalid. Reads past the last row need a default.
A default never repairs an absent column in an existing row. -/
theorem tooth_flat_faults :
    let empty : RcHeap := {cells := #[.live 1 (.array [])]}
    let one : RcHeap := {cells := #[.live 1 (.array [.ptr 1]),.live 1 (.ctor 0 [.scalar 7])]}
    let env : RcEnv := {owned := [(0,.ptr 0)]}
    evalRcRhs 1 [] {} {} (.runtimeCall (.flat 2 .literal) [.scalar 1]) = .error .typeMismatch ∧
    evalRcRhs 1 [] empty env (.runtimeCall (.flat 1 (.read 0 none)) [.var 0,.scalar 0]) =
      .error .typeMismatch ∧
    evalRcRhs 1 [] empty env (.runtimeCall (.flat 1 (.read 0 (some 9))) [.var 0,.scalar 0]) =
      .ok (.scalar 9,empty,env) ∧
    evalRcRhs 1 [] one env (.runtimeCall (.flat 1 (.read 1 (some 9))) [.var 0,.scalar 0]) =
      .error .typeMismatch := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Sinter.Assurance.OwnershipFlat
