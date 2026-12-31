/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipBoundary
import Sinter.Perceus.TmcWitness
import Sinter.Perceus.Uplift
import Sinter.Perceus.SpecConstrTest

/-! The same insertion rules cover recursive map, a loop that conditionally
spends a saved constructor, and the loop emitted by list uplift. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
namespace Sinter.Assurance.OwnershipPatterns
open Perceus Perceus.Production Perceus.RcSound Ownership

local macro "fresh_values" : tactic =>
  `(tactic| simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      AlphaHygiene.scanArms,AlphaHygiene.scanDefault,BitSet.contains_empty,BitSet.contains_insert])

/-- The map destination loop places the tail before the scalar head. -/
def spine : List UInt64 → PureVal
  | [] => .scalar 0
  | x :: xs => .ctor 1 [spine xs,.scalar x]

private def cost : List UInt64 → Nat
  | [] => 0
  | _ :: xs => cost xs + 4

theorem map_eval (xs : List UInt64) :
    evalPureModule (cost xs + 4) Tmc.mapSucc [spine xs] =
      some (spine (xs.map (· + 1))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (match evalPureModule (cost xs + 4) Tmc.mapSucc [spine xs] with
      | some tail => some (PureVal.ctor 1 [tail,.scalar (x+1)])
      | none => none) = _
    rw [ih]
    rfl

open Uplift

/-- A nullary scalar and a binary boxed arm, with either cancellation
or delayed reuse. The branch bodies can be arbitrary patterns. -/
private theorem list_pattern {own : AnfVar → Prop} {x h t : Nat} {nil cons : AnfExp}
    (owned : own x) (shell : Shell x [h,t] cons) (empty : Pattern own nil)
    (step : Pattern own cons) : Pattern own (listCases x h t nil cons) := by
  refine .cases ?_ ?_ (by simp)
  · intro _ _ _ _ m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with m|m <;> cases m
    · exact ⟨by simp,.empty rfl⟩
    · exact ⟨fun _ _ _ => ⟨owned,rfl⟩,shell⟩
  · intro _ _ _ _ m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with m|m <;> cases m
    · exact empty
    · exact step

private theorem map_pattern : ∀ d ∈ Tmc.mapSucc.funcs,
    Pattern (fun v => v ∉ (formal d.params).borrowed) d.body := by
  intro d h
  obtain rfl := List.mem_singleton.mp h
  exact list_pattern (by simp [formal])
    (.rebuild (.bind (.prim ..) (by intros; contradiction) (.call (.spend rfl))))
    (.ret _) (.bind (.prim ..) (.call (.bind (.ctor ..) (.ret _))))

/-- No execution or checker premise. Perceus carries the tail cell's
reuse ticket across the recursive call on every nonempty suffix. -/
theorem map_owned (xs : List UInt64) :
    ∃ r h, Owned (perceusCompileModule Tmc.mapSucc) [spine xs]
      (spine (xs.map (· + 1))) r h := by
  have scope : PureScope Tmc.mapSucc := by
    refine ⟨by decide,?_⟩
    intro d h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨by fresh_values,rfl⟩
  exact insert_patterns scope (by intro d h; obtain rfl := List.mem_singleton.mp h; rfl)
    map_pattern (map_eval xs)

def stage (s : Stage) : AnfModule :=
  ⟨[{name := "stage",params := [(0,.owned)],body := stageBody 0 s}],0⟩

/-- The filter retains a shell across two primitives and a recursive
call or releases it on the tail edge. All primitive operations and
constants are parameters, including operations that wrap. -/
theorem stage_owned (s : Stage) (xs : List UInt64) :
    ∃ r h, Owned (perceusCompileModule (stage s)) [Uplift.encode xs]
      (Uplift.encode (xs.filterMap s.apply)) r h := by
  have matched : Has (stage s).funcs 0 [0] (stageBody 0 s) := ⟨_,rfl,rfl,rfl⟩
  obtain ⟨k,ev⟩ := (call_ok ..).mp (stage_eq matched xs)
  refine insert_patterns (k := k) ?_ ?_ ?_ ev
  · refine ⟨by simp [stage],?_⟩
    intro d h
    obtain rfl := List.mem_singleton.mp h
    cases s <;> exact ⟨by unfold stageBody listCases; fresh_values,rfl⟩
  · intro d h
    obtain rfl := List.mem_singleton.mp h
    rfl
  · intro d h
    obtain rfl := List.mem_singleton.mp h
    cases s with
    | map =>
      exact list_pattern (by simp [formal])
        (.rebuild (.bind (.prim ..) (by intros; contradiction) (.call (.spend rfl))))
        (.ret _) (.bind (.prim ..) (.call (.bind (.ctor ..) (.ret _))))
    | filter =>
      exact list_pattern (by simp [formal])
        (.rebuild (.bind (.prim ..) (by intros; contradiction)
          (.bind (.prim ..) (by intros; contradiction)
            (.branch (.call (.spend rfl)) (.cancel (fun _ => rfl)) rfl))))
        (.ret _) (.bind (.prim ..) (.bind (.prim ..)
          (.branch (.call (.bind (.ctor ..) (.ret _))) (.tail ..))))

def append : AnfFunDecl :=
  {name := "append", params := [(0,.owned),(1,.owned)], body := appendBody 1}

def builder : AnfModule :=
  ⟨[{name := "build",params := [(0,.owned),(1,.owned)],body := buildBody 0 1},append],0⟩

def loop : AnfFunDecl :=
  {name := "build",params := [(0,.owned),(1,.owned)],body := buildLoop 1}

theorem selected : upliftModule builder = ⟨[loop,append],0⟩ := rfl

private theorem loop_pattern :
    ∀ d ∈ (upliftModule builder).funcs, Pattern (fun v => v ∉ (formal d.params).borrowed) d.body := by
  rw [selected]
  intro d h
  change d ∈ [loop,append] at h
  rcases List.mem_cons.mp h with rfl|h
  · exact .branch (.join (.branch
      (.bind (.prim ..) (.bind (.ctor ..) (.bind (.prim ..) (.jump ..)))) (.tail ..))
      (.jump ..)) (.ret _)
  obtain rfl := List.mem_singleton.mp h
  exact list_pattern (by simp [append,formal]) (.rebuild (.call (.spend rfl)))
    (.ret _) (.call (.bind (.ctor ..) (.ret _)))

/-- The source run may precede the conversion from recursive append
to one final append with a suffix built by a capturing join. -/
theorem builder_owned {xs v fuel} (run : evalPureModule fuel builder xs = some v) :
    ∃ r h, Owned (perceusCompileModule (upliftModule builder)) xs v r h := by
  obtain ⟨n,ev⟩ := (congrFun (congrFun (upliftModule_sound builder) xs) v).mpr
    (show results builder xs v from ⟨fuel,run⟩)
  refine insert_patterns ?_ ?_ loop_pattern ev
  · rw [selected]
    refine ⟨by decide,?_⟩
    intro d h
    change d ∈ [loop,append] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨by unfold loop buildLoop suffixBody; fresh_values,rfl⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨by unfold append appendBody listCases; fresh_values,rfl⟩
  · rw [selected]
    intro d h
    change d ∈ [loop,append] at h
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    obtain rfl := List.mem_singleton.mp h
    rfl

def pack (xs : List PureVal) : PureVal := xs.foldr consV nilV

private theorem cat_pack (xs : List PureVal) (v : PureVal) :
    cat (pack xs) v = some (xs.foldr consV v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (cat (pack xs) v).map (consV x) = _
    rw [ih]
    rfl

theorem build_owned (xs : List PureVal) (count : UInt64) :
    ∃ r h, Owned (perceusCompileModule (upliftModule builder)) [.scalar count,pack xs]
      (xs.foldr consV (desc count.toNat)) r h := by
  have first : Has builder.funcs 0 [0,1] (buildBody 0 1) := ⟨_,rfl,rfl,rfl⟩
  have second : Has builder.funcs 1 [0,1] (appendBody 1) := ⟨_,rfl,rfl,rfl⟩
  have run := source_build second first count.toNat count rfl (pack xs)
  rw [cat_pack] at run
  split at run
  · rename_i zero
    rw [zero]
    obtain ⟨_,ev⟩ := (call_ok ..).mp run
    exact builder_owned ev
  · obtain ⟨_,ev⟩ := (call_ok ..).mp run
    exact builder_owned ev

open SpecConstr

/-- The optimizing pass's loop test carries a constructor on a back
edge. The branch returning its field cancels exactly one ticket. -/
theorem join_owned (mixed : Bool) {args v k}
    (run : evalPureModule k (joinLoop mixed) args = some v) :
    ∃ r h, Owned (perceusCompileModule (joinLoop mixed)) args v r h := by
  refine insert_patterns ?_ ?_ ?_ run
  · refine ⟨by simp [joinLoop],?_⟩
    intro d h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨by fresh_values,rfl⟩
  · intro d h
    obtain rfl := List.mem_singleton.mp h
    rfl
  · intro d h
    obtain rfl := List.mem_singleton.mp h
    refine .bind (.ctor ..) (.join (.cases ?_ ?_ ?_) (.jump ..))
    · intro t sc xs b m
      cases List.mem_singleton.mp m
      exact ⟨fun _ _ _ => ⟨by simp [formal],rfl⟩,.rebuild (.branch
        (.bind (.prim ..) (by intros; contradiction) (.spend rfl))
        (.cancel (fun _ => rfl)) rfl)⟩
    · intro t sc xs b m
      cases List.mem_singleton.mp m
      exact .branch (.bind (.prim ..) (.bind (.ctor ..) (.bind (.prim ..) (.jump ..)))) (.ret _)
    · rintro b h
      cases h
      exact .ret _

/-- Delete precisely the cancellation on the normal exit of the generated
loop. A different shape leaves the program unchanged and fails the test. -/
private def omitCancel : AnfExp → AnfExp
  | .letVal y z (.jp j ps (.cases x [.mk tag false xs
      (.reset t a w ys (.ifScalar c l (.dropReuse _ r)))] d) b) rep =>
      .letVal y z (.jp j ps (.cases x [.mk tag false xs
        (.reset t a w ys (.ifScalar c l r))] d) b) rep
  | e => e

private def leaking : AnfModule :=
  let m := perceusCompileModule (joinLoop false)
  {m with funcs := m.funcs.map fun d => {d with body := omitCancel d.body}}

/-- Four successful reuses followed by a successful scalar return do
not imply exact ownership. The mutated exit leaves an unreachable hole. -/
theorem tooth_cancel :
    let m := joinLoop false
    let good := perceusCompileModule m
    checkPerceusModule m good = true ∧ checkPerceusModule m leaking = false ∧
    evalRcModule 128 good [.scalar 4] = .ok (.scalar 42,
      {cells := #[.free],freshAllocs := 1,reuseHits := 4,freeCount := 1}) ∧
    evalRcModule 128 leaking [.scalar 4] = .ok (.scalar 42,
      {cells := #[.reuseHole 1],freshAllocs := 1,reuseHits := 4}) ∧
    (∃ r h, Owned good [.scalar 4] (.scalar 42) r h) ∧
    ∀ r h, ¬ Owned leaking [.scalar 4] (.scalar 42) r h := by
  have bad : evalRcModule 128 leaking [.scalar 4] = .ok (.scalar 42,
      {cells := #[.reuseHole 1],freshAllocs := 1,reuseHits := 4}) := rfl
  refine ⟨rfl,rfl,rfl,bad,join_owned false (k := 64) rfl,?_⟩
  intro r h owned
  have eq := (OwnershipBoundary.unique owned bad).2
  subst h
  exact owned.exactCounts.noHoles 0 1 rfl

end Sinter.Assurance.OwnershipPatterns
