-- SPDX-License-Identifier: AGPL-3.0-only
/-! The standard String searcher on a one-character, nonempty string
selects exactly the matching characters. Rejection can group any
number of non-matching characters, so the proof handles whole gaps. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

def emit (c : Char) (r : String) (d : Char) : List Char :=
  if d = c then r.toList else [d]

def scan (c : Char) (r s : String) : String :=
  String.ofList (s.toList.flatMap (emit c r))

private theorem unchanged (c : Char) (r : String) (s : String) (h : c ∉ s.toList) : scan c r s = s := by
  have aux : ∀ l : List Char, c ∉ l → l.flatMap (emit c r) = l := by
    intro l
    induction l with
    | nil => simp
    | cons d ds ih =>
      intro h
      have hd : d ≠ c := fun eq => h (by simp [eq])
      have ht : c ∉ ds := fun mem => h (List.mem_cons_of_mem _ mem)
      simp [emit, hd, ih ht]
  simp [scan, aux _ h]

private theorem append (c : Char) (r s t : String) : scan c r (s ++ t) = scan c r s ++ scan c r t := by
  apply String.toList_inj.mp
  simp [scan, String.toList_append]

private theorem gap {s : Slice} {p q : s.Pos} {a b g : String} {c : Char}
    (hp : p.Splits a (g ++ b)) (hq : q.Splits (a ++ g) b)
    (miss : ∀ t, p ≤ t → t < q → ¬ MatchesAt (String.singleton c) t) : c ∉ g.toList := by
  intro has
  obtain ⟨xs,ys,h⟩ := List.append_of_mem has
  have eq : g = String.ofList xs ++ (String.singleton c ++ String.ofList ys) := by
    apply String.toList_inj.mp
    simp [String.toList_append, h]
  subst g
  simp only [String.append_assoc] at hp hq
  have mid := hp.splits_rotateRight
  apply miss _ ((hp.le_iff_exists_eq_append mid).mpr ⟨_,rfl,rfl⟩)
  · apply (mid.lt_iff_exists_eq_append hq).mpr
    refine ⟨String.singleton c ++ String.ofList ys, ?_, by simp [String.append_assoc], by simp [String.append_assoc]⟩
    intro he
    have := congrArg String.toList he
    simp [String.toList_append] at this
  · exact ForwardStringSearcher.matchesAt_iff_splits.mpr ⟨_,_,mid⟩

private def step (s : Slice) (r : String) : String → SearchStep s → String := fun
  | acc, .matched .. => acc ++ ToSlice.toSlice r
  | acc, .rejected p q => acc ++ s.slice! p q

private theorem fold {s : Slice} {p : s.Pos} {ops : List (SearchStep s)}
    (c : Char) (r acc : String) (valid : IsValidSearchFrom (String.singleton c) p ops) :
    ops.foldl (step s r) acc = acc ++ scan c r (s.sliceFrom p).copy := by
  induction valid generalizing acc with
  | endPos => simp [scan]
  | matched m _ ih =>
    obtain ⟨a,b,hp,hq⟩ := ForwardStringSearcher.isLongestMatchAt_iff_splits.mp m
    rw [List.foldl_cons, ih, hp.copy_sliceFrom_eq, hq.copy_sliceFrom_eq, append]
    have single : scan c r (String.singleton c) = r := by simp [scan, emit]
    simp [single, step, String.appendSlice_eq, String.append_assoc]
    exact String.copy_toSlice
  | @mismatched _ p q lt miss _ ih =>
    have le : p ≤ q := Std.le_of_lt lt
    obtain ⟨a,b,hp,hq⟩ := (String.Slice.copy_slice_eq_iff_splits (pos₁ := p) (pos₂ := q)).mp ⟨le,rfl⟩
    rw [List.foldl_cons, ih, hp.copy_sliceFrom_eq, hq.copy_sliceFrom_eq, append,
      unchanged c r _ (gap hp hq miss)]
    simp [step, String.appendSlice_eq, ← String.Slice.slice_eq_slice! (h := le), String.append_assoc]

theorem replace_eq (c : Char) (r : String) :
    (fun s : String => s.replace (String.singleton c) r) = fun s => scan c r s := by
  funext s
  have valid := (ForwardStringSearcher.lawfulToForwardSearcherModel
    (pat := String.singleton c) (by simp)).isValidSearchFrom_toList s.toSlice
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  have h := fold c r "" valid
  simp only [String.Slice.sliceFrom_startPos, String.copy_toSlice, String.empty_append] at h
  exact h

/-- Adjacent substitutions that each emit at most one character admit a
single filtering traversal. The second substitution sees the output of
the first, including a newly introduced match. -/
def one (c : Char) (r : Option Char) (d : Char) := if d = c then r else some d

def filter (f : Char → Option Char) (s : String) := String.ofList (s.toList.filterMap f)

theorem one_eq (c : Char) (r : Option Char) :
    (fun s : String => s.replace (String.singleton c) (String.ofList r.toList)) =
      filter (one c r) := by
  rw [replace_eq]
  funext s
  unfold filter scan
  congr 1
  induction s.toList with
  | nil => rfl
  | cons d ds ih =>
    by_cases test : d = c
    · cases r <;> simp [one, emit, test] at ih ⊢ <;> exact ih
    · simp [one, emit, test] at ih ⊢
      exact ih

theorem fuse (f g : Char → Option Char) :
    (fun s => filter g (filter f s)) = filter (fun x => (f x).bind g) := by
  funext s
  simp [filter, List.filterMap_filterMap]

end Sinter.Core.Observation.Replace
