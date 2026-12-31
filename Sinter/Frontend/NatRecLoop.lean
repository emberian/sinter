/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.EvalFast
import Sinter.Frontend.LeanExpr

/-! Ascending order matters. Starting at 1, append the decimal digits
    0 through n-1. A descending traversal would return 13210 at n = 4. -/
set_option Elab.async false
namespace Sinter.Frontend.NatRecLoop
open Sinter.Ir Sinter.Perceus

def entry := KName.mkSimple "digits"

def env : KEnv :=
  let nat := KExpr.const (.mkSimple "Nat") []
  let times := KExpr.mkApps (.const (.mkStr2 "Nat" "mul") []) [.bvar 0,.lit (.natVal 10)]
  let add := KExpr.mkApps (.const (.mkStr2 "Nat" "add") []) [times,.bvar 1]
  let step := KExpr.lam .anonymous nat (.lam .anonymous nat add)
  let body := KExpr.mkApps (.const (.mkStr2 "Nat" "rec") [.succ .zero])
    [.lam .anonymous nat nat,.lit (.natVal 1),step,.bvar 0]
  { decls := [.defn entry [] (.forallE .anonymous nat nat) (.lam .anonymous nat body) none] }

def digits (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun i ih => ih * 10 + i) n

def callFree (m : SinterModule) : Bool :=
  m.funcs.toList.all fun f =>
    (List.range f.numOps.toNat).all fun p =>
      match f.getSlot? p with
      | some (.call ..) => false
      | _ => true

/-- Applies to every reachable step, with no bound on the input or
    number of backedges. Only ordinary calls can push a frame. -/
theorem frames {m : SinterModule} (free : callFree m = true) (s t : ExecState)
    (empty : s.frames = []) (h : stepState m s = some (.next t)) : t.frames = [] := by
  unfold stepState stepWith at h
  split at h <;> try contradiction
  rename_i hf
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i op hs
  have inRange : s.pc.toNat < m.funcs[s.funcId.toNat].numOps.toNat := by
    unfold SinterFunc.getSlot? at hs
    split at hs <;> first | contradiction | exact (by rename_i h; exact h.1)
  have valid := List.all_eq_true.mp free m.funcs[s.funcId.toNat] (by simp)
  have notCall := List.all_eq_true.mp valid _ (List.mem_range.mpr inRange)
  rw [hs] at notCall
  cases op <;> try contradiction
  all_goals
    try simp only [empty] at h
    repeat first | (split at h) | (injection h with h; injection h with h; subst t; first | rfl | exact empty)
                 | contradiction | nomatch h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem digits_loop :
    (match compileKernelToAnf env entry, compileKernelToMachSsa env entry with
    | .ok (pureCode,_), .ok m =>
      let run := fun (n : Nat) =>
        evalPureModule 128 pureCode [.scalar n.toUInt64] == some (.scalar (digits n).toUInt64) &&
        match evalModule 512 m [tagScalar n.toUInt64] #[] with
        | some (.returned x _ _) => x == tagScalar (digits n).toUInt64
        | _ => false
      checkModuleWf m && m.funcs.size == 1 && callFree m &&
        m.funcs[0]!.blocks.size > 1 && run 0 && run 1 && run 4 && digits 4 == 10123
    | _, _ => false) = true := by
  simp only [evalModule_eq_indexed, checkModuleWf_eq_fast, callFree,
    ← SinterFunc.slotReader_eq, ← SinterFunc.indexedReader_eq]
  decide +kernel

/-- Specialize the frame theorem to the very module checked above. -/
theorem digits_constant_stack :
    ∃ m, compileKernelToMachSsa env entry = .ok m ∧
    ∀ (s t : ExecState), s.frames = [] → stepState m s = some (.next t) → t.frames = [] := by
  have h := digits_loop
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨_,by assumption,frames h.1.1.1.1.1.2⟩
  all_goals cases h

private def descendingEnv : KEnv :=
  let nat := KExpr.const (.mkSimple "Nat") []
  let state := KExpr.forallE .anonymous nat nat
  let times := KExpr.mkApps (.const (.mkStr2 "Nat" "mul") []) [.bvar 0,.lit (.natVal 10)]
  let add := KExpr.mkApps (.const (.mkStr2 "Nat" "add") []) [times,.bvar 2]
  let step := KExpr.lam .anonymous nat
    (.lam .anonymous state (.lam .anonymous nat (.app (.bvar 1) add)))
  let body := KExpr.mkApps (.const (.mkStr2 "Nat" "rec") [.succ .zero])
    [.lam .anonymous nat state,.lam .anonymous nat (.bvar 0),step,.bvar 0,.lit (.natVal 1)]
  { decls := [.defn entry [] state (.lam .anonymous nat body) none] }

/- #tooth A saturated function-valued IH visits predecessors in reverse
    order. Check both interpreters, the zero case and the emitted call table. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem descending_loop :
    (match compileKernelToAnf descendingEnv entry, compileKernelToMachSsa descendingEnv entry with
    | .ok (code,_), .ok m =>
      let run := fun n expected =>
        evalPureModule 128 code [.scalar n] == some (.scalar expected) &&
        match evalModule 512 m [tagScalar n] #[] with
        | some (.returned x _ _) => x == tagScalar expected
        | _ => false
      checkModuleWf m && m.funcs.size == 1 && callFree m && run 0 1 && run 4 13210
    | _, _ => false) = true := by
  simp only [evalModule_eq_indexed, checkModuleWf_eq_fast, callFree,
    ← SinterFunc.slotReader_eq, ← SinterFunc.indexedReader_eq]
  decide +kernel

/-- The base alone captures the first argument. The two calls in the
    successor arm supply different state, under a non-tail addition. -/
private def branchingEnv : KEnv :=
  let nat := KExpr.const (.mkSimple "Nat") []
  let state := KExpr.forallE .anonymous nat nat
  let add := fun a b => KExpr.mkApps (.const (.mkStr2 "Nat" "add") []) [a,b]
  let next := add (.bvar 0) (.lit (.natVal 1))
  let branch := add (.app (.bvar 1) (.bvar 0)) (.app (.bvar 1) next)
  let step := KExpr.lam .anonymous nat (.lam .anonymous state (.lam .anonymous nat branch))
  let zero := KExpr.lam .anonymous nat (add (.bvar 2) (.bvar 0))
  let body := KExpr.mkApps (.const (.mkStr2 "Nat" "rec") [.succ .zero])
    [.lam .anonymous nat state,zero,step,.bvar 0,.lit (.natVal 3)]
  { decls := [.defn entry [] (.forallE .anonymous nat state)
      (.lam .anonymous nat (.lam .anonymous nat body)) none] }

/-- #tooth Inspect erasure before inlining can obscure the calling
    convention. Both calls must target the same three-parameter worker.
    Reusing the first result or losing the capture changes 36. -/
private def branchingCheck : Bool := Id.run do
  let .ok (m,_,_) := eraseEntriesWith branchingEnv [("entry",entry)] 64 false false {} []
    | return false
  let [_,worker] := m.funcs | return false
  let run := fun n expected =>
    evalPureModule 32 m [.scalar 5,.scalar n] == some (.scalar expected)
  return worker.params.length == 3 && (Inline.edges worker.body).count 1 == 2 &&
    run 0 8 && run 2 36

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem direct_predecessor : branchingCheck = true := by decide +kernel

end Sinter.Frontend.NatRecLoop
