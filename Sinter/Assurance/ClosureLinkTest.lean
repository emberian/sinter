/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ClosureSpecialize
import Sinter.Frontend.Specialize

/-! Higher-order linking with distinct worker layouts for `twice`.
An arithmetic callback captures one of the two entry arguments.
The two copies of `twice` capture neither. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ClosureLink.Iterate
open Frontend Perceus CicErasureSim

def arithmetic (op : NatArith) : AnfFunDecl :=
  { name := "arith", params := [(0,.owned),(1,.owned)]
    body := finish (.runtimeCall (.numeric op.numOp) [.var 0,.var 1]) }

/-- The callback uses only the numeric observation, independent of the
table at which clients interpret their input and output values. -/
theorem arithmetic_link (obs : Table) {ds : Table} {k : Nat} {op : NatArith}
    (atK : ds[k]? = some (arithmetic op)) (a : Nat) (ρ : List CicVal) :
    Endo (fun _ => Observed obs) ds (.closure false (.natPrim op) (.nat a :: ρ)) (.pap k 2 [.nat a]) := by
  refine Arrow.worker atK rfl ?_
  intro v q arg n w ev
  cases n with
  | zero => contradiction
  | succ =>
    cases v <;> simp [reduce] at ev
    cases ev
    rw [arg.nat]
    refine ⟨_,2,finish_eval ?_,.reference (.nat _)⟩
    exact RuntimeOp.numeric_arithmetic ..

def ground : AnfFunDecl :=
  { name := "ground", params := [(0,.owned),(1,.owned)], body := twiceCode 0 1 2 3 }

def higher : AnfFunDecl :=
  { name := "higher", params := [(5,.owned),(2,.owned)], body := twiceCode 5 2 0 1 }

def source (op : NatArith) : Term :=
  let t := Term.lam false (.lam false twiceBody)
  let f := Term.lam false (.natPrim op)
  .app false (.app false t (.app false (.app false t t) f)) (.var 1)

def main : AnfFunDecl :=
  { name := "iterate", params := [(0,.owned),(1,.owned)]
    body :=
      .letVal 2 (.mkPap 1 2 []) (
      .letVal 3 (.mkPap 2 2 []) (
      .letVal 4 (.mkPap 1 2 []) (
      .letVal 5 (.applyN (.var 3) [.var 4]) (
      .letVal 6 (.mkPap 3 2 [.var 0]) (
      .letVal 7 (.applyN (.var 5) [.var 6]) (
      .letVal 8 (.applyN (.var 2) [.var 7]) (
      .letVal 9 (.applyN (.var 8) [.var 1]) (.ret (.var 9))))))))) }

def program (op : NatArith) : AnfModule := ⟨[main,ground,higher,arithmetic op],0⟩

/-- The PAP at slot 5 is called and the PAP it produces at 7 becomes
the argument of the next call. No input has a reference code obligation. -/
theorem body (op : NatArith) (a x : Nat) :
    Body Observed (program op).funcs [.nat a,.nat x] (source op)
      [(1,.nat x),(0,.nat a)] main.body := by
  let ds := (program op).funcs
  let ρ := [CicVal.nat a,.nat x]
  let env : PureEnv := [(1,.nat x),(0,.nat a)]
  have g := twice_link Observed ρ (ds := ds) (d := ground) (k := 1)
    (fn := 0) (arg := 1) (tmp := 2) (dst := 3) rfl rfl rfl (by decide) (by decide)
  have h := twice_link (Endo Observed) ρ (ds := ds) (d := higher) (k := 2)
    (fn := 5) (arg := 2) (tmp := 0) (dst := 1) rfl rfl rfl (by decide) (by decide)
  have ar : Endo Observed ds (.closure false (.natPrim op) ρ) (.pap 3 2 [.nat a]) := by
    have ar := arithmetic_link ds (ds := ds) (k := 3) (op := op) rfl a [.nat x]
    exact ar.map (fun h => h) (fun h => h)
  have square (σ : PureEnv) :=
    Emits.app (dst := 5)
      (Emits.lam (env := σ) (caps := []) (dst := 3) rfl h)
      (fun τ _ => Emits.lam (env := τ) (caps := []) (dst := 4) rfl g) (by decide)
  have fourth (σ : PureEnv) (keep : Preserves [2] env σ) :=
    Emits.app (dst := 7) (square σ) (fun τ stable =>
      Emits.lam (env := τ) (caps := [.var 0]) (dst := 6) (by
        rw [evalPureAtoms, stable 0 (by decide), keep 0 (by decide)]; rfl) ar) (by decide)
  have eighth := Emits.app (dst := 8)
    (Emits.lam (env := env) (caps := []) (dst := 2) rfl g) fourth (by decide)
  exact (Emits.app (dst := 9) eighth (fun σ stable =>
    Emits.var (i := 1) (a := .var 1) (env := σ) rfl
      (stable 1 (by decide)) (.reference (.nat x))) (by decide)).ret

def answer (op : NatArith) (a x : Nat) : Nat :=
  let f := op.compute a
  let g := fun z => f (f z)
  let h := fun z => g (g z)
  h (h x)

/-- `twice ((twice twice) (op a)) x` for arbitrary naturals, including
boxed inputs and intermediate results. -/
theorem linked (op : NatArith) (a x : Nat) :
    reduce 16 [.nat a,.nat x] (source op) = some (.nat (answer op a x)) ∧
    ∃ n, evalPureModule n (program op) [.nat a,.nat x] = some (.nat (answer op a x)) := by
  refine ⟨rfl,?_⟩
  obtain ⟨q,n,run,rel⟩ := body op a x (n := 16) (v := .nat (answer op a x)) rfl
  rw [rel.nat] at run
  exact ⟨n,run⟩

/-- Transfer the closed numeric observation through the full production
sequence, including pruning and renumbering. -/
theorem compiled (op : NatArith) (a x : Nat) (l : Perceus.Specialize.Limits) :
    ∃ n, evalPureModule n (Frontend.Specialize.compileAnf (program op) l).1
      [.nat a,.nat x] = some (.nat (answer op a x)) :=
  (Frontend.Specialize.compileAnf_pure_sound _ _ _ _).mp (linked op a x).2

private theorem reference_slot {ds : Table} {ρ : List CicVal} {b : Term} {p : PureVal}
    (h : Related ds (.closure false b ρ) p) :
    ∃ k vs, p = .pap k (vs.length + 1) vs := by
  cases h with
  | @clos _ _ _ Γ vs k fr _ => exact ⟨k,vs,by simp [ports,fr.lengths]⟩

/-- The ground worker's PAP has two open slots. This rules out the
reference relation regardless of the table. The higher worker accepts it
even after both workers have been simplified. The returned PAP is reusable
for every arithmetic capture, and its output is passed back to the ground
worker and applied to any initial value. -/
theorem open_call (op : NatArith) (l : Perceus.Specialize.Limits) (ρ : List CicVal) :
    let ds := (Perceus.Specialize.simplify (program op) l).funcs
    ¬ Related ds (twice ρ) (.pap 1 2 []) ∧
      ∃ q n, evalPureApply n ds (.pap 2 2 []) [.pap 1 2 []] = some q ∧
        Endo (Endo Observed) ds (.closure false twiceBody (twice ρ :: ρ)) q ∧
        ∀ a, ∃ u i v j, evalPureApply i ds q [.pap 3 2 [.nat a]] = some u ∧
          evalPureApply j ds (.pap 1 2 []) [u] = some v ∧
          ∀ x, ∃ k, evalPureApply k ds v [.nat x] = some (.nat (answer op a x)) := by
  constructor
  · intro rel
    obtain ⟨_,_,eq⟩ := reference_slot rel
    simp at eq
    obtain ⟨_,_,rfl⟩ := eq
    contradiction
  · have g := twice_simplified Observed ρ (program op) l (d := ground) (k := 1)
      (fn := 0) (arg := 1) (tmp := 2) (dst := 3) rfl rfl rfl (by decide) (by decide)
    have h := twice_simplified (Endo Observed) ρ (program op) l (d := higher) (k := 2)
      (fn := 5) (arg := 2) (tmp := 0) (dst := 1) rfl rfl rfl (by decide) (by decide)
    obtain ⟨q,n,step,four⟩ := h.apply g (fuel := 1)
      (v := .closure false twiceBody (twice ρ :: ρ)) rfl
    refine ⟨q,n,step,four,?_⟩
    intro a
    let ds := (Perceus.Specialize.simplify (program op) l).funcs
    let stepFn : CicVal := .closure false (.natPrim op) (.nat a :: ρ)
    have ar : Endo Observed ds stepFn (.pap 3 2 [.nat a]) :=
      (arithmetic_link ds (ds := (program op).funcs) (k := 3) (op := op) rfl a ρ).transport
        (simplify_agreement (program op) l) (fun _ _ arg => arg) (fun _ _ out => out)
    let twiceFn : CicVal := .closure false twiceBody (stepFn :: ρ)
    let fourFn : CicVal := .closure false twiceBody (twiceFn :: ρ)
    obtain ⟨u,i,left,inner⟩ := four.apply ar (fuel := 4) (v := fourFn) rfl
    obtain ⟨v,j,right,outer⟩ := g.apply inner (fuel := 1)
      (v := .closure false twiceBody (fourFn :: ρ)) rfl
    refine ⟨u,i,v,j,left,right,?_⟩
    have returned : Observed ds (.closure false twiceBody (fourFn :: ρ)) v :=
      (outer.map (C := Related) (D := Observed) (fun arg => .reference arg) (fun out => out)).observed
    intro x
    obtain ⟨w,k,run,out⟩ := returned.apply (fuel := 16) (w := .nat (answer op a x)) (.nat x) rfl
    rw [out.nat] at run
    exact ⟨k,run⟩

private theorem deterministic {ds : Table} {f q u v : PureVal} {i j : Nat}
    (a : evalPureApply i ds f [q] = some u) (b : evalPureApply j ds f [q] = some v) :
    u = v := by
  obtain ⟨k,hk⟩ := ((CallArity.self ds (i+1)).2.2.2 f [q]).1 i (by omega) u a
  obtain ⟨l,hl⟩ := ((CallArity.self ds (j+1)).2.2.2 f [q]).1 j (by omega) v b
  exact Option.some.inj ((hk _ (Nat.le_max_left k l)).symm.trans (hl _ (Nat.le_max_right k l)))

def once : AnfFunDecl := {ground with body := finish (.applyN (.var 0) [.var 1])}

/-- Same slot, arity and parameters, but dropping the second invocation
is observable. One application of the increment callback returns one. -/
theorem rejects_once : ¬ Endo (Endo Observed) [once,arithmetic .add] (twice []) (.pap 0 2 []) := by
  intro bad
  let ds := [once,arithmetic .add]
  have inc : Endo Observed ds (.closure false (.natPrim .add) [.nat 1]) (.pap 1 2 [.nat 1]) :=
    (arithmetic_link ds (ds := ds) (k := 1) (op := .add) rfl 1 []).map (fun h => h) (fun h => h)
  obtain ⟨p,i,first,h⟩ := bad.apply inc (fuel := 1)
    (v := .closure false twiceBody [.closure false (.natPrim .add) [.nat 1]]) rfl
  obtain rfl := deterministic first
    (show evalPureApply 1 [once,arithmetic .add] (.pap 0 2 []) [.pap 1 2 [.nat 1]] =
      some (.pap 0 2 [.pap 1 2 [.nat 1]]) from rfl)
  obtain ⟨r,j,second,out⟩ := h.apply (fuel := 4) (v := .nat 2) (.reference (.nat 0)) rfl
  rw [out.nat] at second
  have eq := deterministic second
    (show evalPureApply 8 [once,arithmetic .add] (.pap 0 2 [.pap 1 2 [.nat 1]]) [.nat 0] =
      some (.nat 1) from rfl)
  have := congrArg PureVal.nat? eq
  simp [PureVal.nat_roundtrip] at this

end Sinter.Assurance.ClosureLink.Iterate
