/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! A lexical loop for Nat.rec. Pass the index to the step before the
    accumulator. The recursor's step can close over arbitrary data. -/
set_option autoImplicit false
namespace Sinter.Perceus.ScalarIter

def more : AnfExp :=
  .letVal 4 (.applyN (.var 1) [.var 3])
    (.letVal 5 (.applyN (.var 4) [.var 2])
      (.letVal 6 (.prim .sub64 (.var 0) (.scalar 1))
        (.letVal 7 (.prim .add (.var 3) (.scalar 1))
          (.jmp 0 [.var 6,.var 1,.var 5,.var 7]))))

def header : AnfExp := .ifScalar (.var 0) more (.ret (.var 2))
def start (n f z i : AnfAtom) : AnfExp :=
  .jp 0 [0,1,2,3] header (.jmp 0 [n,f,z,i])

abbrev Table := List AnfFunDecl

def run (d : Table) (e : PureEnv) (js : List PureJp) (k : Nat)
    (n : UInt64) (f z : PureVal) (i : UInt64) :=
  evalPureExp k d (e.bindMany [0,1,2,3] [.scalar n,f,z,.scalar i])
    (⟨0,[0,1,2,3],e,header⟩::js) header

variable {d : Table} {e : PureEnv} {js : List PureJp} {k : Nat} {n i : UInt64}
  {f z : PureVal} {a b c j : AnfAtom}

theorem start_eq
    (ha : evalPureAtom e a = some (.scalar n)) (hb : evalPureAtom e b = some f)
    (hc : evalPureAtom e c = some z) (hj : evalPureAtom e j = some (.scalar i)) :
    evalPureExp (k+2) d e js (start a b c j) = run d e js k n f z i := by
  rw [start,evalPureExp,evalPureExp]
  simp only [evalPureAtoms,ha,hb,hc,hj]
  rfl

theorem done (i : UInt64) :
    run d e js (k+2) 0 f z i = some z := by rfl

theorem step (hn : n ≠ 0) :
    run d e js (k+6) n f z i =
      (evalPureApply (k+3) d f [.scalar i]).bind fun g =>
        (evalPureApply (k+2) d g [z]).bind fun z' =>
          run d e js k (n-1) f z' (i+1) := by
  unfold run header
  rw [evalPureExp]
  change evalPureExp (k+5) _ _ _ (if n != 0 then more else .ret (.var 2)) = _
  rw [ite_eq_left (by simpa using hn)]
  cases h : evalPureApply (k+3) d f [.scalar i] with
  | none =>
    rw [more,evalPureExp]
    change (match evalPureApply (k+3) d f [.scalar i] with
            | some v => evalPureExp (k+4) d _ _ _
            | none => none) = _
    rw [h]; rfl
  | some g =>
    rw [more,evalPureExp]
    change (match evalPureApply (k+3) d f [.scalar i] with
            | some v => evalPureExp (k+4) d _ _ _
            | none => none) = _
    rw [h]
    dsimp only [Option.bind_some]
    rw [evalPureExp]
    change (match evalPureApply (k+2) d g [z] with
            | some v => evalPureExp (k+3) d _ _ _
            | none => none) = _
    cases evalPureApply (k+2) d g [z] <;> rfl

theorem more_enough {v : PureVal} (nz : n ≠ 0) (h : run d e js k n f z i = some v) :
    6 ≤ k := by
  obtain _|k := k
  · contradiction
  unfold run header at h
  rw [evalPureExp] at h
  change evalPureExp k _ _ _ (if n != 0 then more else .ret (.var 2)) = _ at h
  rw [ite_eq_left (by simpa using nz), more] at h
  iterate 4
    obtain _|k := k
    · contradiction
    rw [evalPureExp] at h
    split at h <;> try contradiction
  cases k <;> first | contradiction | omega

/-- Induction over completed backedges. The two calls can consume
    different amounts of fuel. No upper bound on the trip count is used. -/
theorem sum {v : PureVal} {x : UInt64}
    (inc : ∀ (k l : Nat) (idx acc : UInt64) (g out : PureVal),
      evalPureApply k d f [.scalar idx] = some g →
      evalPureApply l d g [.scalar acc] = some out → out = .scalar (acc+1))
    (h : run d e js k n f (.scalar x) i = some v) :
    v = .scalar (x+n) := by
  induction k using Nat.strongRecOn generalizing n i x with
  | ind k ih =>
    by_cases hn : n = 0
    · subst n
      obtain _|_|k := k
      · contradiction
      · contradiction
      rw [done] at h
      cases h
      rw [UInt64.add_zero]
    · have len := more_enough hn h
      obtain ⟨k,rfl⟩ : ∃ a, k = a+6 := ⟨k-6,by omega⟩
      rw [step hn] at h
      obtain ⟨g,hg,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
      rw [inc _ _ _ _ _ _ hg hw] at h
      rw [ih k (by omega) h, UInt64.add_assoc, UInt64.add_comm 1, UInt64.sub_add_cancel]

end Sinter.Perceus.ScalarIter

namespace Sinter.Perceus.NatIter
set_option autoImplicit false

/-- Unlike the scalar loop, a nonzero count or an index can be boxed. -/
def more : AnfExp :=
  .letVal 4 (.applyN (.var 1) [.var 3])
    (.letVal 5 (.applyN (.var 4) [.var 2])
      (.letVal 6 (.runtimeCall (.exactNat .sub) [.var 0,.scalar 1])
        (.letVal 7 (.runtimeCall (.exactNat .add) [.var 3,.scalar 1])
          (.jmp 0 [.var 6,.var 1,.var 5,.var 7]))))

def header : AnfExp :=
  .letVal 8 (.runtimeCall .natEq [.var 0,.scalar 0])
    (.ifScalar (.var 8) (.ret (.var 2)) more)

def start (n f z i : AnfAtom) : AnfExp :=
  .jp 0 [0,1,2,3] header (.jmp 0 [n,f,z,i])

def run (d : List AnfFunDecl) (e : PureEnv) (k n : Nat) (f z : PureVal) (i : Nat) :=
  evalPureExp k d (e.bindMany [0,1,2,3] [.nat n,f,z,.nat i])
    [⟨0,[0,1,2,3],e,header⟩] header

variable {d : List AnfFunDecl} {e : PureEnv} {k n i : Nat}
  {f z : PureVal} {a b c j : AnfAtom}

theorem start_eq
    (ha : evalPureAtom e a = some (.nat n)) (hb : evalPureAtom e b = some f)
    (hc : evalPureAtom e c = some z) (hj : evalPureAtom e j = some (.nat i)) :
    evalPureExp (k+2) d e [] (start a b c j) = run d e k n f z i := by
  rw [start,evalPureExp,evalPureExp]
  simp only [evalPureAtoms,ha,hb,hc,hj]
  rfl

theorem done (i : Nat) :
    run d e (k+3) 0 f z i = some z := by rfl

theorem arithmetic (op : NatArith) (a b : Nat) :
    (RuntimeOp.exactNat op).evalPure (some [.nat a,.nat b]) =
      some (.nat (op.compute a b)) := by
  change RuntimeOp.evalExact op _ _ = _
  simp [RuntimeOp.evalExact,PureVal.nat_roundtrip,NatArith.correct]

theorem zero (n : Nat) :
    RuntimeOp.natEq.evalPure (some [.nat n,.scalar 0]) =
      some (.scalar (if n = 0 then 1 else 0)) := by
  change RuntimeOp.evalNatEq (.nat n) (.nat 0) = _
  simp [RuntimeOp.evalNatEq,PureVal.nat_roundtrip]

theorem step (hn : n ≠ 0) :
    run d e (k+7) n f z i =
      (evalPureApply (k+3) d f [.nat i]).bind fun g =>
        (evalPureApply (k+2) d g [z]).bind fun z' =>
          run d e k (n-1) f z' (i+1) := by
  let ρ := e.bindMany [0,1,2,3] [.nat n,f,z,.nat i]
  let js := [PureJp.mk 0 [0,1,2,3] e header]
  have hz : evalPureRhs (k+6) d ρ (.runtimeCall .natEq [.var 0,.scalar 0]) = some (.scalar 0) :=
    (zero n).trans (by rw [ite_eq_right hn])
  unfold run
  rw [header,evalPureExp,hz]
  change evalPureExp (k+5) d (ρ.bind 8 (.scalar 0)) js more = _
  rw [more,evalPureExp]
  change (match evalPureApply (k+3) d f [.nat i] with
          | some v => evalPureExp (k+4) d _ _ _
          | none => none) = _
  cases evalPureApply (k+3) d f [.nat i] with
  | none => rfl
  | some g =>
    dsimp only [Option.bind_some]
    rw [evalPureExp]
    change (match evalPureApply (k+2) d g [z] with
            | some v => evalPureExp (k+3) d _ _ _
            | none => none) = _
    cases evalPureApply (k+2) d g [z] with
    | none => rfl
    | some w =>
      let σ := (((ρ.bind 8 (.scalar 0)).bind 4 g).bind 5 w)
      have hs : evalPureRhs (k+2) d σ (.runtimeCall (.exactNat .sub) [.var 0,.scalar 1]) =
          some (.nat (n-1)) := arithmetic .sub n 1
      have ha : evalPureRhs (k+1) d (σ.bind 6 (.nat (n-1)))
          (.runtimeCall (.exactNat .add) [.var 3,.scalar 1]) = some (.nat (i+1)) :=
        arithmetic .add i 1
      dsimp only [Option.bind_some]
      rw [evalPureExp,hs]
      change evalPureExp (k+2) d (σ.bind 6 (.nat (n-1))) js _ = _
      rw [evalPureExp,ha]
      rfl

end Sinter.Perceus.NatIter
