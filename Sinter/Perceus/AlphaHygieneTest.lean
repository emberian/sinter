/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.AlphaHygiene
import Sinter.Frontend.LeanExpr
import Sinter.Runtime.Allocator
import Sinter.Assurance.PerceusUniversalSim

set_option autoImplicit false
namespace Sinter.Perceus.AlphaHygieneTest
open RcSound

def inputs : List PureVal := [.ctor 1 [.scalar 42], .ctor 2 []]

def leaked : RcHeap :=
  { cells := #[.live 1 (.ctor 2 []), .free], freshAllocs := 2, freeCount := 1 }

def released : RcHeap :=
  { cells := #[.free, .free], freshAllocs := 2, freeCount := 2 }

def repaired := freshenModule Production.shadow

set_option maxRecDepth 8192 in
/-- #tooth. Even a raw reset now releases both boxes. The checker
still requires distinct binders, so the frontend freshens the source. -/
theorem tooth_shadow :
    NoShadowDecl Production.shadow.funcs[0]! = false ∧
    accepted Production.shadow = false ∧
    evalPureModule 4 Production.shadow inputs = some (.scalar 42) ∧
    (∀ n, evalRcModule (n+4) Production.shadowBefore inputs = .ok (.scalar 42,leaked)) ∧
    ¬ Exact leaked (.scalar 42) ∧ Production.Sound Production.shadow inputs (.scalar 42) ∧
    (∀ n, evalRcModule (n+5) (perceusCompileModule Production.shadow) inputs =
      .ok (.scalar 42,released)) := by
  obtain ⟨pureRun,old,leak,now⟩ := Production.tooth_shadow
  refine ⟨?_, rfl, pureRun, old, leak, now, fun _ => rfl⟩
  simp [Production.shadow, NoShadowDecl, AlphaHygiene.markAll, AlphaHygiene.mark,
    AlphaHygiene.scan, AlphaHygiene.scanArms, BitSet.contains_insert, BitSet.contains_empty]

set_option maxRecDepth 8192 in
theorem repaired_accepted : accepted repaired = true := rfl

set_option maxRecDepth 8192 in
/-- With the additional drop, the only unsuccessful runs exhaust fuel. -/
theorem repaired_evalRc (fuel : Nat) :
    evalRcModule fuel (perceusCompileModule repaired) inputs =
      if fuel < 5 then .error .outOfFuel else .ok (.scalar 42,released) := by
  rcases fuel with _|_|_|_|_|n <;> rfl

/-- Connect the checked compiler to the original source evaluation.
The certificate is for the hygienic input and its actual production output. -/
theorem checked_sound {m : AnfModule} {args : List PureVal} {v : PureVal} {fuel : Nat}
    (ck : accepted (freshenModule m) = true)
    (ev : evalPureModule fuel m args = some v) : Production.Sound (freshenModule m) args v := by
  rw [← freshenModule_evalPure_eq] at ev
  obtain ⟨w,h,n,run,rel,bal⟩ := checkPerceusModule_balanced ck ev
  exact ⟨w,h,⟨n,run⟩,rel,bal.exact,.result rel bal⟩

/-- #tooth. Every successful pure input to the original example enjoys
exact RC conservation after freshening, including non-scalar fields. -/
theorem shadow_sound {args : List PureVal} {v : PureVal} {fuel : Nat}
    (ev : evalPureModule fuel Production.shadow args = some v) :
    Production.Sound repaired args v :=
  checked_sound repaired_accepted ev

/-- The remaining reference belongs to the returned box when the
matched field is itself a pointer. -/
theorem boxed_field :
    evalRcModule 12 (perceusCompileModule repaired) [.ctor 1 [.ctor 3 []], .ctor 2 []] =
      .ok (.ptr 1, { cells := #[.free, .live 1 (.ctor 3 []), .free],
                     freshAllocs := 3, freeCount := 2 }) := rfl

set_option maxRecDepth 8192 in
theorem tooth_freshened :
    Production.Sound repaired inputs (.scalar 42) ∧
    (∀ k ≥ 5, evalRcModule k (perceusCompileModule repaired) inputs = .ok (.scalar 42,released)) ∧
    Exact released (.scalar 42) ∧ ClosedRcInv released {owned := [(0,.scalar 42)]} ∧
    ∀ i, released.getCell i = .free := by
  have sound : Production.Sound repaired inputs (.scalar 42) :=
    shadow_sound (fuel := 4) Production.tooth_shadow.1
  have run : ∀ k ≥ 5, evalRcModule k (perceusCompileModule repaired) inputs =
      .ok (.scalar 42,released) := fun k hk => by rw [repaired_evalRc, ite_eq_right (by omega)]
  refine ⟨sound,run,?_⟩
  obtain ⟨v,h,⟨n,hk⟩,_,out,_⟩ := sound
  cases (hk (n+5) (by omega)).symm.trans (run (n+5) (by omega))
  exact ⟨out,out.ownership,out.free_of_scalar⟩

/-! Distinguish binder sites, namespaces, lexical lookup and metadata. -/

private def leaf : AnfExp := .ret (.var 0)

#guard !NoShadowExp (({} : BitSet).insert 64) (.letVal 64 (.atom (.var 64)) leaf)
#guard !NoShadowExp {} (.jp 7 [1,1] leaf leaf)
#guard !NoShadowExp {} (.reset 7 0 2 [7,8] leaf)
#guard !NoShadowExp {} (.reset 7 0 2 [8,8] leaf)
#guard !NoShadowExp {} (.cases 0 [.mk 0 false [1] leaf, .mk 1 false [1] leaf] none)
#guard !NoShadowExp {} (.cases 0 [.mk 0 false [2] leaf] (some (.letVal 2 (.atom (.var 0)) leaf)))
#guard !NoShadowExp {} (.ifScalar (.var 0) (.jp 1 [2] leaf leaf) (.jp 2 [2] leaf leaf))
#guard NoShadowExp ∅ (.jp 0 [0] (.jmp 0 [.var 0]) (.jmp 0 [.scalar 1]))

private def duplicates : AnfFunDecl :=
  { name := "duplicates", params := [(0,.borrowed),(0,.owned)], body := leaf }

#guard !NoShadowDecl duplicates

/-- Both actual arguments have a destination. The last becomes visible. -/
theorem duplicate_formals :
    (freshenDecl duplicates).params = [(0,.borrowed),(2,.owned)] ∧
    (freshenDecl duplicates).body = .ret (.var 2) ∧
    evalPureModule 1 (freshenModule ⟨[duplicates],0⟩) [.scalar 5,.scalar 6] = some (.scalar 6) ∧
    evalPureModule 1 (freshenModule ⟨[duplicates],0⟩) [.scalar 5] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

private def capture : AnfFunDecl :=
  { name := "capture", params := [(0,.owned),(1,.borrowed)], nextFreshId := 0
    body := .jp 9 [0,0]
      (.letVal 0 (.prim .add (.var 0) (.var 1)) leaf .tagged63)
      (.letVal 1 (.atom (.scalar 99)) (.jmp 9 [.var 1,.var 0])) }

/-- The jump sees the original 0 again. The join reads its second
formal and the captured 1, even though the caller has since rebound 1. -/
theorem join_capture :
    (freshenDecl capture).nextFreshId = 12 ∧
    (freshenDecl capture).body = .jp 9 [4,6]
      (.letVal 8 (.prim .add (.var 6) (.var 2)) (.ret (.var 8)) .tagged63)
      (.letVal 10 (.atom (.scalar 99)) (.jmp 9 [.var 10,.var 0])) ∧
    evalPureModule 5 (freshenModule ⟨[capture],0⟩) [.scalar 40,.scalar 2] = some (.scalar 42) :=
  ⟨rfl,rfl,rfl⟩

private def resetFields : AnfFunDecl :=
  { name := "token", params := [(0,.owned),(1,.owned)]
    body := .reset 0 1 2 [0,0]
      (.ifScalar (.var 0)
        (.letVal 0 (.reuseCtor 0 7 [.var 0]) leaf)
        (.dropReuse 0 (.dup 0 (.drop 0 leaf)))) }

/-- The reuse token and the value in the final field have the same
source number. Each use must read from the right namespace. -/
theorem reset_names :
    (freshenDecl resetFields).body = .reset 4 2 2 [6,8]
      (.ifScalar (.var 8)
        (.letVal 10 (.reuseCtor 4 7 [.var 8]) (.ret (.var 10)))
        (.dropReuse 4 (.dup 8 (.drop 8 (.ret (.var 8)))))) := rfl

private def sparse : AnfFunDecl :=
  { name := "sparse", params := [(10^12,.owned),(0,.borrowed)], nextFreshId := 0
    signature := { slots := [(10^12,.tagged63,true),(0,.f64,false)], result := .f64 }
    body := .cases 0 [.mk 4 false [10^12] (.ret (.var (10^12)))]
      (some (.ret (.var (10^12)))) }

#guard match freshenDecl sparse with
  | {params := [(0,.owned),(2,.borrowed)], nextFreshId := 6,
     body := .cases 2 [.mk 4 false [4] (.ret (.var 4))] (some (.ret (.var 0))),
     signature := ⟨[(0,.tagged63,true),(2,.f64,false),(4,.tagged63,true)],.f64,none⟩, ..} => true
  | _ => false

/-- A raw read numbered like the first output binder must still fail. -/
theorem no_capture :
    let d : AnfFunDecl := {name := "open", params := [(1,.owned)], body := leaf}
    evalPureModule 1 (freshenModule ⟨[d],0⟩) [.scalar 99] = none ∧
    evalPureExp 1 [] (freshenEnv d [(0,.scalar 42)]) [] (freshenDecl d).body = some (.scalar 42) := by
  dsimp only
  rw [freshenModule_evalPure_eq,freshenDecl_evalPure_eq]
  exact ⟨rfl,rfl⟩

/-- Multiple arms repeatedly shadow and restore entries of a large table. -/
private def stress (n : Nat) (sparse : Bool) : AnfFunDecl :=
  let key := fun i : Nat => if sparse then 1000000000 + i else i
  let leaf := AnfExp.ret (.var (key 0))
  let as := (List.range n).map fun i =>
    AnfAlt.mk i.toUInt16 false [key i]
      (.ifScalar (.var (key i)) (.letVal (key i) (.atom (.var (key i))) leaf) leaf)
  { name := "stress", params := (List.range n).map fun i => (key i,.owned)
    body := .cases (key 0) as (some leaf), nextFreshId := 0 }

#guard [false,true].all fun useSparse =>
  let out := freshenDecl (stress 256 useSparse)
  out.nextFreshId == 1536 && NoShadowDecl out

-- A sparse entry moves into the dense prefix as new binders fill the gap.
#guard
  let t : AlphaHygiene.Names := {}
  let t := ((t.write 40 2).write 30 4).write 45 6
  t.read 40 == 2 && t.read 31 == AlphaHygiene.external 31 && (t.write 40 8).read 40 == 8

-- Exercise both compiler entry points. The resident store compares the
-- actual post-borrow declarations on the next pass.
#guard
  let lower := fun (old : Frontend.LowerStore) =>
    Frontend.lowerUnits old (fun _ => true) Production.shadow [("shadow",0)] false Runtime.runtimeFuncs 256
  let (artifact,store) := lower {}
  let (again,warm) := lower store
  artifact.summaries.length == 1 && artifact.summaries.all NoShadowDecl &&
    again.summaries.all NoShadowDecl && warm.rcHits == 1 && warm.ssaHits == 1 &&
    (Frontend.Specialize.compileAnf Production.shadow).1.funcs.all NoShadowDecl

#print axioms freshenDecl_noShadow
#print axioms freshenDecl_evalPure_eq
#print axioms freshenDecl_evalPure_eq_of_arity
#print axioms freshenModule_evalPure_eq
#print axioms tooth_shadow
#print axioms repaired_evalRc
#print axioms shadow_sound
#print axioms tooth_freshened

end Sinter.Perceus.AlphaHygieneTest
