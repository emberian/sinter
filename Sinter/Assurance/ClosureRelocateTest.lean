/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ClosureExports
import Sinter.Assurance.ClosureLinkTest

/-! Compile a callback factory and a higher-order consumer independently.
Link the escaped callback with the consumer, then move the composite
closure again. Both original public entries occupy local slot zero. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ClosureLink.Separate
open Frontend Perceus CicErasureSim Perceus.Relocate

def factory : AnfFunDecl :=
  {name := "factory",params := [(0,.owned)],body := finish (.mkPap 1 2 [.var 0])}

def factoryProgram (op : NatArith) :=
  (Frontend.Specialize.compileAnf ⟨[factory,Iterate.arithmetic op],0⟩).1

def clientProgram := (Frontend.Specialize.compileAnf ⟨[Iterate.higher],0⟩).1

def provider (op : NatArith) := (factoryProgram op).funcs
def client := clientProgram.funcs

private def shape (ds : Table) (k : Nat) :=
  ds[k]?.map fun d => (d.params.map Prod.fst,d.body)

private def mk (k : Nat) : AnfExp :=
  .letVal 2 (.mkPap k 2 [.var 0]) (.ret (.var 2))

private def arith (op : NatArith) : AnfExp :=
  .letVal 4 (.runtimeCall (.numeric op.numOp) [.var 0,.var 2]) (.ret (.var 4))

private def check (ds : Table) (k : Nat) (ps : List Nat) (e : AnfExp) :=
  ds[k]?.any fun d => d.params.map Prod.fst == ps && (UnitLower.sameDecl d {d with body := e}).isSome

private theorem checked {ds : Table} {k : Nat} {ps : List Nat} {e : AnfExp}
    (h : check ds k ps e = true) : shape ds k = some (ps,e) := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists] at h
  obtain ⟨d,atK,params,⟨eq⟩,_⟩ := h
  exact Option.map_eq_some_iff.mpr ⟨d,atK,Prod.ext params (congrArg AnfFunDecl.body eq)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000 in
private theorem provider_shape (op : NatArith) :
    shape (provider op) 0 = some ([0],mk 1) ∧
    shape (provider op) 1 = some ([0,2],arith op) ∧ (provider op).length = 2 := by
  cases op <;> exact ⟨checked (by decide +kernel),checked (by decide +kernel),by decide +kernel⟩

set_option maxRecDepth 32768 in
private theorem client_shape :
    shape client 0 = some ([0,2],twiceCode 0 2 4 6) ∧ client.length = 1 :=
  ⟨checked (by decide +kernel),by decide +kernel⟩

private theorem worker {ds : Table} {k : Nat} {ps : List Nat} {e : AnfExp}
    {A B : Rel} {b : Term} {ρ : List CicVal} {vs : List PureVal}
    (form : shape ds k = some (ps,e)) (len : ps.length = vs.length + 1)
    (body : ∀ {x q}, A ds x q →
      Body B ds (x :: ρ) b (PureEnv.bindMany [] ps (vs ++ [q])) e) :
    Arrow A B ds (.closure false b ρ) (.pap k ps.length vs) := by
  obtain ⟨d,atK,eq⟩ := Option.map_eq_some_iff.mp form
  obtain ⟨params,code⟩ := Prod.mk.inj eq
  have ar : d.params.length = ps.length := by simpa using congrArg List.length params
  rw [← ar]
  refine Arrow.worker atK (ar.trans len) ?_
  rw [params,code]
  exact body

private theorem moved {ds os : Table} {σ : Nat → Nat} {k : Nat} {ps : List Nat} {e : AnfExp}
    (h : Placement σ ds os) (form : shape ds k = some (ps,e)) :
    shape os (σ k) = some (ps,edit σ e) := by
  obtain ⟨d,atK,eq⟩ := Option.map_eq_some_iff.mp form
  obtain ⟨params,code⟩ := Prod.mk.inj eq
  simp [shape,h.linked _ _ atK,params,code]

def make (op : NatArith) : CicVal := .closure false (.lam false (.natPrim op)) []

private theorem provider_generic {ds : Table} (op : NatArith)
    (factoryCode : shape ds 0 = some ([0],mk 1))
    (arithCode : shape ds 1 = some ([0,2],arith op)) :
    Export (Arrow Observed (Endo Observed)) ds (make op) (.pap 0 1 []) := by
  intro σ os h
  rw [move,List.map_nil]
  refine worker (moved h factoryCode) rfl ?_
  intro a p arg
  have callback : Endo Observed os (.closure false (.natPrim op) [a]) (.pap (σ 1) 2 [p]) := by
    refine worker (moved h arithCode) rfl ?_
    intro x q input n y ev
    cases n with
    | zero => contradiction
    | succ =>
      cases a <;> cases x <;> simp [reduce] at ev
      cases ev
      rw [arg.nat,input.nat]
      refine ⟨_,2,?_,.reference (.nat _)⟩
      simp [arith,edit,rhs,evalPureExp,evalPureRhs,evalPureAtom,evalPureAtoms,
        PureEnv.bindMany,PureEnv.lookup?,PureEnv.bind,RuntimeOp.numeric_arithmetic,compute]
  have makeClosure := Emits.lam (env := [(0,p)]) (caps := [.var 0]) (dst := 2) rfl callback
  simp only [mk,edit,rhs]
  exact makeClosure.ret

theorem provider_export (op : NatArith) :
    Export (Arrow Observed (Endo Observed)) (provider op) (make op) (.pap 0 1 []) :=
  provider_generic op (provider_shape op).1 (provider_shape op).2.1

theorem client_export (A : Rel) (ρ : List CicVal) :
    Export (Endo (Endo A)) client (twice ρ) (.pap 0 2 []) := by
  obtain ⟨d,atK,eq⟩ := Option.map_eq_some_iff.mp client_shape.1
  obtain ⟨params,code⟩ := Prod.mk.inj eq
  exact Export.twice A ρ atK params code (by decide) (by decide)

private theorem unpinned (op : NatArith) : ∀ d ∈ provider op, pins d.body = [] := by
  intro d hd
  obtain ⟨f,atF⟩ := List.mem_iff_getElem?.mp hd
  have lt := (List.getElem?_eq_some_iff.mp atF).choose
  obtain ⟨first,second,len⟩ := provider_shape op
  rw [len] at lt
  have casesF : f = 0 ∨ f = 1 := by omega
  rcases casesF with rfl|rfl
  · rw [shape,atF,Option.map_some] at first
    rw [(Prod.mk.inj (Option.some.inj first)).2]
    simp [mk,pins,pinned]
  · rw [shape,atF,Option.map_some] at second
    rw [(Prod.mk.inj (Option.some.inj second)).2]
    simp [arith,pins,pinned]

def linked (op : NatArith) := install client (provider op)

def captured (op : NatArith) (a : Nat) : CicVal := .closure false (.natPrim op) [.nat a]

def paired (op : NatArith) (a : Nat) (ρ : List CicVal) : CicVal :=
  .closure false twiceBody (captured op a :: ρ)

/-- Calling the factory before linking and moving its result yields
exactly the value obtained by calling its relocated entry. The client
takes this external callback and returns a fresh composite export. -/
theorem combine (op : NatArith) (a : Nat) (ρ : List CicVal) :
    ∃ q n, evalPureApply n (provider op) (.pap 0 1 []) [.nat a] = some q ∧
      evalPureApply n (linked op) (.pap 1 1 []) [.nat a] = some (move (1 + ·) q) ∧
      ∃ r i, evalPureApply i (linked op) (.pap 0 2 []) [move (1 + ·) q] = some r ∧
        Export (Endo Observed) (linked op) (paired op a ρ) r := by
  obtain ⟨q,n,run,out⟩ := (provider_export op).apply (Export.nat _ a)
    (fuel := 1) (v := captured op a) rfl
  have place : Placement (1 + ·) (provider op) (linked op) := by
    simpa only [client_shape.2,linked] using Placement.right client (provider op) (unpinned op)
  have run' := place.apply run
  rw [move,List.map_nil,List.map_singleton,move_nat] at run'
  refine ⟨q,n,run,run',?_⟩
  exact ((client_export Observed ρ).left (provider op)).apply (out.place place) (fuel := 1) rfl

/-- The final composite can move again, including its private captures.
Its actual returned PAP works at every natural argument in every placement
and after another ABI-preserving optimization there. -/
theorem reusable {op : NatArith} {a : Nat} {ρ : List CicVal} {p : PureVal}
    (out : Export (Endo Observed) (linked op) (paired op a ρ) p) (x : Nat) :
    ∃ n, ∀ {σ os}, Placement σ (linked op) os →
      evalPureApply n os (move σ p) [.nat x] =
        some (.nat (op.compute a (op.compute a x))) ∧
      ∀ l, ∃ j, evalPureApply j (Perceus.Specialize.simplify ⟨os,0⟩ l).funcs
        (move σ p) [.nat x] = some (.nat (op.compute a (op.compute a x))) := by
  obtain ⟨y,n,run,rel⟩ := out.apply (Export.nat _ x)
    (fuel := 4) (v := .nat (op.compute a (op.compute a x))) rfl
  rw [rel.here.nat] at run
  refine ⟨n,?_⟩
  intro σ os place
  have step := place.apply run
  rw [List.map_singleton,move_nat,move_nat] at step
  exact ⟨step,fun l => ((simplify_agreement ⟨os,0⟩ l).calls _ _ _).mp ⟨n,step⟩⟩

private theorem saturated {ds : Table} {k n : Nat} {xs : List PureVal} {r : PureVal}
    (ev : evalPureApply n ds (.pap k xs.length []) xs = some r) :
    evalPureModule (n-1) ⟨ds,k⟩ xs = some r := by
  cases n with
  | zero => contradiction
  | succ n =>
    change CallArity.A _ _ _ _ = _ at ev
    rw [CallArity.aFull _ _ _ _ _ (by simp),CallArity.later,CallArity.seqR] at ev
    obtain ⟨y,run,eq⟩ := Option.bind_eq_some_iff.mp ev
    simp only [List.nil_append,List.take_length] at run
    simp [CallArity.now] at eq
    subst y
    exact run

set_option maxRecDepth 32768 in
private theorem entries (op : NatArith) :
    (factoryProgram op).entryFunc = 0 ∧ clientProgram.entryFunc = 0 := by
  cases op <;> decide +kernel

/-- The slot numbers agree with both compiled public entries. Running
the provider through the module ABI gives the same closure used in the
subsequent client call, up to relocation of its worker slot. -/
theorem public_entries (op : NatArith) (a : Nat) :
    ∃ q n, evalPureModule n (factoryProgram op) [.nat a] = some q ∧
      evalPureModule n ⟨linked op,client.length + (factoryProgram op).entryFunc⟩ [.nat a] =
        some (move (client.length + ·) q) ∧
      ∃ r i, evalPureApply i (linked op) (.pap clientProgram.entryFunc 2 [])
        [move (client.length + ·) q] = some r ∧
        Export (Endo Observed) (linked op) (paired op a []) r := by
  obtain ⟨q,n,run,_,rest⟩ := combine op a []
  have call := saturated (xs := [.nat a]) run
  have again := (Placement.right client (provider op) (unpinned op)).entry call
  rw [List.map_singleton,move_nat] at again
  have pack (m : AnfModule) : (⟨m.funcs,m.entryFunc⟩ : AnfModule) = m := by cases m; rfl
  have src := pack (factoryProgram op)
  rw [(entries op).1] at src
  rw [provider,src] at call
  refine ⟨q,n-1,call,?_,?_⟩
  · rw [(entries op).1]; exact again
  · rw [(entries op).2,client_shape.2]; exact rest

private theorem free (op : NatArith) : ∀ d ∈ linked op, pins d.body = [] := by
  intro d hd
  rcases List.mem_append.mp hd with fromClient | fromProvider
  · obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp fromClient
    have lt := (List.getElem?_eq_some_iff.mp atI).choose
    obtain ⟨code,len⟩ := client_shape
    rw [len] at lt
    obtain rfl : i = 0 := by omega
    rw [shape,atI,Option.map_some] at code
    rw [(Prod.mk.inj (Option.some.inj code)).2]
    simp [twiceCode,pins,pinned]
  · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp fromProvider
    exact (pins_edit _ _).trans (unpinned op d mem)

/-- A single application budget suffices for arbitrary future neighbors,
even if other workers are inserted before the two components. -/
theorem nested (op : NatArith) (a x : Nat) :
    ∃ q r i j n, evalPureApply i (provider op) (.pap 0 1 []) [.nat a] = some q ∧
      evalPureApply j (linked op) (.pap 0 2 []) [move (1 + ·) q] = some r ∧
      ∀ pre post : Table, evalPureApply n (install pre (linked op) ++ post)
        (move (pre.length + ·) r) [.nat x] = some (.nat (op.compute a (op.compute a x))) := by
  obtain ⟨q,i,produce,_,r,j,consume,out⟩ := combine op a []
  obtain ⟨n,run⟩ := reusable out x
  refine ⟨q,r,i,j,n,produce,consume,?_⟩
  intro pre post
  exact (run ((Placement.right pre _ (free op)).trans (Placement.append _ post))).1

private theorem stale {ds : Table} (atK : shape ds 1 = some ([0],mk 1)) (a x : Nat) :
    evalPureApply 3 ds (.pap 1 1 []) [.nat a] = some (.pap 1 2 [.nat a]) ∧
    ∀ n, evalPureApply n ds (.pap 1 2 [.nat a]) [.nat x] = none := by
  obtain ⟨d,get,eq⟩ := Option.map_eq_some_iff.mp atK
  obtain ⟨params,code⟩ := Prod.mk.inj eq
  have len : d.params.length = 1 := by simpa using congrArg List.length params
  constructor
  · simp [evalPureApply,get,len,params,code,mk,evalPureExp,evalPureRhs,
      evalPureAtoms,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?]
  · intro n
    cases n <;> simp [evalPureApply,get,len]

/-- A literal append neglects the factory's internal `mkPap` edge.
It successfully returns a PAP pointing to itself, which fails on every
application budget because it names a unary worker instead of a binary one. -/
theorem stale_target (op : NatArith) (a x : Nat) :
    let ds := client ++ provider op
    evalPureApply 3 ds (.pap 1 1 []) [.nat a] = some (.pap 1 2 [.nat a]) ∧
      ∀ n, evalPureApply n ds (.pap 1 2 [.nat a]) [.nat x] = none := by
  apply stale
  rw [shape,List.getElem?_append_right (by simp [client_shape.2]),client_shape.2]
  exact (provider_shape op).1

end Sinter.Assurance.ClosureLink.Separate
