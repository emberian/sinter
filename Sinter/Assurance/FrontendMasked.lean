/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendData

/-! Production projections through mixed erased and live telescopes.
The target parameter position counts only live predecessors. The source
de Bruijn index counts all successors, including the erased ones. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Erasure
open Frontend Perceus Frontend.CicErasureSim

variable {env : KEnv} {entry : KName} {p rc : AnfModule} {l r ms : Mask}

private theorem live_length {α : Type} (wrap : α → BoundaryValue) {xs : List α}
    (len : ms.length = xs.length) : (liveArgs wrap ms xs).length = ms.count false := by
  induction ms generalizing xs with
  | nil => rfl
  | cons m ms ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases m <;> simp [liveArgs] at * <;> exact ih len

private theorem live_index {α : Type} (wrap : α → BoundaryValue) {xs : List α} {v : α}
    (len : (l ++ false :: r).length = xs.length)
    (read : xs.reverse[r.length]? = some v) :
    (liveArgs wrap (l ++ false :: r) xs)[l.count false]? = some (wrap v) := by
  have pos : r.length < xs.length := by simp at len; omega
  rw [List.getElem?_reverse pos,show xs.length - 1 - r.length = l.length by simp at len; omega] at read
  clear len pos
  induction l generalizing xs with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons x xs => cases read; rfl
  | cons z l ih =>
    cases xs with
    | nil => simp at read
    | cons x xs =>
      have got := ih (xs := xs) read
      cases z <;> simpa [liveArgs,List.count_cons] using got

private theorem actuals_live (ms : Mask) (xs : List CicVal) :
    runtimeArgs ms (actuals ms xs) = runtimeArgs ms xs := by
  induction ms generalizing xs with
  | nil => rfl
  | cons m ms ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases m
      · exact congrArg (List.cons (.core x)) (ih xs)
      · exact ih xs

private theorem actuals_size {xs : List CicVal} (len : ms.length = xs.length) :
    (actuals ms xs).length = ms.length := by
  induction ms generalizing xs with
  | nil => cases xs <;> rfl
  | cons m ms ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact congrArg Nat.succ (ih (Nat.succ.inj len))

/-- Invert an arbitrary successful source fuel through the complete
telescope. Zero binders extend the closure with the erased value. -/
private theorem project_apply {xs ρ : List CicVal} {v f : CicVal} {k n i : Nat}
    (len : ms.length = xs.length)
    (head : reduce n ρ (ms.foldr Term.lam (.var i)) = some f)
    (app : applyArgs k f xs = some v) :
    ((actuals ms xs).reverse ++ ρ)[i]? = some v := by
  induction ms generalizing n f ρ xs with
  | nil =>
    cases xs with
    | cons => contradiction
    | nil =>
      cases app
      cases n with
      | zero => contradiction
      | succ => exact head
  | cons z ms ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases n with
      | zero => contradiction
      | succ =>
        cases head
        rw [applyArgs] at app
        obtain ⟨g,h,tail⟩ := Option.bind_eq_some_iff.mp app
        simpa only [actuals,List.reverse_cons,List.append_assoc,List.singleton_append] using
          ih (Nat.succ.inj len) h tail

/-- Structural information about an entry, independent of input values,
source runs and target runs. A declaration may have any number of universes. -/
structure ProjectionBody (env : KEnv) (entry : KName) (l r : Mask) : Prop where
  kernel : ∀ us f, CicErasureSim.decode env (.const entry us) = .ok f →
    f = ⟨.delta ((l ++ false :: r).foldr Term.lam (.var r.length)),l ++ false :: r⟩
  math : ∀ ps ty body, env.findDecl? entry = some (.defn entry ps ty body none) →
    invokeMask env [] body = l ++ false :: r ∧
    peel (l ++ false :: r).length body = some (.bvar r.length)

theorem ProjectionBody.event (src : ProjectionBody env entry l r) {e : Event}
    (ev : CicSemantics env entry e) :
    e.args.length = (l ++ false :: r).count false ∧ e.args[l.count false]? = some e.reply := by
  cases ev with
  | @kernel fuel xs v us f dec len app =>
    obtain rfl := src.kernel _ _ dec
    unfold evalCicApp evalCic at app
    rw [dec] at app
    obtain ⟨g,head,tail⟩ := Option.bind_eq_some_iff.mp app
    cases fuel with
    | zero => contradiction
    | succ k =>
      have read := project_apply (ρ := []) (n := k) (i := r.length)
        (ms := l ++ false :: r) len head tail
      rw [List.append_nil] at read
      refine ⟨live_length BoundaryValue.core len,?_⟩
      change (runtimeArgs (l ++ false :: r) xs)[l.count false]? = some (.core v)
      rw [← actuals_live]
      exact live_index BoundaryValue.core (actuals_size len).symm read
  | @math ps ty body xs v decl call =>
    obtain ⟨mask,strip⟩ := src.math _ _ _ decl
    have len := call.mask_length []
    conv at len => lhs; rw [mask]
    obtain ⟨b,eq,run⟩ := invoke_body call
    rw [← len,strip] at eq
    cases eq
    cases run with
    | var got =>
      rw [List.append_nil] at got
      change (mathArgs env body xs).length = _ ∧ (mathArgs env body xs)[_]? = some v
      rw [mathArgs,← mathSlots_live (invokeMask env [] body) xs]
      generalize mathSlots (invokeMask env [] body) xs = ys at *
      rw [mask]
      exact ⟨live_length id len,live_index id len got⟩

private theorem selected {Γ : Names} {xs : List BoundaryValue} {i x : Nat} {v : BoundaryValue}
    (formal : Γ[i]? = some x) (actual : xs[i]? = some v) :
    (AnfAtom.var x,v) ∈ context Γ xs := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp formal
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp actual
  have bound : i < ((Γ.map AnfAtom.var).zip xs).length := by simp; omega
  apply List.mem_reverse.mpr
  simpa only [List.getElem_zip,List.getElem_map] using List.getElem_mem bound

/-- The entire conclusion of the erasure stage for a class of compiled
entries. The entry is the only reachable worker in the optimized table. -/
theorem ProjectionBody.production (src : ProjectionBody env entry l r)
    (compiled : compileKernelToAnf env entry = .ok (p,rc)) {d : AnfFunDecl} {x : Nat}
    (atEntry : p.funcs[p.entryFunc]? = some d) (only : ∀ w ∈ p.funcs, w = d)
    (arity : d.params.length = (l ++ false :: r).count false)
    (slot : (d.params.map Prod.fst)[l.count false]? = some x) (ret : d.body = .ret (.var x)) :
    PureScope p ∧ rc = perceusCompileModule p ∧
    ∀ e vs, CicSemantics env entry e → Arguments p.funcs e.args vs →
      ∃ v, Represents p.funcs e.reply v ∧ ∃ k, evalPureModule k p vs = some v := by
  obtain ⟨owned,nd⟩ := parameters compiled
  have unique := nd d (List.mem_of_getElem? atEntry)
  refine ⟨⟨(List.getElem?_eq_some_iff.mp atEntry).choose,fun w hw => ?_⟩,owned,?_⟩
  · refine ⟨hygienic compiled w hw,?_⟩
    rw [only w hw,ret]
    simpa [Syntax.body,Syntax.atom] using List.mem_of_getElem? slot
  intro e vs event args
  obtain ⟨len,index⟩ := src.event event
  have size := arity.trans len.symm
  obtain ⟨_,v,rep,read⟩ := argument_reads (ρ := []) args unique
    (by rw [List.length_map,size]) _ (selected slot index)
  refine ⟨v,rep,1,?_⟩
  rw [evalPureModule,atEntry]
  simp only [size,argument_length args,beq_self_eq_true,↓reduceIte,ret]
  exact read

namespace Production
open CicErasureSim.Examples
set_option maxRecDepth 32768
set_option maxHeartbeats 180000

private def pickType := piE nat (piE (.sort .zero) (piE nat nat))
private def pickBody := lam nat (lam (.sort .zero) (lam nat (.bvar 2)))
def pickEnv : KEnv := {decls := [.defn root [] pickType pickBody none]}

theorem pick_projection : ProjectionBody pickEnv root [] [true,false] := by
  constructor
  · intro us f dec
    cases us with
    | nil =>
      have ok : CicErasureSim.decode pickEnv (.const root []) =
          .ok ⟨.delta (.lam false (.lam true (.lam false (.var 2)))),[false,true,false]⟩ := rfl
      rw [ok] at dec
      cases dec
      rfl
    | cons u us =>
      have bad : CicErasureSim.decode pickEnv (.const root (u::us)) = .error .unsupported := rfl
      rw [bad] at dec
      contradiction
  · intro ps ty body decl
    have got : pickEnv.findDecl? root = some (.defn root [] pickType pickBody none) := rfl
    rw [got] at decl
    cases decl
    exact ⟨rfl,rfl⟩

private def main (E : KEnv) :=
  (output E).funcs[(output E).entryFunc]?.getD default

/-- Both branches, all accepted source fuels and all related arguments,
including opaque payloads in the live positions. -/
theorem pick_simulation :
    ConePure pickEnv root ∧
    ∃ p rc, compileKernelToAnf pickEnv root = .ok (p,rc) ∧
      PureScope p ∧ rc = perceusCompileModule p ∧
      ∀ e vs, CicSemantics pickEnv root e → Arguments p.funcs e.args vs →
        ∃ v, Represents p.funcs e.reply v ∧ ∃ k, evalPureModule k p vs = some v := by
  have compiled := (accept (E := pickEnv) (by decide +kernel)).2
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩,_,_,compiled,
    pick_projection.production (d := main pickEnv) (x := 0) compiled (by witness_refl)
      ?_ (by witness_refl) (by witness_refl) (by witness_refl)⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    trivial
  · have all : (output pickEnv).funcs = [main pickEnv] := by witness_refl
    intro w hw
    rw [all] at hw
    exact List.mem_singleton.mp hw

private def dependentType := piE nat (piE (.sort .zero) (piE (.bvar 0) (piE nat nat)))
private def dependentBody := lam nat (lam (.sort .zero) (lam (.bvar 0) (lam nat (.bvar 3))))
def dependentEnv : KEnv := {decls := [.defn root [] dependentType dependentBody none]}

/-- The type variable is erased in both telescopes. Only an inhabitant
of a proposition is erased. Check the index past an intervening live
binder as well as a proof of a fully applied predicate. -/
theorem dependent_masks :
    paramErasureMask dependentEnv dependentType = [false,true,true,false] ∧
    invokeMask dependentEnv [] dependentBody = [false,true,true,false] ∧
    paramErasureMask dependentEnv (piE (.sort (.succ .zero)) (piE (.bvar 0) nat)) =
      [true,false] ∧
    paramErasureMask dependentEnv
      (piE (piE nat (.sort .zero)) (piE nat (piE (.app (.bvar 1) (.bvar 0)) nat))) =
      [true,false,true] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem dependent_projection : ProjectionBody dependentEnv root [] [true,true,false] := by
  constructor
  · intro us f dec
    cases us with
    | nil =>
      have ok : CicErasureSim.decode dependentEnv (.const root []) =
          .ok ⟨.delta (.lam false (.lam true (.lam true (.lam false (.var 3))))),
            [false,true,true,false]⟩ := rfl
      rw [ok] at dec
      cases dec
      rfl
    | cons u us =>
      have bad : CicErasureSim.decode dependentEnv (.const root (u::us)) = .error .unsupported := rfl
      rw [bad] at dec
      contradiction
  · intro ps ty body decl
    have got : dependentEnv.findDecl? root =
        some (.defn root [] dependentType dependentBody none) := rfl
    rw [got] at decl
    cases decl
    exact ⟨dependent_masks.2.1,rfl⟩

theorem dependent_entry :
    ConePure dependentEnv root ∧ Accepted dependentEnv ∧
    (output dependentEnv).funcs[(output dependentEnv).entryFunc]? = some (main dependentEnv) ∧
    (main dependentEnv).params.length = 2 := by
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩,
    accept (by decide +kernel),by witness_refl,by witness_refl⟩
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  trivial

/-- The compiled entry projects the first live argument for every
represented input and both kinds of source event. -/
theorem dependent_simulation :
    ConePure dependentEnv root ∧
    ∃ p rc, compileKernelToAnf dependentEnv root = .ok (p,rc) ∧
      PureScope p ∧ rc = perceusCompileModule p ∧
      ∀ e vs, CicSemantics dependentEnv root e → Arguments p.funcs e.args vs →
        ∃ v, Represents p.funcs e.reply v ∧ ∃ k, evalPureModule k p vs = some v := by
  obtain ⟨cone,⟨_,compiled⟩,got,len⟩ := dependent_entry
  refine ⟨cone,_,_,compiled,dependent_projection.production (x := 0) compiled got
    ?_ len (by witness_refl) (by witness_refl)⟩
  have all : (output dependentEnv).funcs = [main dependentEnv] := by witness_refl
  intro w hw
  rw [all] at hw
  exact List.mem_singleton.mp hw

theorem dependent_slot (a b : Nat) :
    let ds := (output dependentEnv).funcs
    let vs := [PureVal.nat a,.nat b]
    CicSemantics dependentEnv root ⟨[.nat a,.nat b],.nat a⟩ ∧
    CicSemantics dependentEnv root ⟨[.core (.nat a),.core (.nat b)],.core (.nat a)⟩ ∧
    Arguments ds [.nat a,.nat b] vs ∧
    Arguments ds [.core (.nat a),.core (.nat b)] vs ∧
    evalPureModule 1 (output dependentEnv) vs = some (.nat a) := by
  intro ds vs
  let erased := BoundaryValue.core .erasedTypeOrProp
  let fn := (CicErasureSim.decode dependentEnv (.const root [])).toOption.getD ⟨.erased,[]⟩
  refine ⟨.math (ps := []) (ty := dependentType) (body := dependentBody)
      (xs := [.nat a,erased,erased,.nat b]) rfl
      (.bind (.bind (.bind (.bind (.done (.var rfl)))))),
    .kernel (fn := fn) (us := []) (fuel := 8)
      (xs := [.nat a,.erasedTypeOrProp,.erasedTypeOrProp,.nat b]) rfl rfl (by witness_refl),
    .cons (nat_rep ds a) (.cons (nat_rep ds b) .nil),
    .cons (.core (.nat a)) (.cons (.core (.nat b)) .nil),?_⟩
  witness_refl

end Production
end Sinter.Assurance.Erasure
