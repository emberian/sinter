/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendData
import Sinter.Assurance.OwnershipStage
import Sinter.Assurance.Pointwise

/-! Intrinsic UTF-8 at the production erasure boundary. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 600000
namespace Sinter.Assurance.Erasure.Production
open Frontend Perceus CicErasureSim

def strEnv (s : String) : KEnv :=
  {decls := [.defn root [] (.const (.mkSimple "String") []) (.lit (.strVal s)) none]}

def utf8Value (s : String) : PureVal :=
  .array (s.toUTF8.data.toList.map fun b => .scalar b.toUInt64)

theorem str_compiles (s : String) : ConePure (strEnv s) root ∧ Accepted (strEnv s) := by
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,?_,checkRules_sound rfl⟩,accept ?_⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    trivial
  · change [root].Nodup; simp
  · witness_refl

theorem str_run (s : String) (k : Nat) :
    evalPureModule (k+2) (output (strEnv s)) [] = some (utf8Value s) := by
  witness_refl

theorem str_sources (s : String) :
    CicSemantics (strEnv s) root ⟨[],.core (.string s)⟩ ∧
    CicSemantics (strEnv s) root ⟨[],.string s⟩ :=
  ⟨.kernel (fn := ⟨.delta (.string s),[]⟩) (xs := []) (fuel := 2) (us := []) rfl rfl rfl,
   .math (body := .lit (.strVal s)) (xs := []) (ty := .const (.mkSimple "String") [])
    (ps := []) rfl (.done (.str s))⟩

theorem str_event {s : String} {e : Event} (ev : CicSemantics (strEnv s) root e) :
    e = ⟨[],.core (.string s)⟩ ∨ e = ⟨[],.string s⟩ := by
  cases ev with
  | @kernel fuel xs v us fn dec len app =>
    have hd : CicErasureSim.decode (strEnv s) (.const root us) =
        .ok ⟨.delta (.string s),[]⟩ := by
      cases us with
      | nil => rfl
      | cons => contradiction
    rw [hd] at dec
    cases dec
    cases xs with
    | cons => contradiction
    | nil =>
      unfold evalCicApp evalCic at app
      rw [hd] at app
      obtain ⟨f,read,tail⟩ := Option.bind_eq_some_iff.mp app
      change some f = some v at tail
      cases tail
      have eq := reduce_unique (t := .delta (.string s)) (ρ := []) (k := fuel) (v := v)
        read (n := 2) (w := .string s) rfl
      cases eq
      exact .inl rfl
  | @math ps ty body xs v decl call =>
    have hd : (strEnv s).findDecl? root =
        some (.defn root [] (.const (.mkSimple "String") []) (.lit (.strVal s)) none) := rfl
    rw [hd] at decl
    cases decl
    cases call with
    | done eval => cases eval; exact .inr rfl

theorem str_realized (s : String) :
    let p := output (strEnv s)
    Realized (strEnv s) root p (perceusCompileModule p) := by
  intro p
  refine ⟨(str_compiles s).2.1.1,rfl,?_⟩
  intro e vs ev args
  rcases str_event ev with rfl|rfl
  · cases args; exact ⟨_,.core (.string s),2,str_run s 0⟩
  · cases args; exact ⟨_,.string s,2,str_run s 0⟩

private theorem ownLiteral {p : AnfModule} {s : String} (wf : PureScope p)
    (run : evalPureModule 2 p [] = some (utf8Value s))
    (code : p.funcs.map AnfFunDecl.body =
      [.letVal 0 (.runtimeCall (.literal s.toUTF8.data.toList) []) (.ret (.var 0))]) :
    ∃ r h, Owned (perceusCompileModule p) [] (utf8Value s) r h := by
  refine insert_owned wf ?_ run
  intro d hd
  have mem := List.mem_map_of_mem (f := AnfFunDecl.body) hd
  rw [code,List.mem_singleton] at mem
  right
  rw [mem]
  exact .bind (.bytes _) (.ret _)

theorem str_owned (s : String) :
    let p := output (strEnv s)
    ∃ r h, Owned (perceusCompileModule p) [] (utf8Value s) r h := by
  intro p
  exact ownLiteral (str_compiles s).2.1.1 (str_run s 0) (by witness_refl)

/-- The constructor encoding of the empty string cannot serve as the
intrinsic ABI. Even the outermost constructor forces a heap record. -/
theorem dense_obstruction :
    let v := CicVal.indCtor 0 0 [.indCtor 0 0 [.indCtor 0 1 [.indCtor 0 1 []]]]
    let p := output (strEnv "")
    ¬ ∃ w, Represents p.funcs (.core v) w ∧ ∃ k, evalPureModule k p [] = some w := by
  rintro v p ⟨w,rep,k,ev⟩
  cases rep with
  | core h =>
    unfold v at h
    cases h
    match k with
    | 0 => rw [show evalPureModule 0 p [] = none by witness_refl] at ev; cases ev
    | 1 => rw [show evalPureModule 1 p [] = none by witness_refl] at ev; cases ev
    | k+2 => rw [str_run] at ev; cases ev

end Sinter.Assurance.Erasure.Production
