/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipScope

/-! A single example that crosses each control boundary. The input
uses repeated binder numbers in disjoint arms. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

namespace Sinter.Assurance.OwnershipExample
open Sinter.Perceus Sinter.Perceus.Production Sinter.Perceus.RcSound

def takeSecond : AnfFunDecl :=
  {name := "second",params := [(0,.owned),(1,.borrowed)],body := .ret (.var 1)}

def route : AnfFunDecl :=
  {name := "route",params := [(0,.owned),(1,.borrowed),(2,.owned)]
   body := .jp 7 [3,4]
     (.letVal 5 (.projField 3 0)
       (.letVal 6 (.directCall 0 [.var 5,.var 5])
         (.cases 4 [
           .mk 0 false [7,8] (.letVal 9 (.ctorBox 2 [.var 8,.var 6]) (.tailCall 0 [.var 9,.var 0])),
           .mk 1 false [7] (.tailCall 0 [.var 7,.var 6])]
           (some (.ret (.var 1))))))
     (.jmp 7 [.var 0,.var 2])}

def source : AnfModule := ⟨[takeSecond,route],1⟩

theorem pair {os bs : Vars} {x y : Nat} (a : x ∈ os) (b : y ∈ os) :
    Accessible os bs [.var x,.var y] := by
  intro i hi
  simp [atomTouchesVar] at hi
  rcases hi with rfl | rfl <;> exact .inl (by assumption)

/-- The projection is consumed and borrowed in the same direct call.
On either boxed arm a borrowed tail argument keeps a local owner alive. -/
theorem structured : ∀ d ∈ (freshenModule source).funcs, Structured (freshenModule source).funcs d := by
  intro d hd
  change d ∈ [freshenDecl takeSecond,freshenDecl route] at hd
  rcases List.mem_cons.mp hd with rfl | h
  · apply Production.Control.ret
    change ∀ v, atomTouchesVar v (.var 2) = true → v ∈ ([0] : Vars) ∨ v ∈ ([2] : Vars)
    simp [atomTouchesVar]
  obtain rfl := List.mem_singleton.mp h
  have single : ∀ w ∈ (freshenModule source).funcs, w.signature.returns = none := by
    intro w hw
    change w ∈ [freshenDecl takeSecond,freshenDecl route] at hw
    rcases List.mem_cons.mp hw with rfl|hw
    · rfl
    obtain rfl := List.mem_singleton.mp hw
    rfl
  refine Ownership.Pattern.structured
    (own := fun v => v ∉ (formal (freshenDecl route).params).borrowed)
    ?_ (fun _ h => h) single rfl
  refine .join (.proj (by decide +kernel) (.call (.cases ?_ ?_ ?_))) (.jump ..)
  · intro t sc xs b m
    rcases List.mem_cons.mp m with m|m
    · cases m
      exact ⟨fun _ _ _ => ⟨by decide +kernel,rfl⟩,.rebuild (.spend rfl)⟩
    · cases List.mem_singleton.mp m
      exact ⟨fun _ _ _ => ⟨by decide +kernel,rfl⟩,.release (fun _ => rfl)⟩
  · intro t sc xs b m
    rcases List.mem_cons.mp m with m|m
    · cases m
      exact .bind (.ctor ..) (.tail ..)
    · cases List.mem_singleton.mp m
      exact .tail ..
  · intro b h
    cases h
    exact .ret _

/-- Arbitrary nested payloads. The reuse path returns the captured root,
the cancellation path returns the projected child and the default returns
the borrowed argument. -/
theorem three_paths (child fallback l r : PureVal) :
    let root := PureVal.ctor 3 [child]
    let run := fun arg v => ∃ w h, Owned (perceusCompileModule (freshenModule source))
      [root,fallback,arg] v w h
    run (.ctor 0 [l,r]) root ∧ run (.ctor 1 [l]) child ∧ run (.array [r]) fallback := by
  exact ⟨freshen_control_owned (k := 16) structured rfl,
         freshen_control_owned (k := 16) structured rfl,
         freshen_control_owned (k := 16) structured rfl⟩

/-- Two independent outgoing edges to the same borrowed projection. -/
def twice (i : Nat) : AnfModule :=
  ⟨[{name := "projectTwice",params := [(0,.borrowed)],
     body := .letVal 1 (.projField 0 i) (.letVal 2 (.mkArray [.var 1,.var 1]) (.ret (.var 2)))}],0⟩

theorem two_loans (i : Nat) (tag : UInt16) (fields : List PureVal) (v : PureVal)
    (field : fields[i]? = some v) :
    ∃ r h, Owned (perceusCompileModule (twice i)) [.ctor tag fields] (.array [v,v]) r h := by
  apply control_owned (k := 8)
  · intro d h
    obtain rfl := List.mem_singleton.mp h
    refine .project (.inr (by simp [formal])) (.consume (.array _) ?_ ?_ rfl (.ret ?_))
    · decide +kernel
    · intro j hj
      simp [rhsTouchesVar,atomTouchesVar] at hj
      subst j
      exact .inr (.inr ⟨by decide,by simp [formal]⟩)
    · intro j hj
      exact .inl (List.mem_cons.mpr (.inl (eq_of_beq hj)))
  · intro d h
    obtain rfl := List.mem_singleton.mp h
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      BitSet.contains_empty,BitSet.contains_insert]
  · change (match fields[i]? with
      | some u => some (PureVal.array [u,u])
      | none => none) = _
    rw [field]

local macro "#tooth " id:ident " : " t:term " := " prf:term : command =>
  `(theorem $id : $t := $prf)

/- An ordered comparison rejected two intact captures after the last
argument was consumed. A duplicated copy of one cannot replace the other. -/
#tooth tooth_capture_order :
    let j : Join := ⟨7,[2],[0,1],true⟩
    let args := [AnfAtom.var 3]
    let right : Ctx := {owned := [1,3,0]}
    let wrong : Ctx := {owned := [1,3,1]}
    (right.takeAll args).any (fun d => decide (d.owned = j.cap)) = false ∧
    checkJump right [j] 7 args = true ∧ checkJump wrong [j] 7 args = false := by
  decide +kernel

end Sinter.Assurance.OwnershipExample
