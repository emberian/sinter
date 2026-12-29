/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.HeapAnfLower
import Sinter.Cert.HeapAnfLimits

set_option autoImplicit false
namespace Sinter.Cert.UpfrontGeneralAnfSim
open Sinter.Perceus Sinter.Perceus.CheckPerceusSim Sinter.Ir Trjitt.FastByteSlab

/-! Negative tests use valid executions where possible, so the failed
postcondition cannot be explained by a missing binding or lack of fuel. -/

def oversized : AnfModule :=
  ⟨[{ name := "fields256", params := [], body :=
    .letVal 0 (.ctorBox 7 (List.replicate 256 (.scalar 0))) (.ret (.var 0)) }],0⟩

def oversizedHeap : RcHeap :=
  { cells := #[.live 1 (.ctor 7 (List.replicate 256 (.scalar 0)))], freshAllocs := 1 }

set_option maxRecDepth 32768

/-- No input at all and no arithmetic. Capacity cannot repair this mismatch. -/
theorem tooth_closed_width :
    evalRcModule 4 oversized [] = .ok (.ptr 0,oversizedHeap) ∧
    (∀ b u R, ¬ HeapRel oversizedHeap b u R) ∧
    lowerVerifiedHeapAnf oversized = .error "scanned field count exceeds UInt8" := by
  refine ⟨fields256_run,?_,rfl⟩
  intro b u R
  exact tooth_header_width (a := 0) (n := 1) (t := 7)
    (fs := List.replicate 256 (.scalar 0)) rfl (.inl (by simp))

#trjitt_verify_axioms tooth_closed_width

theorem tooth_token_consumed :
    let m : AnfModule :=
      ⟨[{ name := "reuse", params := [(0,.owned)], body :=
        .reset 1 0 0 [] (.dropReuse 1 (.letVal 2 (.reuseCtor 1 7 []) (.ret (.var 2)))) }],0⟩
    evalRcModule 8 m [.ctor 6 []] = .error (.unboundReuseTok 1) ∧
    lowerVerifiedHeapAnf m = .error "missing reuse token" := by
  exact ⟨rfl,rfl⟩

#trjitt_verify_axioms tooth_token_consumed

theorem tooth_invalid_edges :
    lowerVerifiedHeapAnf ⟨[],0⟩ = .error "missing entry function" ∧
    lowerVerifiedHeapAnf ⟨[⟨"bad",[],.jmp 4 [],0,{}⟩],0⟩ = .error "unknown join" ∧
    lowerVerifiedHeapAnf ⟨[⟨"bad",[],.tailCall 1 [],0,{}⟩],0⟩ = .error "unknown callee" ∧
    lowerVerifiedHeapAnf ⟨[⟨"bad",[],.jp 1 [0] (.ret (.var 0)) (.jmp 1 []),0,{}⟩],0⟩ =
      .error "join arity mismatch" :=
  ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_invalid_edges

theorem tooth_alias :
    let h : RcHeap := { cells := #[.live 1 (.ctor 1 []),.reuseHole 0] }
    ∀ b u ρ, Image h b u ρ → ρ 0 ≠ ρ 1 := by
  intro h b u ρ im e
  exact (by decide : (0 : Nat) ≠ 1) (im.injective (by decide) (by decide) e)

#trjitt_verify_axioms tooth_alias

/-- Even a well-formed view admits masked aliases in the guard tail.
The logical payload limit is required independently of physical size. -/
theorem tooth_mask :
    let view : ArenaView := ⟨0,127,128,⟨Array.replicate 144 0⟩⟩
    view.wf = true ∧ 136 ≤ view.bytes.size ∧ view.maskedOff 128 0 = 0 ∧ ¬ Slab view 136 := by
  refine ⟨rfl,by decide,rfl,fun s => ?_⟩
  exact (by decide : ¬ (136 ≤ (128 : UInt64).toNat)) s.fits

#trjitt_verify_axioms tooth_mask

/-- Exact output is impossible even for this valid checked input pair,
independently of target well-formedness. -/
theorem tooth_candidate_abi (a : Array ArenaView) :
    ∃ s, lowerVerifiedHeapAnf (elabPerceusSafe distinguish) = .ok s ∧
      checkModuleWf s = true ∧ ¬ ScalarObservation (elabPerceusSafe distinguish) s a := by
  let s := ((lowerVerifiedHeapAnf (elabPerceusSafe distinguish)).toOption).getD default
  have compiled : lowerVerifiedHeapAnf (elabPerceusSafe distinguish) = .ok s := rfl
  refine ⟨s,compiled,?_,tooth_no_unrestricted_lowering s a⟩
  unfold s
  decide +kernel

#trjitt_verify_axioms tooth_candidate_abi

/-- Both literal operands fit the ABI. The *result* is stored in a
scanned field, without crossing any external argument boundary. -/
def boxCarry : AnfModule :=
  ⟨[{ name := "carry", params := [], body :=
    .letVal 0 (.prim .add (.scalar 0x7FFFFFFFFFFFFFFF) (.scalar 1)) (.letVal 1 (.ctorBox 3 [.var 0]) (.ret (.var 1))) }],0⟩

def carryHeap : RcHeap :=
  { cells := #[.live 1 (.ctor 3 [.scalar high])], freshAllocs := 1 }

/-- Empty input, one field and a positive, well-formed compiler output.
Even a bound on all *initial* scalar values cannot make the final field exact. -/
theorem tooth_closed_carry :
    compile boxCarry = some (elabPerceusSafe boxCarry) ∧
    evalPureModule 8 boxCarry [] = some (.ctor 3 [.scalar high]) ∧
    evalRcModule 8 (elabPerceusSafe boxCarry) [] = .ok (.ptr 0,carryHeap) ∧
    (∃ s, lowerVerifiedHeapAnf (elabPerceusSafe boxCarry) = .ok s ∧ checkModuleWf s = true) ∧
    (∀ b u R, ¬ HeapRel carryHeap b u R) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · let s := ((lowerVerifiedHeapAnf (elabPerceusSafe boxCarry)).toOption).getD default
    refine ⟨s,rfl,?_⟩
    unfold s
    decide +kernel
  · rintro b u R ⟨ρ,im,_⟩
    have f := (im.ctor (a := 0) (n := 1) (t := 3) (fs := [.scalar high]) rfl).2.2.2.2
    exact (by decide : ¬ high.toNat < 2^63) (f 0 (.scalar high) rfl).1

#trjitt_verify_axioms tooth_closed_carry

/-- One dup can cross the header limit without allocating any bytes. -/
theorem tooth_full_rc :
    let h : RcHeap := { cells := #[.live 4294967295 (.ctor 0 [])] }
    ∃ g, h.dupVal (.ptr 0) = .ok g ∧ ∀ b u R, ¬ HeapRel g b u R := by
  intro h
  refine ⟨h.setCell 0 (.live (2^32) (.ctor 0 [])),rfl,?_⟩
  intro b u R
  exact tooth_header_width (a := 0) (n := 2^32) (t := 0) (fs := []) rfl (.inr (by decide))

#trjitt_verify_axioms tooth_full_rc

end Sinter.Cert.UpfrontGeneralAnfSim
