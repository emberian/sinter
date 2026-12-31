/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendClosure
import Sinter.Assurance.OpenCalls

/-! Invoking a projected field after production closure conversion. The
field comes from the actual worker table and the physical word comes from
the installed heap. An owned call still needs its two input tickets. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.OpenArrow
open Sinter.Perceus hiding ValRel
open Sinter.Frontend.CicErasureSim hiding Frame Inputs
open Sinter.Ir Sinter.Ir.Slab
open Sinter.Cert.LogicalRelation

/-- The client need not provide a relation for the projected PAP or guess
a physical address. Reading the appropriate field supplies both. The
credit threshold depends only on the successful pure computation. -/
theorem callField {C : Language} {w q : PureVal} {v u : CicVal} {tag np vs b ρ fuel}
    {i : Nat} (obs : Observed C.pureCode (.indCtor tag np vs) w)
    (atV : vs[i]? = some (.closure false b ρ))
    (arg : Related C.pureCode v q) (ev : reduce fuel (v :: ρ) b = some u) :
    ∃ f g n, evalPureRhs 1 C.pureCode [(0,w)] (.projField 0 i) = some f ∧
      evalPureApply n C.pureCode f [q] = some g ∧ Observed C.pureCode u g ∧
      ∀ {k family a r W p x}, n ≤ k → depth g ≤ k →
      (∃ ts, C.ctors family tag = some ts ∧ ts[i]? = some (.arrow a r)) →
      HeapOK W → ValRel C (k+2) (.mu family) w p W → ValRel C k a q x W →
      ∃ y, baReadU64LE W.heap.bytes (p.toNat + 8*(i+1)) = y ∧
      ∀ {F : Frame}, F.Valid W →
        plus F.kept (plus (ticket (.arrow a r) y W) (ticket a x W)) = W.owners →
        ∃ U z, Dispatch C F W y x U z ∧ Settled C k r F U g z := by
  obtain ⟨ps,f,rfl,atF,funObs⟩ := obs.field atV
  obtain ⟨g,n,run,res,applyFn⟩ := invoke (C := C) (ClosureLink.ofObserved funObs) arg ev
  refine ⟨f,g,n,atF,run,res,?_⟩
  intro k family a r W p x cost limit layout ok record val
  obtain ⟨ts,sig,atT⟩ := layout
  obtain ⟨block,us,loc,_,sig',_,fs⟩ := unfold_mu record
  cases Option.some.inj (sig.symm.trans sig')
  obtain ⟨t,y,atField,atY,fn⟩ := getField fs atF
  cases Option.some.inj (atT.symm.trans atField)
  refine ⟨y,(ok.image _ _ loc (i+1) y atY).1,?_⟩
  intro F valid paid
  exact applyFn cost limit fn
    ⟨ok,valid,.cons (val_mono fn (future_refl _) (Nat.le_succ _)) (.cons val .nil),
      paid,fun _ => Nat.zero_le _⟩

open Erasure Erasure.Production

/-- Both lifted and named addition closures, with arbitrary natural operands.
The caller supplies the physical representation of the returned Option
and the argument. The first field is read from its actual heap bytes. -/
theorem capture (mode : Capture) (x y : Nat) (C : Language)
    (table : C.pureCode = (output mode.env).funcs) :
    let p := output mode.env
    ∃ w f k n rv heap,
      evalPureModule k p [.nat x] = some w ∧
      Owned (perceusCompileModule p) [.nat x] w rv heap ∧
      evalPureRhs 1 C.pureCode [(0,w)] (.projField 0 0) = some f ∧
      evalPureApply n C.pureCode f [.nat y] = some (.nat (x+y)) ∧
      ∀ {j family a r W ptr arg}, n ≤ j → depth (.nat (x+y)) ≤ j →
      C.ctors family 1 = some [.arrow a r] →
      HeapOK W → ValRel C (j+2) (.mu family) w ptr W → ValRel C j a (.nat y) arg W →
      ∃ fn, baReadU64LE W.heap.bytes (ptr.toNat + 8) = fn ∧
      ∀ {F : Frame}, F.Valid W →
        plus F.kept (plus (ticket (.arrow a r) fn W) (ticket a arg W)) = W.owners →
        ∃ U z, Dispatch C F W fn arg U z ∧ Settled C j r F U (.nat (x+y)) z := by
  intro p
  obtain ⟨w,result,k,run⟩ := mode.stages.1.2.2 _ _ (mode.source x) (.cons (.core (.nat x)) .nil)
  obtain ⟨rv,heap,own⟩ := mode.stages.2 run
  have obs : Observed C.pureCode (.indCtor 1 1 [.closure false Capture.addTerm [.nat x]]) w := by
    rw [table]
    cases result with
    | value h => cases h with | core r => exact .reference r
    | core h => exact h
  obtain ⟨f,g,n,read,call,same,exec⟩ := callField (i := 0) (fuel := 8)
    (u := .nat (x+y)) obs rfl (.nat y) rfl
  obtain rfl := same.nat
  refine ⟨w,f,k,n,rv,heap,run,own,read,call,?_⟩
  intro j family a r W ptr arg cost limit layout ok record val
  exact exec cost limit ⟨_,layout,rfl⟩ ok record val

end Sinter.Assurance.OpenArrow
