/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OpenArrow
import Sinter.Assurance.ClosureLink

/-! Composing source applications with the installed unary dispatcher. The
source proof determines a finite input index before any heap, program
argument words or machine instruction counts are chosen. Each result
pays for the next owned function argument. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.OpenArrow
open Sinter.Perceus hiding ValRel
open Sinter.Frontend.CicErasureSim hiding Frame Inputs
open Sinter.Ir Sinter.Ir.Slab
open Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink

variable {C : Language} {k : Nat} {t a r : Ty} {p q g : PureVal} {w x y : UInt64}
  {W U V : World} {F : Frame} {m : SinterModule} {v u : CicVal}
  {ps : List PureVal} {xs : List UInt64}

/-- The precise answer needed for substitution at the next boundary. -/
structure Settled (C : Language) (k : Nat) (t : Ty) (F : Frame) (U : World)
    (p : PureVal) (w : UInt64) : Prop where
  heap : HeapOK U
  valid : F.Valid U
  paid : plus F.kept (ticket t w U) = U.owners
  value : ValRel C k t p w U

private theorem returned {out fuel s}
    (trace : Trace C.machine F fuel s W U out)
    (post : Answer (ValRel C k) t F W U (some p) out)
    (limit : depth p ≤ k) :
    ∃ w snaps, out = some (.returned w U.views snaps) ∧ Settled C k t F U p w := by
  match out with
  | none | some (.next _) => contradiction
  | some (.returned w vs snaps) =>
    obtain ⟨rfl,paid,tt⟩ := post
    have path := trace.path.summary
    exact ⟨w,snaps,rfl,path.2.2.1,path.2.2.2.1,paid,exactResult limit tt⟩

def Dispatch (C : Language) (F : Frame) (W : World) (w x : UInt64)
    (U : World) (y : UInt64) :=
  ∃ s fuel snaps, start C.machine C.applySlot [w,x] #[] W.views = some s ∧
    Trace C.machine F fuel s W U (some (.returned y U.views snaps))

theorem Dispatch.path (d : Dispatch C F W w x U y) : Path F W U := by
  obtain ⟨_,_,_,_,h⟩ := d
  exact h.path

theorem Dispatch.eval (d : Dispatch C F W w x U y) :
    ∃ fuel snaps, C.machine.eval C.applySlot fuel [w,x] W.views =
      some (.returned y U.views snaps) := by
  obtain ⟨_,fuel,snaps,init,h⟩ := d
  refine ⟨fuel,snaps,?_⟩
  rw [eval_start,init]
  exact h.run

theorem Dispatch.closed (d : Dispatch C F W w x U y) (installed : C.machine = closedEnv m) :
    ∃ fuel snaps, evalModule fuel { m with entryFunc := C.applySlot } [w,x] W.views =
      some (.returned y U.views snaps) := by
  obtain ⟨fuel,snaps,h⟩ := d.eval
  exact ⟨fuel,snaps,by rw [← eval_closed,← installed]; exact h⟩

/-- One application accepts an arbitrary owned argument, including a
function with private captures. Only the pure execution is bounded by k. -/
theorem apply {n : Nat} (run : evalPureApply n C.pureCode p [q] = some g)
    (cost : n ≤ k) (limit : depth g ≤ k)
    (fn : ValRel C (k+1) (.arrow a r) p w W)
    (args : Enter (ValRel C k) [(.arrow a r,.owned),(a,.owned)] [p,q] [w,x] F W) :
    ∃ U y, Dispatch C F W w x U y ∧ Settled C k r F U g y := by
  obtain ⟨fuel,s,U,out,init,trace,post⟩ := apply_complete fn (future_refl _) args n cost
  rw [run] at post
  obtain ⟨y,snaps,rfl,answer⟩ := returned trace post limit
  exact ⟨U,y,⟨s,fuel,snaps,init,trace⟩,answer⟩

/-- The argument and result may use arbitrary semantic interfaces,
including higher-order callbacks with optimized workers. -/
theorem invoke {A B : ClosureLink.Rel} {b ρ fuel}
    (obs : ClosureLink.Arrow A B C.pureCode (.closure false b ρ) p)
    (arg : A C.pureCode v q) (ev : reduce fuel (v :: ρ) b = some u) :
    ∃ g n, evalPureApply n C.pureCode p [q] = some g ∧ B C.pureCode u g ∧
      ∀ {k a r F W w x}, n ≤ k → depth g ≤ k →
      ValRel C (k+1) (.arrow a r) p w W →
      Enter (ValRel C k) [(.arrow a r,.owned),(a,.owned)] [p,q] [w,x] F W →
      ∃ U y, Dispatch C F W w x U y ∧ Settled C k r F U g y := by
  obtain ⟨g,n,run,rel⟩ := obs.apply arg ev
  exact ⟨g,n,run,rel,fun cost limit fn args => apply run cost limit fn args⟩

private theorem appendPath (h : Path F W U) (g : Path F U V) : Path F W V := by
  induction h with
  | stop => exact g
  | more s _ ih => exact .more s (ih g)

/-- Reusable actuals cost no local token and remain related across
the caller's protected paths. This includes raw words and shared PAPs.
Each PAP *result* may be local, with its token consumed on the next call. -/
inductive Inputs (C : Language) (F : Frame) (W : World) :
    Ty → List PureVal → List UInt64 → Ty → Prop where
  | nil {t : Ty} : Inputs C F W t [] [] t
  | cons {a r t : Ty} {p : PureVal} {x : UInt64} {ps : List PureVal} {xs : List UInt64} :
      (∀ V, Path F W V → ticket a x V = empty ∧ ∀ k, ValRel C k a p x V) →
      Inputs C F W r ps xs t → Inputs C F W (.arrow a r) (p :: ps) (x :: xs) t

theorem Inputs.word (tail : Inputs C F W r ps xs t) (x : UInt64) :
    Inputs C F W (.arrow .word64 r) (.scalar x :: ps) (x :: xs) t :=
  .cons (fun _ _ => ⟨by simp [ticket,Ty.raw],fun _ => (word_iff ..).mpr rfl⟩) tail

theorem Inputs.after (args : Inputs C F W r ps xs t) (path : Path F W U) :
    Inputs C F U r ps xs t := by
  induction args with
  | nil => exact .nil
  | cons h _ ih => exact .cons (fun V g => h V (appendPath path g)) ih

inductive Dispatches (C : Language) (F : Frame) :
    World → UInt64 → List UInt64 → World → UInt64 → Prop where
  | nil {W : World} {w : UInt64} : HeapOK W → F.Valid W → Dispatches C F W w [] W w
  | cons {W : World} {w x : UInt64} {U : World} {y : UInt64} {xs : List UInt64} {V : World} {z : UInt64} : Dispatch C F W w x U y →
      Dispatches C F U y xs V z → Dispatches C F W w (x :: xs) V z

theorem Dispatches.path (h : Dispatches C F W w xs U y) : Path F W U := by
  induction h with
  | nil ok valid => exact .stop _ ok valid
  | cons d _ ih => exact appendPath d.path ih

/-- The bound is chosen from the pure trace, independently of all machine
worlds and their fuel costs. We reserve enough credit for both the next
call and the result's distinguishing continuation. -/
theorem calls (src : Observed.Calls C.pureCode p ps g) (credit : Nat) :
    ∃ need, ∀ {W w F r xs t}, Settled C need r F W p w → Inputs C F W r ps xs t →
      ∃ U y, Dispatches C F W w xs U y ∧ Settled C credit t F U g y := by
  induction src with
  | nil =>
    refine ⟨credit,?_⟩
    intro W w F r xs t fn args
    cases args
    exact ⟨W,w,.nil fn.heap fn.valid,fn⟩
  | @cons f q g ps h n run _ ih =>
    obtain ⟨need,next⟩ := ih
    let j := max need (max n (depth g))
    refine ⟨j+1,?_⟩
    intro W w F r xs t fn args
    cases args with
    | @cons a r _ _ x _ xs arg tail =>
      obtain ⟨free,val⟩ := arg W (.stop W fn.heap fn.valid)
      have entry : Enter (ValRel C j) [(.arrow a r,.owned),(a,.owned)] [f,q] [w,x] F W := by
        refine ⟨fn.heap,fn.valid,.cons (val_mono fn.value (future_refl _) (by omega))
          (.cons (val j) .nil),?_,fun _ => Nat.zero_le _⟩
        simp [charge,free]
        exact fn.paid
      obtain ⟨U,y,dispatch,res⟩ := apply run (by unfold j; omega) (by unfold j; omega) fn.value entry
      have ready : Settled C need r F U g y :=
        {res with value := val_mono res.value (future_refl _) (by unfold j; omega)}
      obtain ⟨V,z,rest,answer⟩ := next ready (tail.after dispatch.path)
      exact ⟨V,z,.cons dispatch rest,answer⟩

theorem live (obs : Observed C.pureCode v p) (src : Observed.Live C.pureCode v ps u)
    (credit : Nat) :
    ∃ g need, Observed.Calls C.pureCode p ps g ∧ Observed C.pureCode u g ∧
      ∀ {W w F r xs t}, Settled C need r F W p w → Inputs C F W r ps xs t →
      ∃ U y, Dispatches C F W w xs U y ∧ Settled C credit t F U g y := by
  obtain ⟨g,steps,answer⟩ := obs.calls src
  obtain ⟨need,run⟩ := calls steps credit
  exact ⟨g,need,steps,answer,run⟩


/-- A linked export returns a function. The link proof handles mutually
recursive imports. No dispatcher behavior needs to be assumed by the
client, and each application starts with its predecessor's final views. -/
theorem linked {s : BoundarySig} {fuel : Nat} {vs : List PureVal}
    (link : Linked C m s) (installed : C.machine = closedEnv m)
    (exported : s.source fuel vs = some p)
    (obs : Observed C.pureCode v p) (src : Observed.Live C.pureCode v ps u)
    (credit : Nat) :
    ∃ g need, Observed.Calls C.pureCode p ps g ∧ Observed C.pureCode u g ∧
      ∀ {W F words xs t}, Enter (ValRel C (need + fuel)) s.params vs words F W →
      Inputs C F W s.result ps xs t →
      ∃ w U snaps V y,
        evalModule fuel { m with entryFunc := s.abi.slot } words W.views =
          some (.returned w U.views snaps) ∧
        Path F W U ∧ Dispatches C F U w xs V y ∧ Settled C credit t F V g y := by
  obtain ⟨g,n,steps,answer,run⟩ := live obs src credit
  let j := max n (depth p)
  refine ⟨g,j,steps,answer,?_⟩
  intro W F words xs t args rest
  obtain ⟨_,U,out,_,trace,ev,post,_⟩ := link.execution fuel j vs words F W args
  rw [exported] at post
  rw [← installed] at trace
  obtain ⟨w,snaps,rfl,res⟩ := returned trace post (by unfold j; omega)
  have ready : Settled C n s.result F U p w :=
    {res with value := val_mono res.value (future_refl _) (by unfold j; omega)}
  obtain ⟨V,y,ds,fin⟩ := run ready (rest.after trace.path)
  exact ⟨w,U,snaps,V,y,ev,trace.path,ds,fin⟩

theorem getField {ts ws} {i : Nat} (fs : VectorRel (ValRel C k) W ts ps ws)
    (atP : ps[i]? = some p) :
    ∃ t y, ts[i]? = some t ∧ ws[i]? = some y ∧ ValRel C k t p y W := by
  induction fs generalizing i with
  | nil => simp at atP
  | cons hd _ ih =>
    cases i with
    | zero => cases atP; exact ⟨_,_,rfl,rfl,hd⟩
    | succ i => exact ih atP

/-- Project an observed field from a recursive value. Reading the heap
does not by itself grant the extra local root needed to consume the field. -/
theorem field {tag np i f vs}
    (obs : Observed C.pureCode (.indCtor tag np vs) p)
    (atV : vs[i]? = some v)
    (ok : HeapOK W) (rel : ValRel C (k+1) (.mu f) p w W) :
    ∃ ts t q y, C.ctors f tag = some ts ∧ ts[i]? = some t ∧
      baReadU64LE W.heap.bytes (w.toNat + 8*(i+1)) = y ∧
      Observed C.pureCode v q ∧ ValRel C k t q y W := by
  obtain ⟨_,q,rfl,atQ,child⟩ := obs.field atV
  obtain ⟨b,ts,loc,_,ctors,_,fs⟩ := unfold_mu rel
  obtain ⟨t,y,atT,atY,h⟩ := getField fs atQ
  exact ⟨ts,t,q,y,ctors,atT,(ok.image _ _ loc (i+1) y atY).1,child,h⟩

end Sinter.Assurance.OpenArrow
