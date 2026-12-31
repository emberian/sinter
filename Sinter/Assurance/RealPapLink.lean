/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.RealPapArrow

/-! A callback returned across the production PAP ABI can be invoked by
a client without knowing its address or sharing its worker layout. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.RealPap
open Sinter.Perceus hiding ValRel
open Sinter.Frontend.CicErasureSim hiding Frame Inputs
open Sinter.Ir Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink
open OpenArrow

variable {C : Language}

def fn (second : Bool) (cap : UInt64) :=
  CicVal.closure false (.var (if second then 0 else 1)) [.scalar cap]

/-- No synthetic CIC reference worker is installed. The two optimized
projections meet the semantic interface directly. -/
theorem closure (A : ClosureLink.Rel) {second : Bool} (ins : InstalledAt C second) (cap : UInt64)
    (fixed : second = false → A C.pureCode (.scalar cap) (.scalar cap)) :
    ClosureLink.Endo A C.pureCode (fn second cap) (pap second cap) := by
  refine .pap ins.worker ?_ (by simp) ?_
  · cases second <;> rfl
  intro x q n v rel ev
  cases n with
  | zero => contradiction
  | succ =>
    cases second
    · cases ev; refine ⟨_,2,?_,fixed rfl⟩; rw [evalPureApply,ins.worker]; rfl
    · cases ev; refine ⟨_,2,?_,rel⟩; rw [evalPureApply,ins.worker]; rfl

abbrev unary := Ty.arrow .tagged63 .tagged63

variable {W : World} {F : Frame} {w z x cap extra : UInt64} {i j : Nat}

private theorem tagged_result {p : PureVal} {n : Nat}
    (src : Related C.pureCode (.scalar cap) p) (rel : ValRel C n .tagged63 p x W) :
    x = tagScalar cap := by
  cases src
  rw [ValRel] at rel
  obtain ⟨v,eq,_,answer⟩ := (rel _ (future_refl _)).1
  rw [PureVal.scalar.inj eq] at *
  exact answer

/-- The outer projection returns a callback. Its source behavior
determines a finite input credit before the world is chosen. The
callback's machine relation and ownership ticket are needed at entry.
The second dispatch starts on the returned pointer in the new world. -/
theorem invokeReturned {b ρ q fuel extra} (ins : InstalledAt C true)
    (sourceFn : ClosureLink.Endo Related C.pureCode (.closure false b ρ) q)
    (input : x.toNat < 2^63) (eval : reduce fuel (.scalar x :: ρ) b = some (.scalar cap)) :
    ∃ credit, ∀ {W F w z i}, HeapOK W → Frame.Valid F W →
      W.At w (block true extra i) → extra.toNat < 2^63 →
      plus F.kept (ticket unary z W) = W.owners →
      ValRel C credit unary q z W →
      ∃ U y V, Dispatch C F W w z U y ∧
        Dispatch C F U y (tagScalar x) V (tagScalar cap) ∧
        HeapOK V ∧ F.Valid V ∧ F.kept = V.owners := by
  have project := closure (ClosureLink.Endo Related) ins extra (by simp)
  obtain ⟨p,n,_,next,higher⟩ := invoke (C := C) (fuel := 1)
    (u := .closure false b ρ) project sourceFn rfl
  obtain ⟨g,m,_,same,call⟩ := invoke (C := C) next (.scalar x) eval
  let k := max m (depth g)
  let l := max (k+1) (max n (depth p))
  refine ⟨l,?_⟩
  intro W F w z i ok valid outer small paid typed
  have pre : Enter (ValRel C l) [(.arrow unary unary,.owned),(unary,.owned)]
      [pap true extra,q] [w,z] F W := by
    refine ⟨ok,valid,.cons (installedArrow ins outer small (by simp) _) (.cons typed .nil),
      ?_,fun _ => Nat.zero_le _⟩
    simp only [charge,List.zip_cons_cons,List.zip_nil_left,List.foldr_cons,List.foldr_nil,
      free ok outer,↓reduceIte]
    funext a
    simpa [plus,empty] using congrFun paid a
  obtain ⟨U,y,first,res⟩ := higher (by unfold l; omega) (by unfold l; omega)
    (installedArrow ins outer small (by simp) (l+1)) pre
  have args : Enter (ValRel C k) [(unary,.owned),(.tagged63,.owned)]
      [p,.scalar x] [y,tagScalar x] F U := by
    refine ⟨res.heap,res.valid,.cons (val_mono res.value (future_refl _) (by unfold l; omega))
      (.cons (tagged input) .nil),?_,fun _ => Nat.zero_le _⟩
    simp [charge,freeTagged res.heap]
    exact res.paid
  obtain ⟨V,r,second,post⟩ := call (Nat.le_max_left ..) (Nat.le_max_right ..)
    (val_mono res.value (future_refl _) (Nat.le_max_left ..)) args
  obtain rfl := tagged_result same post.value
  have balance := post.paid
  rw [freeTagged post.heap] at balance
  exact ⟨U,y,V,first,second,post.heap,post.valid,balance⟩

/-- Select different workers on the two successive calls. -/
theorem both (targets : ∀ s, InstalledAt C s) (ok : HeapOK W) (valid : F.Valid W) (kept : F.kept = W.owners)
    (outer : W.At w (block true extra i)) (inner : W.At z (block false cap j))
    (s : extra.toNat < 2^63) (t : cap.toNat < 2^63) (input : x.toNat < 2^63) :
    ∃ U y V, Dispatch C F W w z U y ∧
      Dispatch C F U y (tagScalar x) V (tagScalar cap) ∧
      HeapOK V ∧ F.Valid V ∧ F.kept = V.owners := by
  have paid : plus F.kept (ticket unary z W) = W.owners := by
    rw [free ok inner,kept]; rfl
  obtain ⟨k,call⟩ := invokeReturned (fuel := 1) (extra := extra) (cap := cap)
    (targets true) (closure Related (targets false) cap (fun _ => .scalar _)) input rfl
  exact call ok valid outer s paid (installedArrow (targets false) inner t (fun _ => rfl) k)


/-- All three evaluators on the actual application entry. The RC
interpreter encodes its input into a fresh local cell, consumed on
return. The external caller instead supplied a shared closure, whose
header and capture the SSA trace preserves. -/
theorem application {second : Bool}
    (ok : HeapOK W) (valid : F.Valid W) (kept : F.kept = W.owners)
    (loc : W.At w (block second cap i)) (s : cap.toNat < 2^63)
    (small : x.toNat < 2^63) (k : Nat) :
    let y := if second then x else cap
    evalPureModule 4 source [pap second cap,.scalar x] = some (.scalar y) ∧
    RcSound.evalRcModule 32 rc [pap second cap,.scalar x] =
      .ok (.scalar y,{cells := #[.free],freshAllocs := 1,freeCount := 1}) ∧
    (∃ snaps, evalModule 47 code [w,tagScalar x] W.views =
      some (.returned (tagScalar y) W.views snaps)) ∧
    ExpRel lang k .tagged63 F W 47 (evalPureModule 4 source [pap second cap,.scalar x])
      (start lang.machine code.entryFunc [w,tagScalar x] #[] W.views) := by
  intro y
  have pureRun : evalPureModule 4 source [pap second cap,.scalar x] = some (.scalar y) := by
    unfold y; cases second <;> rfl
  have result : (if second then tagScalar x else tagScalar cap) = tagScalar y := by
    unfold y; cases second <;> rfl
  have fits : y.toNat < 2^63 := by unfold y; split <;> assumption
  have paid : plus F.kept (ticket .tagged63 (tagScalar y) W) = W.owners := by
    rw [freeTagged ok,kept]; rfl
  obtain ⟨st,snaps,init,run,ev⟩ := caller ok valid loc (tagScalar x)
  rw [result] at run ev
  refine ⟨pureRun,?_,⟨snaps,ev⟩,?_⟩
  · unfold y; cases second <;> witness_refl
  · rw [pureRun]
    exact ⟨st,W,_,init,run,rfl,paid,return_tt (tagged fits) run.path⟩

end Sinter.Assurance.RealPap
