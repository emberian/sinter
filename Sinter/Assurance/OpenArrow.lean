/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ClosureResult
import Sinter.Cert.OpenWorldLink

/-! A returned function can itself be called. To do this after linking, we need
the relation for the *same* PAP the source simulation returned. At a small
index, two distinct captured environments may be indistinguishable. At the
structural depth of the source result a distinguishing continuation recovers
the exact relation, even for functions stored in recursive data. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.OpenArrow
open Sinter.Perceus hiding ValRel
open Sinter.Frontend.CicErasureSim hiding Frame
open Sinter.Ir
open Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink

variable {C : Language} {k : Nat} {t : Ty} {p q : PureVal} {w : UInt64}
  {W U : World} {F : Sinter.Cert.LogicalRelation.Frame}

mutual
def depth : PureVal → Nat
  | .scalar _ => 1
  | .pap _ _ vs | .ctor _ vs | .array vs => fieldsDepth vs + 1
def fieldsDepth : List PureVal → Nat
  | [] => 0
  | v :: vs => max (depth v) (fieldsDepth vs)
end

private theorem sameTag {x y : UInt64} (hx : x.toNat < 2^63) (hy : y.toNat < 2^63)
    (eq : tagScalar x = tagScalar y) : x = y :=
  (untagScalar_tagScalar x hx).symm.trans
    ((congrArg untagScalar eq).trans (untagScalar_tagScalar y hy))

private theorem disjoint {x : UInt64} {b : Sinter.Cert.LogicalRelation.Block}
    (ok : HeapOK W) (a : W.At w b) (eq : w = tagScalar x) : False := by
  have align := (ok.bounds _ _ a).2.1
  have h := isTaggedScalar_tagScalar x
  rw [← eq, isTaggedScalar, beq_iff_eq] at h
  have h' := congrArg UInt64.toNat h
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2^1-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h'
  omega

private theorem metadata {f n l : Nat} (hf : f < 65536) (hn : n < 65536)
    (hl : l < n) :
    (packPapMeta f.toUInt64 n.toUInt64 l.toUInt64).toNat =
      l * 2^33 + (n * 2^17 + (f * 2 + 1)) := by
  simp only [packPapMeta, UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    show (1 : UInt64).toNat = 1 from rfl, show (17 : UInt64).toNat = 17 from rfl,
    show (33 : UInt64).toNat = 33 from rfl, Nat.shiftLeft_eq]
  simp only [Nat.mod_eq_of_lt (by omega : f < 2^64),
    Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega : l < 2^64),
    Nat.mod_eq_of_lt (by decide : 1 < 64), Nat.mod_eq_of_lt (by decide : 17 < 64),
    Nat.mod_eq_of_lt (by decide : 33 < 64), Nat.mod_eq_of_lt (by omega : f * 2^1 < 2^64),
    Nat.mod_eq_of_lt (by omega : n * 2^17 < 2^64), Nat.mod_eq_of_lt (by omega : l * 2^33 < 2^64)]
  rw [Nat.or_comm 1, ← Nat.shiftLeft_eq f, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^1),
    Nat.shiftLeft_eq, Nat.or_comm (f * 2^1 + 1), ← Nat.shiftLeft_eq n,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : f * 2^1 + 1 < 2^17), Nat.shiftLeft_eq,
    Nat.or_comm, ← Nat.shiftLeft_eq l, ← Nat.shiftLeft_add_eq_or_of_lt
      (by omega : n * 2^17 + (f * 2^1 + 1) < 2^33), Nat.shiftLeft_eq]

private theorem sameFields {ts xs ys ws}
    (ih : ∀ {t p q w}, depth p ≤ k →
      ValRel C k t p w W → ValRel C k t q w W → p = q)
    (limit : fieldsDepth xs ≤ k)
    (left : VectorRel (ValRel C k) W ts xs ws)
    (right : VectorRel (ValRel C k) W ts ys ws) : xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons hd _ tail =>
    rw [fieldsDepth, Nat.max_le] at limit
    cases right with
    | cons hd' tl' => rw [ih limit.1 hd hd', tail limit.2 tl']

private theorem sameData {i : Nat}
    (ih : ∀ {t p q w}, depth p ≤ k →
      ValRel C k t p w W → ValRel C k t q w W → p = q)
    (ok : HeapOK W) (limit : depth p ≤ k+1)
    (left : Data C (ValRel C k) i p w W)
    (right : Data C (ValRel C k) i q w W) : p = q := by
  cases p <;> cases q <;> simp only [Data] at left right <;> try contradiction
  · exact congrArg PureVal.scalar
      (sameTag (by have := left.1; omega) (by have := right.1; omega)
        (left.2.2.symm.trans right.2.2))
  · obtain ⟨_,_,loc,_⟩ := right
    exact (disjoint ok loc left.2.2).elim
  · obtain ⟨_,_,loc,_⟩ := left
    exact (disjoint ok loc right.2.2).elim
  · obtain ⟨b,ts,loc,tag,sig,_,fs⟩ := left
    obtain ⟨c,us,loc',tag',sig',_,gs⟩ := right
    have := ok.unique _ _ _ loc loc'
    subst c
    cases tag
    cases tag'
    cases Option.some.inj (sig.symm.trans sig')
    rw [depth] at limit
    exact congrArg _ (sameFields ih (Nat.le_of_succ_le_succ limit) fs gs)

private theorem sameClosure
    (ih : ∀ {t p q w}, depth p ≤ k →
      ValRel C k t p w W → ValRel C k t q w W → p = q)
    (ok : HeapOK W) (limit : depth p ≤ k+1)
    (left : Closure C (ValRel C k) p w W)
    (right : Closure C (ValRel C k) q w W) : p = q := by
  obtain ⟨f,n,xs,b,_,_,_,rfl,lx,hn,hf,loc,_,_,scan,fs,_⟩ := left
  obtain ⟨g,m,ys,c,_,_,_,rfl,ly,hm,hg,loc',_,_,scan',gs,_⟩ := right
  have := ok.unique _ _ _ loc loc'
  subst c
  obtain ⟨encoded,rfl⟩ := List.cons.inj (scan.symm.trans scan')
  have eq := congrArg UInt64.toNat encoded
  rw [metadata hf hn lx, metadata hg hm ly] at eq
  have : f = g := by omega
  subst g
  have : n = m := by omega
  subst m
  rw [depth] at limit
  exact congrArg _ (sameFields ih (Nat.le_of_succ_le_succ limit) fs gs)

/-- One side's finite depth suffices, irrespective of cycles in the world. -/
theorem unique (ok : HeapOK W) (limit : depth p ≤ k)
    (left : ValRel C k t p w W) (right : ValRel C k t q w W) : p = q := by
  induction k generalizing t p q w with
  | zero => cases p <;> simp [depth] at limit
  | succ k ih =>
    rw [ValRel] at left right
    have l := ((left W (future_refl W)).2 k (Nat.lt_succ_self _)).1
    have r := ((right W (future_refl W)).2 k (Nat.lt_succ_self _)).1
    cases t with
    | word64 | f64 => exact Eq.trans l (Eq.symm r)
    | tagged63 =>
      obtain ⟨x,rfl,hx,ex⟩ := l
      obtain ⟨y,rfl,hy,ey⟩ := r
      exact congrArg PureVal.scalar (sameTag hx hy (ex.symm.trans ey))
    | box =>
      obtain ⟨x,b,rfl,loc,_,_,raw⟩ := l
      obtain ⟨y,c,rfl,loc',_,_,raw'⟩ := r
      have := ok.unique _ _ _ loc loc'
      subst c
      exact congrArg PureVal.scalar (List.cons.inj (raw.symm.trans raw')).1
    | mu => exact sameData ih ok limit l r
    | arrow => exact sameClosure ih ok limit l r

theorem exactResult (limit : depth p ≤ k)
    (post : TT (ValRel C k) t F W U p w) : ValRel C k t p w U := by
  apply (post (fun q => p = q) (fun V y => ValRel C k t p y V) ?_).mp rfl
  intro V path q y rel
  exact ⟨fun eq => eq.symm ▸ rel, fun h => unique path.summary.2.2.1 limit h rel⟩

end Sinter.Assurance.OpenArrow
