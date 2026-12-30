/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.DataRules
import Sinter.Assurance.PrimitiveRules

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance
open Frontend Perceus

def succRule (a : AnfAtom) (d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us x n,
      s.term = call (.mkStr2 "Nat" "succ") us [x] ∧ CicEval s.env s.scope x (.nat n) ∧
      s.value = .nat (n+1) ∧ evalPureAtom s.regs a = some (natural n) ∧ Continue s d k) where
  code := .letVal d (.runtimeCall (.numeric .add) [a,.scalar 1]) k
  simulation := by
    rintro s ⟨us,x,n,e,src,res,read,tail⟩
    constructor
    · rw [e,res]; exact .prim (.keep src .nil) (.succ n)
    · unfold Continue at tail
      rw [res,encode] at tail
      exact .bind (.num (atoms₂ read rfl) (.plus n 1)) tail

def utf8Rule (a : AnfAtom) :
    VerifiedLoweringRule (fun s => ∃ us x cs,
      s.term = call (.mkStr2 "String" "toUTF8") us [x] ∧ CicEval s.env s.scope x (.chars cs) ∧
      s.value = .array ((String.ofList cs).toUTF8.data.toList.map fun b => .bits 8 b.toBitVec) ∧
      evalPureAtom s.regs a = some (encode s.closures (.chars cs)) ∧
      s.out = .done (encode s.closures s.value)) where
  code := .ret a
  simulation := by
    rintro s ⟨us,x,cs,e,src,v,read,out⟩
    constructor
    · rw [e,v]; exact .prim (.keep src .nil) (.utf8 cs)
    · rw [out,v]
      apply Runs.ret
      rw [read]
      simp [encode,List.map_map,Function.comp_def]
      <;> rfl

def appendRule (a b : AnfAtom) (d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us x y cs ds,
      s.term = call (.mkStr2 "String" "append") us [x,y] ∧
      CicEval s.env s.scope x (.chars cs) ∧ CicEval s.env s.scope y (.chars ds) ∧
      s.value = .chars (cs ++ ds) ∧
      evalPureAtom s.regs a = some (encode s.closures (.chars cs)) ∧
      evalPureAtom s.regs b = some (encode s.closures (.chars ds)) ∧ Continue s d k) where
  code := .letVal d (.runtimeCall (.bytes .append) [a,b]) k
  simulation := by
    rintro s ⟨us,x,y,cs,ds,e,left,right,v,u,w,tail⟩
    constructor
    · rw [e,v]; exact .prim (.keep left (.keep right .nil)) (.append cs ds)
    · rw [encode] at u w
      refine .bind (.append u w) ?_
      unfold Continue at tail
      simpa only [v,encode,String.toUTF8_eq_toByteArray,String.toByteArray_ofList,List.utf8Encode_append,ByteArray.toList_data_append,
        List.map_append] using tail

theorem atoms_words (ρ : PureEnv) (xs : List UInt64) :
    evalPureAtoms ρ (xs.map AnfAtom.scalar) = some (xs.map PureVal.scalar) := by
  induction xs <;> simp_all [evalPureAtoms,evalPureAtom]

def wideBitsRule (w n d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us x y, 64 < w ∧
      s.term = call (.mkStr2 "BitVec" "ofNat") us [x,y] ∧
      CicEval s.env s.scope x (.nat w) ∧ CicEval s.env s.scope y (.nat n) ∧
      s.value = .bits w (BitVec.ofNat w n) ∧ Continue s d k) where
  code := .letVal d (.ctorBox 0 ((bitWords w (n % 2^w)).map AnfAtom.scalar)) k
  simulation := by
    rintro s ⟨us,x,y,wide,e,left,right,v,tail⟩
    constructor
    · rw [e,v]; exact .prim (.keep left (.keep right .nil)) (.bitVec w n)
    · refine .bind (.pure ?_) tail
      simp [evalPureRhs,atoms_words,v,encode,Nat.not_le_of_lt wide,BitVec.toNat_ofNat]

inductive FixedOp where
  | add | sub | mul

def FixedOp.alu : FixedOp → AnfPrimOp
  | .add => .add
  | .sub => .sub64
  | .mul => .mul

def FixedOp.op {w : Nat} (f : FixedOp) (x y : BitVec w) : BitVec w :=
  match f with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y

def FixedOp.name : FixedOp → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"

def mask (w : Nat) := (2^w - 1 : Nat).toUInt64

theorem mask_mod (w : Nat) (le : w ≤ 64) (x : UInt64) :
    (x &&& mask w).toNat = x.toNat % 2^w := by
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have eq : (mask w).toNat = 2^w-1 := Nat.mod_eq_of_lt (by change 2^w-1 < 2^64; omega)
  rw [UInt64.toNat_and,eq,Nat.and_two_pow_sub_one_eq_mod]

theorem fixed_correct {w : Nat} (le : w ≤ 64) (f : FixedOp) (x y : BitVec w) :
    evalAnfPrim f.alu x.toNat.toUInt64 y.toNat.toUInt64 &&& mask w =
      (f.op x y).toNat.toUInt64 := by
  have fit (a : BitVec w) : a.toNat.toUInt64.toNat = a.toNat :=
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le)
  have dvd : 2^w ∣ (2^64 : Nat) := Nat.pow_dvd_pow 2 le
  apply UInt64.toNat_inj.mp
  rw [mask_mod w le,fit]
  cases f with
  | add => rw [FixedOp.alu,evalAnfPrim,UInt64.toNat_add,fit,fit,Nat.mod_mod_of_dvd _ dvd,
      FixedOp.op,BitVec.toNat_add]
  | mul => rw [FixedOp.alu,evalAnfPrim,UInt64.toNat_mul,fit,fit,Nat.mod_mod_of_dvd _ dvd,
      FixedOp.op,BitVec.toNat_mul]
  | sub =>
    rw [FixedOp.alu,evalAnfPrim,UInt64.toNat_sub,fit,fit,Nat.mod_mod_of_dvd _ dvd,
        FixedOp.op,BitVec.toNat_sub]
    have upper := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have ly := y.isLt
    have eq : 2^64-y.toNat+x.toNat = (2^64-2^w) + (2^w-y.toNat+x.toNat) := by omega
    have mult : 2^w ∣ (2^64-2^w : Nat) := Nat.dvd_sub dvd (Nat.dvd_refl _)
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd mult,Nat.zero_add,Nat.mod_mod]

def fixedRule (w : Nat) (f : FixedOp) (a b : AnfAtom) (tmp d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us width l r, ∃ x y : BitVec w, w ≤ 64 ∧
      s.term = call (.mkStr2 "BitVec" f.name) us [width,l,r] ∧
      CicEval s.env s.scope width (.nat w) ∧
      CicEval s.env s.scope l (.bits w x) ∧ CicEval s.env s.scope r (.bits w y) ∧
      evalPureAtom s.regs a = some (.scalar x.toNat.toUInt64) ∧
      evalPureAtom s.regs b = some (.scalar y.toNat.toUInt64) ∧ s.value = .bits w (f.op x y) ∧
      Runs ((s.regs.bind tmp (.scalar (evalAnfPrim f.alu x.toNat.toUInt64 y.toNat.toUInt64))).bind d
        (encode s.closures s.value)) k s.out) where
  code := .letVal tmp (.prim f.alu a b) (.letVal d (.prim .bitAnd (.var tmp) (.scalar (mask w))) k)
  simulation := by
    rintro s ⟨us,width,l,r,x,y,le,e,hw,hx,hy,ax,ay,v,tail⟩
    constructor
    · rw [e,v]
      refine .prim (.keep hw (.keep hx (.keep hy .nil))) ?_
      cases f
      · exact .bitAdd w x y
      · exact .bitSub w x y
      · exact .bitMul w x y
    · refine .bind (binary (atoms₂ ax ay) f.alu) (.bind (.pure ?_) tail)
      simp only [evalPureRhs,evalPureAtom,lookup_bind,v,encode,le,↓reduceIte]
      exact congrArg (fun n => some (PureVal.scalar n)) (fixed_correct le f x y)

def narrowMask (w : Nat) : AnfPrimOp :=
  if w == 8 then .mask8 else if w == 16 then .mask16 else .mask32

def Narrow (ty : String) (w : Nat) := (ty,w) ∈ [("UInt8",8),("UInt16",16),("UInt32",32)]

theorem narrow_mask {ty : String} {w : Nat} (h : Narrow ty w) (x : UInt64) :
    w ≤ 64 ∧ evalAnfPrim (narrowMask w) x 0 = x &&& mask w := by
  simp [Narrow] at h
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨by decide,rfl⟩

theorem narrow_args {ty : String} {w : Nat} (h : Narrow ty w) (op : String) (n : Nat) :
    primMask (.mkStr2 ty op) n = List.replicate n false := by
  simp [Narrow] at h
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

def narrowRule (w : Nat) (f : FixedOp) (a b : AnfAtom) (tmp d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ ty us l r, ∃ x y : BitVec w, Narrow ty w ∧
      s.term = call (.mkStr2 ty f.name) us [l,r] ∧
      CicEval s.env s.scope l (.bits w x) ∧ CicEval s.env s.scope r (.bits w y) ∧
      evalPureAtom s.regs a = some (.scalar x.toNat.toUInt64) ∧
      evalPureAtom s.regs b = some (.scalar y.toNat.toUInt64) ∧ s.value = .bits w (f.op x y) ∧
      Runs ((s.regs.bind tmp (.scalar (evalAnfPrim f.alu x.toNat.toUInt64 y.toNat.toUInt64))).bind d
        (encode s.closures s.value)) k s.out) where
  code := .letVal tmp (.prim f.alu a b) (.letVal d (.prim (narrowMask w) (.var tmp) (.scalar 0)) k)
  simulation := by
    rintro s ⟨ty,us,l,r,x,y,width,e,hx,hy,ax,ay,v,tail⟩
    constructor
    · rw [e,v]
      refine .prim (vs := [.bits w x,.bits w y]) ?_ ?_
      · rw [narrow_args width]; exact .keep hx (.keep hy .nil)
      cases f
      · exact .narrowAdd width x y
      · exact .narrowSub width x y
      · exact .narrowMul width x y
    · obtain ⟨le,cut⟩ := narrow_mask width (evalAnfPrim f.alu x.toNat.toUInt64 y.toNat.toUInt64)
      refine .bind (binary (atoms₂ ax ay) f.alu) (.bind (.pure ?_) tail)
      simp only [evalPureRhs,evalPureAtom,lookup_bind,v,encode,le,↓reduceIte,cut,fixed_correct le]

def narrowOfNatRule (w : Nat) (a : AnfAtom) (tmp d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ ty us x n, Narrow ty w ∧
      s.term = call (.mkStr2 ty "ofNat") us [x] ∧ CicEval s.env s.scope x (.nat n) ∧
      evalPureAtom s.regs a = some (natural n) ∧ s.value = .bits w (BitVec.ofNat w n) ∧
      Runs ((s.regs.bind tmp (.scalar n.toUInt64)).bind d (encode s.closures s.value)) k s.out) where
  code := .letVal tmp (.runtimeCall (.numeric .low) [a]) <|
    .letVal d (.prim (narrowMask w) (.var tmp) (.scalar 0)) k
  simulation := by
    rintro s ⟨ty,us,x,n,width,e,hx,ax,v,tail⟩
    constructor
    · rw [e,v]; refine .prim ?_ (.narrow width n)
      rw [narrow_args width]; exact .keep hx .nil
    · obtain ⟨le,cut⟩ := narrow_mask width n.toUInt64
      refine .bind (.num (vs := [natural n]) (by simp [evalPureAtoms,ax]) (.low n))
        (.bind (.pure ?_) tail)
      have m : n.toUInt64 &&& mask w = (BitVec.ofNat w n).toNat.toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [mask_mod _ le,show (BitVec.ofNat w n).toNat.toUInt64.toNat =
            (BitVec.ofNat w n).toNat from Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le)]
        exact Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 le)
      simp only [evalPureRhs,evalPureAtom,lookup_bind,v,encode,le,↓reduceIte,cut,m]

end Sinter.Assurance
