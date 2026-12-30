/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.AnfRules
import Sinter.Perceus.TmcAndLayout

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance
open Frontend Perceus

def ArraySite (x : Nat) (s : Site) (a : KExpr) (vs : List Value) :=
  CicEval s.env s.scope a (.array vs) ∧
  s.regs.lookup? x = some (.array (vs.map (encode s.closures))) ∧ vs.length < 2^62

def Continue (s : Site) (d : Nat) (k : AnfExp) :=
  Runs (s.regs.bind d (encode s.closures s.value)) k s.out

def sizeRule (x d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us ty a vs,
      s.term = call (.mkStr2 "Array" "size") us [ty,a] ∧ ArraySite x s a vs ∧
      s.value = .nat vs.length ∧ Continue s d k) where
  code := .letVal d (.arrayLen x) k
  simulation := by
    rintro s ⟨us,ty,a,vs,e,⟨arr,load,small⟩,v,tail⟩
    constructor
    · rw [e,v]; exact .prim (.erase ty (.keep arr .nil)) (.size vs)
    · refine .bind (.pure ?_) tail
      simp [evalPureRhs,load,v,encode,natural,Sinter.Runtime.BigNat.limit,small]

def getRule (x : Nat) (idx : AnfAtom) (fallback : Option UInt64) (d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us ty a i, ∃ vs : List Value, ∃ n : Nat,
      s.term = call (.mkStr2 "Array" "get") us [ty,a,i] ∧ ArraySite x s a vs ∧
      CicEval s.env s.scope i (.nat n) ∧ evalPureAtom s.regs idx = some (natural n) ∧
      vs[n]? = some s.value ∧ Continue s d k) where
  code := .letVal d (.arrayGet x idx fallback) k
  simulation := by
    rintro s ⟨us,ty,a,i,vs,n,e,⟨arr,load,small⟩,index,read,atI,tail⟩
    constructor
    · rw [e]; exact .prim (.erase ty (.keep arr (.keep index .nil))) (.get atI)
    · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atI
      have hn : natural n = .scalar n.toUInt64 := ite_eq_left (by unfold Sinter.Runtime.BigNat.limit; omega)
      have hw : n.toUInt64.toNat = n := Nat.mod_eq_of_lt (by change n < 2^64; omega)
      refine .bind (.pure ?_) tail
      simp [evalPureRhs,load,read,hn,hw,atI]

def setRule (x : Nat) (idx y : AnfAtom) (d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us ty a i b proof, ∃ vs : List Value, ∃ n : Nat, ∃ v,
      s.term = call (.mkStr2 "Array" "set") us [ty,a,i,b,proof] ∧ ArraySite x s a vs ∧
      CicEval s.env s.scope i (.nat n) ∧ evalPureAtom s.regs idx = some (natural n) ∧
      CicEval s.env s.scope b v ∧ evalPureAtom s.regs y = some (encode s.closures v) ∧
      n < vs.length ∧ s.value = .array (vs.set n v) ∧ Continue s d k) where
  code := .letVal d (.arraySetCow x idx y) k
  simulation := by
    rintro s ⟨us,ty,a,i,b,proof,vs,n,v,e,⟨arr,load,small⟩,index,read,val,readV,lt,res,tail⟩
    constructor
    · rw [e,res]
      exact .prim (.erase ty (.keep arr (.keep index (.keep val (.erase proof .nil))))) (.set lt)
    · have hn : natural n = .scalar n.toUInt64 := ite_eq_left (by unfold Sinter.Runtime.BigNat.limit; omega)
      have hw : n.toUInt64.toNat = n := Nat.mod_eq_of_lt (by change n < 2^64; omega)
      refine .bind (.pure ?_) tail
      simp [evalPureRhs,load,read,hn,hw,readV,lt,res,encode,List.map_set]

def pushRule (x : Nat) (y : AnfAtom) (d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us ty a b vs v,
      s.term = call (.mkStr2 "Array" "push") us [ty,a,b] ∧ ArraySite x s a vs ∧
      CicEval s.env s.scope b v ∧ evalPureAtom s.regs y = some (encode s.closures v) ∧
      s.value = .array (vs ++ [v]) ∧ Continue s d k) where
  code := .letVal d (.arrayPushCow x y) k
  simulation := by
    rintro s ⟨us,ty,a,b,vs,v,e,⟨arr,load,_⟩,val,read,res,tail⟩
    constructor
    · rw [e,res]; exact .prim (.erase ty (.keep arr (.keep val .nil))) (.push vs v)
    · refine .bind (.pure ?_) tail
      simp [evalPureRhs,load,read,res,encode]

def natLiteralRule (n d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => s.term = .lit (.natVal n) ∧
      s.value = .nat n ∧ Continue s d k) where
  code := .letVal d (.runtimeCall (.natLiteral n) []) k
  simulation := by
    rintro s ⟨e,v,tail⟩
    unfold Continue at tail
    rw [v,encode] at tail
    refine ⟨?_,.bind (.literal n) tail⟩
    rw [e,v]; exact .nat n

def literalRule (str : String) (d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => s.term = .lit (.strVal str) ∧
      s.value = .chars str.toList ∧ Continue s d k) where
  code := .letVal d (.runtimeCall (.literal str.toUTF8.data.toList) []) k
  simulation := by
    rintro s ⟨e,v,tail⟩
    constructor
    · rw [e,v]; exact .string str
    · refine .bind (.pure ?_) tail
      rw [v,encode,String.ofList_toList]; rfl

/-- The allocator expects the two field classes in physical order. -/
def packRule (cv : KCtorVal) (mask : List Bool) (xs : List AnfAtom) (d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ us, ∃ ps fs : List KExpr, ∃ vs,
      s.term = call cv.name us (ps ++ fs) ∧ s.value = .ctor cv.name cv.cidx vs ∧
      s.env.findCtor? cv.name = some cv ∧ ps.length = cv.numParams ∧ fs.length = cv.numFields ∧
      CicArgs s.env s.scope ((ctorErasureMask s.env [] cv.type).drop cv.numParams) fs vs ∧
      mask = s.closures.raw cv.name ∧ mask.length = cv.numFields ∧ mask ≠ [] ∧
      cv.cidx < 65536 ∧ evalPureAtoms s.regs (orderFields mask xs) =
        some (orderFields mask (vs.map (encode s.closures))) ∧ Continue s d k) where
  code := .letVal d (.ctorBox cv.cidx.toUInt16 (orderFields mask xs)) k
  simulation := by
    rintro s ⟨us,ps,fs,vs,e,v,found,np,nf,args,raw,_,ne,_,read,tail⟩
    constructor
    · rw [e,v]; exact .ctor found np nf args
    · refine .bind (.pure ?_) tail
      have nonempty : (orderFields mask (vs.map (encode s.closures))).isEmpty = false := by
        have h := (permuteCtorFields_sound mask).1.length_eq
        simp only [List.length_range] at h
        simp [orderFields,List.isEmpty_iff,show permuteCtorFields mask ≠ [] from
          fun bad => ne (List.eq_nil_of_length_eq_zero (h.symm.trans (by rw [bad]; rfl)))]
      simp [evalPureRhs,read,v,encode,packed,← raw,nonempty]

def projRule (cv : KCtorVal) (x i slot d : Nat) (k : AnfExp) :
    VerifiedLoweringRule (fun s => ∃ a mask, ∃ vs : List Value,
      slot = physicalField mask i ∧ s.term = .proj cv.induct i a ∧ s.env.findCtor? cv.name = some cv ∧
      CicEval s.env s.scope a (.ctor cv.name cv.cidx vs) ∧ vs[i]? = some s.value ∧
      vs.length = mask.length ∧ s.regs.lookup? x =
        some (.ctor cv.cidx.toUInt16 (orderFields mask (vs.map (encode s.closures)))) ∧
      Continue s d k) where
  code := .letVal d (.projField x slot) k
  simulation := by
    rintro s ⟨a,mask,vs,rfl,e,found,major,atI,len,load,tail⟩
    constructor
    · rw [e]; exact .proj found major atI
    · refine .bind (.pure ?_) tail
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atI
      have proj := orderFields_project mask (vs.map (encode s.closures))
        (by simpa using len) i (by simpa using lt)
      simp [evalPureRhs,load,proj,atI]


/-- Distinct earlier alternatives cannot capture a later constructor.
The selected arm may be anywhere in the list. -/
def altTag : AnfAlt → UInt16
  | .mk tag _ _ _ => tag

theorem selectArm (before after : List AnfAlt) (tag : UInt16)
    (vars : List Nat) (fields : List PureVal) (body : AnfExp)
    (distinct : ∀ a ∈ before, altTag a ≠ tag) (arity : vars.length = fields.length) :
    findMatchingPureAlt (packed tag.toNat fields)
      (before ++ .mk tag fields.isEmpty vars body :: after) = some (vars,fields,body) := by
  have tagEq : tag.toNat.toUInt16 = tag := by simp
  have scalarEq : tag.toNat.toUInt64 = tag.toUInt64 := by simp
  induction before with
  | nil =>
    cases fields with
    | nil =>
      simp at arity
      simp [packed,arity,findMatchingPureAlt,scalarEq]
    | cons =>
      simp [packed,findMatchingPureAlt,tagEq,arity]
  | cons a as ih =>
    cases a with
    | mk t sc xs e =>
      have ne : t ≠ tag := distinct (.mk t sc xs e) (by simp)
      have diff : tag.toUInt64 ≠ t.toUInt64 := by
        intro eq
        have h := congrArg UInt64.toUInt16 eq
        simp at h
        exact ne h.symm
      specialize ih (fun a ha => distinct _ (by simp [ha]))
      cases sc <;> cases fields <;>
        simp [packed,findMatchingPureAlt,scalarEq,tagEq,diff,Ne.symm ne] at ih ⊢ <;> exact ih

def SwitchSite (x : Nat) (alts : List AnfAlt) (s : Site) :=
  ∃ rv us pre indices cv r major fs extra before after vars body,
    Iota s.env rv us pre indices cv r ∧
    s.term = call rv.name us (pre ++ indices ++ major :: extra) ∧
    CicEval s.env s.scope major (.ctor cv.name cv.cidx fs) ∧ fs.length = cv.numFields ∧
    CicEval s.env s.scope (iotaRhs rv us pre cv r major extra) s.value ∧
    cv.cidx < 65536 ∧
    s.regs.lookup? x = some (encode s.closures (.ctor cv.name cv.cidx fs)) ∧
    let fields := orderFields (s.closures.raw cv.name) (fs.map (encode s.closures))
    alts = before ++ AnfAlt.mk cv.cidx.toUInt16 fields.isEmpty vars body :: after ∧
    (∀ a ∈ before, altTag a ≠ cv.cidx.toUInt16) ∧ vars.length = fields.length ∧
    Runs (s.regs.bindMany vars fields) body s.out

def switchRule (x : Nat) (alts : List AnfAlt) :
    VerifiedLoweringRule (SwitchSite x alts) where
  code := .cases x alts none
  simulation := by
    rintro s ⟨rv,us,pre,indices,cv,r,major,fs,extra,before,after,vars,body,
      rule,e,scrut,count,minor,range,load,arms,disjoint,arity,tail⟩
    constructor
    · rw [e]; exact .iota rule scrut count minor
    · rw [arms]
      refine .switch load ?_ tail
      rw [encode]
      have hit := selectArm before after _ vars _ body disjoint arity
      rwa [show cv.cidx.toUInt16.toNat = cv.cidx from Nat.mod_eq_of_lt range] at hit

def nullaryAtom (cv : KCtorVal) : AnfAtom := .scalar cv.cidx.toUInt64

def nullaryRule (cv : KCtorVal) :
    VerifiedLoweringRule (fun s => ∃ us, ∃ ps : List KExpr,
      s.term = call cv.name us ps ∧ s.value = .ctor cv.name cv.cidx [] ∧
      s.env.findCtor? cv.name = some cv ∧ ps.length = cv.numParams ∧ cv.numFields = 0 ∧
      (ctorErasureMask s.env [] cv.type).drop cv.numParams = [] ∧
      s.closures.raw cv.name = [] ∧ s.out = .done (encode s.closures s.value)) where
  code := .ret (nullaryAtom cv)
  simulation := by
    rintro s ⟨us,ps,e,v,found,np,nf,mask,empty,out⟩
    constructor
    · rw [e,v,← List.append_nil ps]
      exact .ctor found np nf.symm (by rw [mask]; exact .nil)
    · rw [out,v,encode,empty]; exact .ret rfl

end Sinter.Assurance
