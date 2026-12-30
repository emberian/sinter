/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.AnfRules
import Sinter.Core.IntrinsicTable
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance
open Frontend Perceus

/-- A local primitive certificate. Input and result types are fixed by each
registration. The continuation only receives the encoded source result. -/
structure PrimitiveRule {α : Type} (name : KName) (inputs : α → List Value)
    (result : α → Value) (args : List AnfAtom) where
  rhs : AnfRhs
  source : ∀ x, Prim name (inputs x) (result x)
  target : ∀ (c : Representation) (ρ : PureEnv) (x : α),
    evalPureAtoms ρ args = some ((inputs x).map (encode c)) → Rhs ρ rhs (encode c (result x))

def PrimSite {α : Type} (name : KName) (inputs : α → List Value)
    (result : α → Value) (args : List AnfAtom) (dst : Nat) (k : AnfExp) (s : Site) :=
  ∃ us, ∃ xs : List KExpr, ∃ x,
    s.term = call name us xs ∧ s.value = result x ∧
    CicArgs s.env s.scope (primMask name xs.length) xs (inputs x) ∧
    evalPureAtoms s.regs args = some ((inputs x).map (encode s.closures)) ∧
    Runs (s.regs.bind dst (encode s.closures s.value)) k s.out

def PrimitiveRule.lower {α : Type} {name : KName} {inputs : α → List Value}
    {result : α → Value} {args : List AnfAtom}
    (r : PrimitiveRule name inputs result args) (dst : Nat) (k : AnfExp) :
    VerifiedLoweringRule (PrimSite name inputs result args dst k) where
  code := .letVal dst r.rhs k
  simulation := by
    rintro s ⟨us,xs,x,e,v,h,read,tail⟩
    rw [v] at tail
    refine ⟨?_,.bind (r.target _ _ _ read) tail⟩
    rw [e,v]; exact .prim h (r.source x)

theorem binary {ρ : PureEnv} {a b : AnfAtom} {x y : UInt64}
    (h : evalPureAtoms ρ [a,b] = some [.scalar x,.scalar y]) (op : AnfPrimOp) :
    Rhs ρ (.prim op a b) (.scalar (evalAnfPrim op x y)) := by
  apply Rhs.pure
  cases ha : evalPureAtom ρ a <;> cases hb : evalPureAtom ρ b <;>
    simp [evalPureAtoms,ha,hb] at h
  obtain ⟨rfl,rfl⟩ := h
  simp [evalPureRhs,ha,hb]

namespace Rules

def natAdd (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "add")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x+y)) [a,b] where
  rhs := .runtimeCall (.numeric .add) [a,b]
  source p := .natAdd p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.plus p.1 p.2)

def natSub (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "sub")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x-y)) [a,b] where
  rhs := .runtimeCall (.numeric .sub) [a,b]
  source p := .natSub p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.minus p.1 p.2)

def natMul (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "mul")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x*y)) [a,b] where
  rhs := .runtimeCall (.numeric .mul) [a,b]
  source p := .natMul p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.times p.1 p.2)

def natDiv (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "div")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x/y)) [a,b] where
  rhs := .runtimeCall (.numeric .div) [a,b]
  source p := .natDiv p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.div p.1 p.2)

def natMod (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "mod")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x%y)) [a,b] where
  rhs := .runtimeCall (.numeric .mod) [a,b]
  source p := .natMod p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.mod p.1 p.2)

def natLand (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "land")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x &&& y)) [a,b] where
  rhs := .runtimeCall (.numeric .band) [a,b]
  source p := .natLand p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.band p.1 p.2)

def natLor (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "lor")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x ||| y)) [a,b] where
  rhs := .runtimeCall (.numeric .bor) [a,b]
  source p := .natLor p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.bor p.1 p.2)

def natXor (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "xor")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x ^^^ y)) [a,b] where
  rhs := .runtimeCall (.numeric .bxor) [a,b]
  source p := .natXor p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.bxor p.1 p.2)

def natShiftLeft (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "shiftLeft")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x <<< y)) [a,b] where
  rhs := .runtimeCall (.numeric .shl) [a,b]
  source p := .natShiftLeft p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.shl p.1 p.2)

def natShiftRight (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "shiftRight")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .nat (x >>> y)) [a,b] where
  rhs := .runtimeCall (.numeric .shr) [a,b]
  source p := .natShiftRight p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.shr p.1 p.2)

def natBeq (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "beq")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .bool (x == y)) [a,b] where
  rhs := .runtimeCall (.numeric .eq) [a,b]
  source p := .natBeq p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.eq p.1 p.2)

def natDecLt (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "decLt")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .bool (decide (x < y))) [a,b] where
  rhs := .runtimeCall (.numeric .lt) [a,b]
  source p := .natDecLt p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.lt p.1 p.2)

def natDecLe (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Nat" "decLe")
    (fun (p : Nat × Nat) => [.nat p.1,.nat p.2])
    (fun p => let x := p.1; let y := p.2; .bool (decide (x ≤ y))) [a,b] where
  rhs := .runtimeCall (.numeric .le) [a,b]
  source p := .natDecLe p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.le p.1 p.2)

def intAdd (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "add")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .int (x+y)) [a,b] where
  rhs := .runtimeCall (.numeric .iadd) [a,b]
  source p := .intAdd p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.iadd p.1 p.2)

def intSub (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "sub")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .int (x-y)) [a,b] where
  rhs := .runtimeCall (.numeric .isub) [a,b]
  source p := .intSub p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.isub p.1 p.2)

def intMul (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "mul")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .int (x*y)) [a,b] where
  rhs := .runtimeCall (.numeric .imul) [a,b]
  source p := .intMul p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.imul p.1 p.2)

def intTdiv (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "tdiv")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .int (x.tdiv y)) [a,b] where
  rhs := .runtimeCall (.numeric .tdiv) [a,b]
  source p := .intTdiv p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.tdiv p.1 p.2)

def intTmod (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "tmod")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .int (x.tmod y)) [a,b] where
  rhs := .runtimeCall (.numeric .tmod) [a,b]
  source p := .intTmod p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.tmod p.1 p.2)

def intEdiv (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "ediv")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .int (x/y)) [a,b] where
  rhs := .runtimeCall (.numeric .ediv) [a,b]
  source p := .intEdiv p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.ediv p.1 p.2)

def intEmod (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "emod")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .int (x%y)) [a,b] where
  rhs := .runtimeCall (.numeric .emod) [a,b]
  source p := .intEmod p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.emod p.1 p.2)

def intBeq (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "beq")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .bool (x == y)) [a,b] where
  rhs := .runtimeCall (.numeric .ieq) [a,b]
  source p := .intBeq p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.ieq p.1 p.2)

def intDecLt (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "decLt")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .bool (decide (x < y))) [a,b] where
  rhs := .runtimeCall (.numeric .ilt) [a,b]
  source p := .intDecLt p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.ilt p.1 p.2)

def intDecLe (a b : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "decLe")
    (fun (p : Int × Int) => [.int p.1,.int p.2])
    (fun p => let x := p.1; let y := p.2; .bool (decide (x ≤ y))) [a,b] where
  rhs := .runtimeCall (.numeric .ile) [a,b]
  source p := .intDecLe p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.ile p.1 p.2)

def wordAdd (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "add")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (x+y)) [a,b] where
  rhs := Core.Intrinsic.add64.rhs a b
  source p := .wordAdd p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .add

def wordSub (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "sub")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (x-y)) [a,b] where
  rhs := .prim .sub64 a b
  source p := .wordSub p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .sub64

def wordMul (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "mul")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (x*y)) [a,b] where
  rhs := .prim .mul a b
  source p := .wordMul p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .mul

def wordDiv (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "div")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (if y == 0 then 0 else x/y)) [a,b] where
  rhs := .prim .div a b
  source p := .wordDiv p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .div

def wordMod (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "mod")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (if y == 0 then x else x%y)) [a,b] where
  rhs := .prim .mod a b
  source p := .wordMod p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .mod

def wordLand (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "land")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (x &&& y)) [a,b] where
  rhs := .prim .bitAnd a b
  source p := .wordLand p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .bitAnd

def wordLor (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "lor")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (x ||| y)) [a,b] where
  rhs := .prim .bitOr a b
  source p := .wordLor p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .bitOr

def wordXor (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "xor")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (x ^^^ y)) [a,b] where
  rhs := Core.Intrinsic.xor64.rhs a b
  source p := .wordXor p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .bitXor

def wordShiftLeft (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "shiftLeft")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (x <<< (y &&& 63))) [a,b] where
  rhs := .prim .shl a b
  source p := .wordShiftLeft p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .shl

def wordShiftRight (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "shiftRight")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .word (x >>> (y &&& 63))) [a,b] where
  rhs := .prim .lshr a b
  source p := .wordShiftRight p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .lshr

def wordBeq (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "beq")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .bool (x == y)) [a,b] where
  rhs := .prim .eq a b
  source p := .wordBeq p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact binary (x := p.1) (y := p.2) h .eq

def wordDecLt (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "decLt")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .bool (decide (x < y))) [a,b] where
  rhs := .prim .lt a b
  source p := .wordDecLt p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    simpa [flag,evalAnfPrim] using binary (x := p.1) (y := p.2) h .lt

def wordDecLe (a b : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "decLe")
    (fun (p : UInt64 × UInt64) => [.word p.1,.word p.2])
    (fun p => let x := p.1; let y := p.2; .bool (decide (x ≤ y))) [a,b] where
  rhs := .prim .le a b
  source p := .wordDecLe p.1 p.2
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    simpa [flag,evalAnfPrim] using binary (x := p.1) (y := p.2) h .le

def intOfNat (a : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "ofNat")
    (fun (x : Nat) => [.nat x])
    (fun x => .int (Int.ofNat x)) [a] where
  rhs := .runtimeCall (.numeric .intOfNat) [a]
  source p := .intOfNat p
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.intOfNat p)

def intNegSucc (a : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "negSucc")
    (fun (x : Nat) => [.nat x])
    (fun x => .int (Int.negSucc x)) [a] where
  rhs := .runtimeCall (.numeric .negSucc) [a]
  source p := .intNegSucc p
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.negSucc p)

def intNeg (a : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "neg")
    (fun (x : Int) => [.int x])
    (fun x => .int (-x)) [a] where
  rhs := .runtimeCall (.numeric .neg) [a]
  source p := .intNeg p
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.neg p)

def intNatAbs (a : AnfAtom) : PrimitiveRule (.mkStr2 "Int" "natAbs")
    (fun (x : Int) => [.int x])
    (fun x => .nat (x.natAbs)) [a] where
  rhs := .runtimeCall (.numeric .abs) [a]
  source p := .intNatAbs p
  target c ρ p h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.abs p)

def wordOfNat (a : AnfAtom) : PrimitiveRule (.mkStr2 "UInt64" "ofNat")
    (fun (n : Nat) => [.nat n]) (fun n => .word n.toUInt64) [a] where
  rhs := .runtimeCall (.numeric .low) [a]
  source := Prim.wordOfNat
  target _ _ x h := by
    simp only [encode,List.map_cons,List.map_nil] at h ⊢
    exact .num h (.low x)

end Rules
end Sinter.Assurance
