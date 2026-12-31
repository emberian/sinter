/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarFlow

/-! Symbolic registers for scalar translation validation. Arithmetic on
source values and machine words shares one expression type. Removing a
mask or a tag introduces an explicit range check for the affected value. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace Sinter.Assurance.Lowering.ScalarFlow.Generate
open Ir Perceus Perceus.RcSound

inductive Term where
  | arg (index : Nat)
  | lit (x : UInt64)
  | bin (op : AnfPrimOp) (a b : Term)
  | shift (a : Term)
  | tagged (a : Term)
  | bias (a : Term)
  | xorPair (a b : Term)
  deriving DecidableEq, Repr, Inhabited

def Term.eval (xs : AbiWords) : Term → UInt64
  | .arg i => xs[i]?.getD 0
  | .lit x => x
  | .bin op a b => evalAnfPrim op (a.eval xs) (b.eval xs)
  | .shift a => a.eval xs <<< 1
  | .tagged a => tagScalar (a.eval xs)
  | .bias a => tagScalar (a.eval xs) - 1
  | .xorPair a b => tagScalar (a.eval xs) ^^^ tagScalar (b.eval xs)

def Term.tag : Term → Term
  | .lit x => .lit (tagScalar x)
  | a => .tagged a

theorem Term.tag_eval (xs : AbiWords) (a : Term) :
    a.tag.eval xs = tagScalar (a.eval xs) := by cases a <;> rfl

def inputs (n : Nat) := (List.range n).map Term.arg

theorem inputs_eval (xs : AbiWords) : (inputs xs.length).map (Term.eval xs) = xs := by
  apply List.ext_getElem (by simp [inputs])
  intro i _ hi
  simp [inputs,Term.eval,hi]

/-- The input-independent result is a decision tree of expressions.
Only bounds on the taken path are required. -/
inductive Tree where
  | ret (t : Term)
  | test (a : Term) (yes no : Tree)
  | small (a : Term) (next : Tree)
  | fits (a : Term) (next : Tree)
  deriving Repr

def Tree.value (xs : AbiWords) : Tree → UInt64
  | .ret t => t.eval xs
  | .test a yes no => if a.eval xs = 0 then no.value xs else yes.value xs
  | .small _ b | .fits _ b => b.value xs

def Tree.valid (xs : AbiWords) : Tree → Prop
  | .ret t => Taggable (t.eval xs)
  | .test a yes no => if a.eval xs = 0 then no.valid xs else yes.valid xs
  | .small a b => (a.eval xs).toNat < 2^63 ∧ b.valid xs
  | .fits a b => Taggable (a.eval xs) ∧ b.valid xs

structure Summary where
  arity : Nat
  tree : Tree
  deriving Repr

def Summary.result (s : Summary) (xs : AbiWords) := s.tree.value xs
def Summary.domain (s : Summary) (xs : AbiWords) :=
  s.arity = xs.length ∧ (∀ x ∈ xs, Taggable x) ∧ s.tree.valid xs

def obtainSome {α : Type} (value : Option α) : Option {a // value = some a} :=
  match value with
  | none => none
  | some a => some ⟨a,rfl⟩

abbrev Bank := Array Term
def bank (xs : AbiWords) (rs : Bank) := rs.map (Term.eval xs)
def read (rs : Bank) (r : VReg) := if h : r.toNat < rs.size then rs[r.toNat] else Term.lit 0
def write (rs : Bank) (r : VReg) (v : Term) := rs.setIfInBounds r.toNat v

theorem read_eval (xs : AbiWords) (rs : Bank) (r : VReg) :
    rdReg (bank xs rs) r = (read rs r).eval xs := by
  by_cases h : r.toNat < rs.size <;> simp [rdReg,read,bank,h,Term.eval]

theorem write_eval (xs : AbiWords) (rs : Bank) (r : VReg) (v : Term) :
    bank xs (write rs r v) = wrReg (bank xs rs) r (v.eval xs) := by
  by_cases h : r.toNat < rs.size <;>
    simp [wrReg,bank,write,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h,Array.map_set]

def assign (rs : Bank) : List VReg → List Term → Bank
  | p::ps,a::as => assign (write rs p a) ps as
  | _,_ => rs

theorem assign_eval (xs : AbiWords) (rs : Bank) (ps : List VReg) (as : List Term) :
    bank xs (assign rs ps as) = bindParams (bank xs rs) ps (as.map (Term.eval xs)) := by
  induction ps generalizing rs as with
  | nil => cases as <;> rfl
  | cons p ps ih =>
    cases as with
    | nil => rfl
    | cons a as => rw [assign,ih,write_eval]; rfl

structure State where
  block : UInt16
  pc : UInt32
  regs : Bank

def State.cursor (s : State) (xs : AbiWords) : Cursor := ⟨s.block,s.pc,bank xs s.regs⟩
def State.put (s : State) (dst : VReg) (v : Term) : State :=
  ⟨s.block,s.pc+1,write s.regs dst v⟩

theorem State.put_eval (s : State) (dst : VReg) (v : Term) (xs : AbiWords) :
    (s.put dst v).cursor xs = (s.cursor xs).write dst (v.eval xs) := by
  simp [State.put,State.cursor,Cursor.write,write_eval]

/-- Use both windows of the production argument slab. The actual
values are read before binding any of the destination registers. -/
def transfer (f : SinterFunc) (s : State) (dest off : UInt16) (n : UInt8) :
    Option {q : State // ∀ xs, Jump f (s.cursor xs) dest off n (q.cursor xs)} := do
  let ⟨b,hb⟩ ← obtainSome f.blocks[dest.toNat]?
  let ⟨as,ha⟩ ← obtainSome (f.getArgs off n)
  let ⟨ps,hp⟩ ← obtainSome (f.getArgs b.paramsOff b.paramsCnt)
  return ⟨⟨dest,b.startOp,assign s.regs ps (as.map (read s.regs))⟩,by
    intro xs
    simp only [State.cursor,assign_eval,List.map_map]
    have eq : Term.eval xs ∘ read s.regs = rdReg (bank xs s.regs) := by
      funext r; exact (read_eval xs _ r).symm
    rw [eq]
    exact .bind hb ha hp⟩

def Bound (xs : AbiWords) : Option Term → Prop
  | some t => (t.eval xs).toNat < 2^63
  | none => True

def constrain (need : Option Term) (b : Tree) :=
  match need with
  | some t => Tree.small t b
  | none => b

theorem constrain_value (need : Option Term) (b : Tree) (xs : AbiWords) :
    (constrain need b).value xs = b.value xs := by cases need <;> rfl

theorem constrain_valid {need : Option Term} {b : Tree} {xs : AbiWords}
    (ok : (constrain need b).valid xs) : Bound xs need ∧ b.valid xs := by
  cases need with
  | none => exact ⟨trivial,ok⟩
  | some t => exact ok

abbrev Alu (op : AluOp) (a b : Term) :=
  {r : Term × Option Term // ∀ xs, Bound xs r.2 →
    evalAlu op (a.eval xs) (b.eval xs) = some (r.1.eval xs)}

/-- Special rules apply before ordinary binary instructions. E.g. a
mask inserted at the exit from a fused region requires a narrow value. -/
def arithmetic : (op : AluOp) → (a b : Term) → Option (Alu op a b)
  | .sub64,.tagged a,.lit 1 => some ⟨(.bias a,none),fun _ _ => rfl⟩
  | .add64,.bias a,.tagged b => some ⟨(.tagged (.bin .add a b),none),
      fun xs _ => congrArg some (tagged_add (a.eval xs) (b.eval xs))⟩
  | .and64,.tagged a,.tagged b => some ⟨(.tagged (.bin .bitAnd a b),none),
      fun xs _ => congrArg some (tagged_bits (a.eval xs) (b.eval xs)).1⟩
  | .or64,.tagged a,.tagged b => some ⟨(.tagged (.bin .bitOr a b),none),
      fun xs _ => congrArg some (tagged_bits (a.eval xs) (b.eval xs)).2.1⟩
  | .xor64,.tagged a,.tagged b => some ⟨(.xorPair a b,none),fun _ _ => rfl⟩
  | .or64,.xorPair a b,.lit 1 => some ⟨(.tagged (.bin .bitXor a b),none),
      fun xs _ => congrArg some (tagged_bits (a.eval xs) (b.eval xs)).2.2⟩
  | .lshr64,.lit x,.lit 1 => some ⟨(.lit (untagScalar x),none),by
      intro xs _
      simp only [evalAlu,Term.eval,show (1 : UInt64) &&& 63 = 1 by decide]
      rfl⟩
  | .lshr64,.tagged a,.lit 1 =>
    some ⟨(a,some a),by
      intro xs h
      simp only [evalAlu,Term.eval,show (1 : UInt64) &&& 63 = 1 by decide]
      exact congrArg some (untagScalar_tagScalar _ h)⟩
  | .shl64,a,.lit 1 => some ⟨(.shift a,none),by
      intro xs _
      simp only [evalAlu,Term.eval,show (1 : UInt64) &&& 63 = 1 by decide]⟩
  | .or64,.shift a,.lit 1 => some ⟨(.tagged a,none),fun _ _ => rfl⟩
  | .and64,a,.lit 0x7fffffffffffffff =>
    some ⟨(a,some a),fun xs h =>
      congrArg some ((Scalar.untag_tag_mask _).symm.trans (untagScalar_tagScalar _ h))⟩
  | .add64,a,b => some ⟨(.bin .add a b,none),fun _ _ => rfl⟩
  | .sub64,a,b => some ⟨(.bin .sub64 a b,none),fun _ _ => rfl⟩
  | .mul64,a,b => some ⟨(.bin .mul a b,none),fun _ _ => rfl⟩
  | .and64,a,b => some ⟨(.bin .bitAnd a b,none),fun _ _ => rfl⟩
  | .or64,a,b => some ⟨(.bin .bitOr a b,none),fun _ _ => rfl⟩
  | .xor64,a,b => some ⟨(.bin .bitXor a b,none),fun _ _ => rfl⟩
  | .lshr64,a,b => some ⟨(.bin .lshr a b,none),fun _ _ => rfl⟩
  | .shl64,a,b => some ⟨(.bin .shl a b,none),fun _ _ => rfl⟩
  | _,_,_ => none

abbrev Advance (f : SinterFunc) (s : State) (i : SinterSlot) :=
  {r : State × Option Term // ∀ xs, Bound xs r.2 → Update f (s.cursor xs) i (r.1.cursor xs)}

def advance (f : SinterFunc) (s : State) : (i : SinterSlot) → Option (Advance f s i)
  | .observePt .. => some ⟨({s with pc := s.pc+1},none),fun _ _ => .observe⟩
  | .const64 _ d n => some ⟨(s.put d (.lit n),none),by
      intro xs _; dsimp only; rw [State.put_eval]; exact .const⟩
  | .mov _ d r => some ⟨(s.put d (read s.regs r),none),by
      intro xs _; dsimp only; rw [State.put_eval,← read_eval]; exact .move⟩
  | .alu op d a b => do
    let ⟨out,proof⟩ ← arithmetic op (read s.regs a) (read s.regs b)
    return ⟨(s.put d out.1,out.2),by
      intro xs h; dsimp only; rw [State.put_eval]
      apply Update.alu
      simp only [State.cursor,read_eval]
      exact proof xs h⟩
  | .aluImm op d a n => do
    let ⟨out,proof⟩ ← arithmetic op (read s.regs a) (.lit (signExtend n))
    return ⟨(s.put d out.1,out.2),by
      intro xs h; dsimp only; rw [State.put_eval]
      apply Update.imm
      simp only [State.cursor,read_eval]
      exact proof xs h⟩
  | .cmp .eq false d a b => some ⟨(s.put d (.bin .eq (read s.regs a) (read s.regs b)),none),by
      intro xs _
      dsimp only
      rw [State.put_eval]
      simp only [Term.eval,← read_eval]
      exact .cmp⟩
  | .cmp .ult false d a b => some ⟨(s.put d (.bin .lt (read s.regs a) (read s.regs b)),none),by
      intro xs _
      dsimp only
      rw [State.put_eval]
      simp only [Term.eval,← read_eval]
      have eq (x y : UInt64) : evalAnfPrim .lt x y = evalCmp .ult false x y := by
        by_cases test : x < y <;> simp [evalAnfPrim,evalCmp,test]
      rw [eq]
      exact .cmp⟩
  | .cmp .ule false d a b => some ⟨(s.put d (.bin .le (read s.regs a) (read s.regs b)),none),by
      intro xs _
      dsimp only
      rw [State.put_eval]
      simp only [Term.eval,← read_eval]
      have eq (x y : UInt64) : evalAnfPrim .le x y = evalCmp .ule false x y := by
        by_cases test : x ≤ y <;> simp [evalAnfPrim,evalCmp,test]
      rw [eq]
      exact .cmp⟩
  | .br target off n _ => do
    let ⟨q,jump⟩ ← transfer f s target off n
    return ⟨(q,none),fun xs _ => .jump (jump xs)⟩
  | _ => none

end Sinter.Assurance.Lowering.ScalarFlow.Generate
