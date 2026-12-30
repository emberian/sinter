/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.CicEval

/-! ANF block semantics at the primitive boundary. Ordinary RHSs use
evalPureRhs. Numeric calls additionally admit the large-number ABI, where
an object carries a sign tag and a canonical little-endian magnitude.
Jumps are explicit so rule proofs are parametric in the continuation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance
open Frontend Perceus Sinter.Runtime

def boxed (t : UInt16) (n : Nat) :=
  PureVal.ctor t ((BigNat.digits n).map PureVal.scalar)

def natural (x : Nat) : PureVal :=
  if x < BigNat.limit then .scalar x.toUInt64 else boxed bigNatObjTag x

def integer (x : Int) : PureVal :=
  if -(2^61) ≤ x ∧ x < 2^61 then .scalar x.toInt64.toUInt64
  else boxed (if x < 0 then bigNegObjTag else bigNatObjTag) x.natAbs

def flag (b : Bool) : PureVal := .scalar (if b then 1 else 0)

def packed (i : Nat) (vs : List PureVal) : PureVal :=
  if vs.isEmpty then .scalar i.toUInt64 else .ctor i.toUInt16 vs

/-- Closure conversion is orthogonal to these local rules. Supply the
closure representation as a parameter rather than guessing a function ID. -/
structure Representation where
  closure : KExpr → KExpr → Scope → PureVal
  raw : KName → List Bool

/-- Wide BitVec values are fixed-size raw products, including leading
zero words. Numeric magnitude boxes instead trim the leading zeroes. -/
def bitWords (w n : Nat) : List UInt64 :=
  (List.range ((w+63)/64)).map fun i => (n >>> (64*i)).toUInt64

def encode (c : Representation) : Value → PureVal
  | .erased => .scalar 0
  | .nat n => natural n
  | .int n => integer n
  | .bool b => flag b
  | .word n => .scalar n
  | .bits w n => if w ≤ 64 then .scalar n.toNat.toUInt64 else .ctor 0 ((bitWords w n.toNat).map PureVal.scalar)
  | .chars cs => .array ((String.ofList cs).toUTF8.data.toList.map fun b => .scalar b.toUInt64)
  | .array vs => .array (vs.map (encode c))
  | .ctor name i vs => packed i (orderFields (c.raw name) (vs.map (encode c)))
  | .closure dom body locals => c.closure dom body locals

inductive Numeric : NumOp → List PureVal → PureVal → Prop where
  | add (x y : Nat) : Numeric .add [natural x,natural y]
      (natural (BigNat.toNat (BigNat.add (BigNat.digits x) (BigNat.digits y))))
  | sub (x y : Nat) : Numeric .sub [natural x,natural y]
      (natural (BigNat.toNat (BigNat.sub (BigNat.digits x) (BigNat.digits y))))
  | mul (x y : Nat) : Numeric .mul [natural x,natural y]
      (natural (BigNat.toNat (BigNat.mul (BigNat.digits x) (BigNat.digits y))))
  | div (x y : Nat) : Numeric .div [natural x,natural y]
      (natural (x/y))
  | mod (x y : Nat) : Numeric .mod [natural x,natural y]
      (natural (x%y))
  | band (x y : Nat) : Numeric .band [natural x,natural y]
      (natural (x &&& y))
  | bor (x y : Nat) : Numeric .bor [natural x,natural y]
      (natural (x ||| y))
  | bxor (x y : Nat) : Numeric .bxor [natural x,natural y]
      (natural (x ^^^ y))
  | shl (x y : Nat) : Numeric .shl [natural x,natural y]
      (natural (x <<< y))
  | shr (x y : Nat) : Numeric .shr [natural x,natural y]
      (natural (x >>> y))
  | eq (x y : Nat) : Numeric .eq [natural x,natural y]
      (flag (x == y))
  | lt (x y : Nat) : Numeric .lt [natural x,natural y]
      (flag (decide (x < y)))
  | le (x y : Nat) : Numeric .le [natural x,natural y]
      (flag (decide (x ≤ y)))
  | iadd (x y : Int) : Numeric .iadd [integer x,integer y]
      (integer (x+y))
  | isub (x y : Int) : Numeric .isub [integer x,integer y]
      (integer (x-y))
  | imul (x y : Int) : Numeric .imul [integer x,integer y]
      (integer (x*y))
  | tdiv (x y : Int) : Numeric .tdiv [integer x,integer y]
      (integer (x.tdiv y))
  | tmod (x y : Int) : Numeric .tmod [integer x,integer y]
      (integer (x.tmod y))
  | ediv (x y : Int) : Numeric .ediv [integer x,integer y]
      (integer (x/y))
  | emod (x y : Int) : Numeric .emod [integer x,integer y]
      (integer (x%y))
  | ieq (x y : Int) : Numeric .ieq [integer x,integer y]
      (flag (x == y))
  | ilt (x y : Int) : Numeric .ilt [integer x,integer y]
      (flag (decide (x < y)))
  | ile (x y : Int) : Numeric .ile [integer x,integer y]
      (flag (decide (x ≤ y)))
  | intOfNat (x : Nat) : Numeric .intOfNat [natural x]
      (integer (Int.ofNat x))
  | negSucc (x : Nat) : Numeric .negSucc [natural x]
      (integer (Int.negSucc x))
  | neg (x : Int) : Numeric .neg [integer x]
      (integer (-x))
  | abs (x : Int) : Numeric .abs [integer x]
      (natural (x.natAbs))
  | low (x) : Numeric .low [natural x] (.scalar x.toUInt64)

theorem Numeric.plus (x y : Nat) : Numeric .add [natural x,natural y] (natural (x+y)) := by
  simpa only [BigNat.toNat_add,BigNat.toNat_digits] using Numeric.add x y

theorem Numeric.minus (x y : Nat) : Numeric .sub [natural x,natural y] (natural (x-y)) := by
  simpa only [BigNat.toNat_sub,BigNat.toNat_digits] using Numeric.sub x y

theorem Numeric.times (x y : Nat) : Numeric .mul [natural x,natural y] (natural (x*y)) := by
  simpa only [BigNat.toNat_mul,BigNat.toNat_digits] using Numeric.mul x y

inductive Rhs (ρ : PureEnv) : AnfRhs → PureVal → Prop where
  | pure {r v} (ok : evalPureRhs 1 [] ρ r = some v) : Rhs ρ r v
  | num {args vs op v} (inputs : evalPureAtoms ρ args = some vs) (step : Numeric op vs v) :
      Rhs ρ (.runtimeCall (.numeric op) args) v
  | literal (n : Nat) : Rhs ρ (.runtimeCall (.natLiteral n) []) (natural n)
  | append {x y xs ys} (left : evalPureAtom ρ x = some (.array xs))
      (right : evalPureAtom ρ y = some (.array ys)) :
      Rhs ρ (.runtimeCall (.bytes .append) [x,y]) (.array (xs ++ ys))

inductive Exit where
  | done (v : PureVal)
  | jump (j : Nat) (vs : List PureVal)

mutual
inductive Runs : PureEnv → AnfExp → Exit → Prop where
  | ret {ρ : PureEnv} {a v} (h : evalPureAtom ρ a = some v) : Runs ρ (.ret a) (.done v)
  | bind {ρ : PureEnv} {x rhs v body out rep} (h : Rhs ρ rhs v) (next : Runs (ρ.bind x v) body out) :
      Runs ρ (.letVal x rhs body rep) out
  | branch {ρ : PureEnv} {a b t f out} (cond : evalPureAtom ρ a = some (flag b))
      (arm : Runs ρ (if b then t else f) out) : Runs ρ (.ifScalar a t f) out
  | switch {ρ : PureEnv} {x v alts vars fields body out} (load : ρ.lookup? x = some v)
      (select : findMatchingPureAlt v alts = some (vars,fields,body))
      (arm : Runs (ρ.bindMany vars fields) body out) : Runs ρ (.cases x alts none) out
  | jump {ρ : PureEnv} {j xs vs} (args : evalPureAtoms ρ xs = some vs) : Runs ρ (.jmp j xs) (.jump j vs)
  | jp {ρ : PureEnv} {j ps loop entry e out} (start : Runs ρ entry e)
      (drive : Drive ρ j ps loop e out) : Runs ρ (.jp j ps loop entry) out

inductive Drive : PureEnv → Nat → List Nat → AnfExp → Exit → Exit → Prop where
  | done {ρ : PureEnv} {j ps loop} (v) : Drive ρ j ps loop (.done v) (.done v)
  | outer {ρ : PureEnv} {j ps loop k} (ne : k ≠ j) (vs) : Drive ρ j ps loop (.jump k vs) (.jump k vs)
  | next {ρ : PureEnv} {j} {ps : List Nat} {loop} {vs : List PureVal} {e out} (arity : ps.length = vs.length)
      (body : Runs (ρ.bindMany ps vs) loop e) (tail : Drive ρ j ps loop e out) :
      Drive ρ j ps loop (.jump j vs) out
end

/-- The last two fields let a rule also be used in a non-tail position.
A returning continuation is obtained by specializing out to done (encode c v). -/
structure Site where
  env : KEnv
  scope : Scope
  term : KExpr
  value : Value
  closures : Representation
  regs : PureEnv
  out : Exit

structure VerifiedLoweringRule (premises : Site → Prop) where
  code : AnfExp
  simulation : ∀ {s}, premises s →
    CicEval s.env s.scope s.term s.value ∧ Runs s.regs code s.out

theorem VerifiedLoweringRule.returns {P} (rule : VerifiedLoweringRule P) {s} (h : P s)
    (tail : s.out = .done (encode s.closures s.value)) :
    CicEval s.env s.scope s.term s.value ∧
    Runs s.regs rule.code (.done (encode s.closures s.value)) :=
  ⟨(rule.simulation h).1,tail ▸ (rule.simulation h).2⟩

theorem atoms₂ {ρ : PureEnv} {a b x y}
    (ha : evalPureAtom ρ a = some x) (hb : evalPureAtom ρ b = some y) :
    evalPureAtoms ρ [a,b] = some [x,y] := by simp [evalPureAtoms,ha,hb]

theorem lookup_bind (ρ : PureEnv) (x : Nat) (v : PureVal) :
    (ρ.bind x v).lookup? x = some v := by simp [PureEnv.bind,PureEnv.lookup?]

theorem lookup_other {x y : Nat} (ne : x ≠ y) (ρ : PureEnv) (v : PureVal) :
    (ρ.bind x v).lookup? y = ρ.lookup? y := by simp [PureEnv.bind,PureEnv.lookup?,ne]

end Sinter.Assurance
