-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.NatScalar

/-!
# Bounded arithmetic on a decreasing natural index

The loop guard checks tags and ranges before the first iteration.
Registers 0 and 1 of the local arithmetic graph denote the predecessor
and state. Each operation carries a conservative upper bound. A join
may appear in a step if all paths to it supply a scalar, so that it
can become a select over pure, total computations. Calls, allocations
and any uses of untracked inputs reject the plan. The unchanged cold
version handles boxed values, large seeds and long countdowns.

The numerical lemmas check reciprocal selection and small reductions.
The structural analysis and lowering are separate compiler procedures.
-/

set_option autoImplicit false
namespace Sinter.Core.NatRange
open Sinter.Perceus Sinter.Perceus.LowerM Sinter.Ir

def cap : Nat := 2^30

structure Value where
  id : Nat
  hi : Nat
  deriving Inhabited, Repr

inductive Op where
  | lit (k : UInt64)
  | op (p : AnfPrimOp) (x y : Nat)
  | mod (x : Nat) (m : UInt64) (hi : Nat)
  | div (x : Nat) (m : UInt64) (hi : Nat)
  | choose (c a b : Nat)
  deriving DecidableEq, Inhabited, Repr

abbrev Code := Array Op
abbrev M := StateT Code Option
abbrev Names := List (Nat × Value)

private def node (op : Op) (n : Nat) : M Value := do
  guard (n < 2^62)
  let code ← get
  let i := code.idxOf op
  if i == code.size then
    guard (i < 40)
    set (code.push op)
  return ⟨i+2,n⟩

private def read (env : Names) : AnfAtom → M Value
  | .var x => liftM (env.lookup x)
  | .scalar n => node (.lit n) n.toNat

private def residue (x : Value) (m : UInt64) : M Value := do
  guard (0 < m && m < 2^62)
  if x.hi < m.toNat then return x
  node (.mod x.id m x.hi) (m.toNat - 1)

private def add (x y : Value) := node (.op .add x.id y.id) (x.hi+y.hi)

private def operation (env : Names) : AnfRhs → M Value
  | .runtimeCall (.numeric .add) [a,b] => do add (← read env a) (← read env b)
  | .runtimeCall (.numeric .sub) [a,b] => do
    let x ← read env a
    let y ← read env b
    let op := match a with
      | .scalar n => if y.hi ≤ n.toNat then AnfPrimOp.sub64 else .sub
      | _ => .sub
    node (.op op x.id y.id) x.hi
  | .runtimeCall (.numeric .mul) [a,b] => do
    let x ← read env a
    let y ← read env b
    node (.op .mul x.id y.id) (x.hi*y.hi)
  | .runtimeCall (.numeric .mod) [a,.scalar m] => do residue (← read env a) m
  | .runtimeCall (.numeric .addMod) [a,b,.scalar m] => do
    residue (← add (← read env a) (← read env b)) m
  | .runtimeCall (.numeric .div) [a,.scalar m] => do
    guard (0 < m && m < 2^62)
    let x ← read env a
    node (.div x.id m x.hi) (x.hi/m.toNat)
  | .runtimeCall (.numeric .eq) [a,b] | .prim .eq a b => do
    let x ← read env a
    if x.hi ≤ 1 && b == .scalar 1 then return x
    node (.op .eq x.id (← read env b).id) 1
  | .runtimeCall (.numeric .lt) [a,b] | .prim .lt a b => do
    node (.op .lt (← read env a).id (← read env b).id) 1
  | .runtimeCall (.numeric .le) [a,b] | .prim .le a b => do
    node (.op .le (← read env a).id (← read env b).id) 1
  | _ => failure

-- A nested, nonrecursive join computes exactly one intermediate value.
private def walk (env : Names) (root j : Nat) : AnfExp → M Value
  | .letVal x rhs b (.scannedPtr 0) => do
    let v ← operation env rhs
    walk ((x,v)::env) root j b
  | .dup x b | .drop x b => do
    guard ((env.lookup x).isSome)
    walk env root j b
  | .ifScalar c a b => do
    let cond ← read env c
    guard (cond.hi ≤ 1)
    let x ← walk env root j a
    let y ← walk env root j b
    if x.id == y.id then return x
    node (.choose cond.id x.id y.id) (max x.hi y.hi)
  | .jp k [x] b e => do
    guard (k != j && k != root)
    let a ← walk env root k e
    walk ((x,a)::env) root j b
  | .jmp k [x] => do
    guard (k == j && j != root)
    read env x
  | .jmp k [i,a] => do
    guard (k == root && j == root && (← read env i).id == 0)
    read env a
  | _ => failure

structure Plan where
  index : Nat
  state : Nat
  count : Nat
  seed : Nat
  limit : Nat
  exit : AnfExp
  next : Value
  code : Code
  deriving Repr

/-- First establish a coarse inductive bound for the state. Reanalyze
    with the resulting upper bound as a stronger entry precondition.
    Recheck closure even if that second bound appears obvious. -/
def analyze? (j : Nat) (ps : List Nat) (body entry : AnfExp) : Option Plan := do
  let [i,s] := ps | none
  let .jmp k [.var n,.var a] := entry | none
  guard (j == k && i != s && !ps.contains n && !ps.contains a)
  let .dup u (.letVal t (.runtimeCall (.numeric .lt) [.scalar 0,.var v])
      (.ifScalar (.var c) (.letVal x (.runtimeCall (.numeric .sub) [.var w,.scalar 1]) b (.scannedPtr 0))
        (.drop r done)) (.scannedPtr 0)) := body | none
  guard (i == u && i == v && i == w && i == r && c == t && t != i && t != s && x != s)
  match done with
  | .ret (.var y) => guard (y == s)
  | .jmp l [.var y] => guard (l != j && y == s)
  | _ => none
  let build := fun (upper : Nat) => (walk [(x,⟨0,cap⟩),(s,⟨1,upper⟩)] j j b).run #[]
  let (out,code) ← build cap
  guard (out.hi ≤ cap)
  let limit := max out.hi 1
  let (out,code) ← if limit < cap then build limit else pure (out,code)
  guard (out.hi ≤ limit)
  return ⟨i,s,n,a,limit,done,out,code⟩

/-- A reciprocal for a bounded dividend. The bound gives room for both
    the rounding error and the entire low-word multiplication. -/
structure Reciprocal (d hi : Nat) where
  shift : Nat
  scale : Nat
  positive : 0 < d
  small : shift < 64
  fitsScale : scale < 2^64
  fits : hi*scale < 2^64
  precise : hi*d < 2^shift
  lower : 2^shift ≤ scale*d
  upper : scale*d < 2^shift + d

def reciprocal? (d hi : Nat) : Option (Reciprocal d hi) := do
  if positive : 0 < d then
    let k := (hi*d).log2 + 1
    let scale := (2^k+d-1)/d
    if ok : k < 64 ∧ scale < 2^64 ∧ hi*scale < 2^64 ∧ hi*d < 2^k ∧
        2^k ≤ scale*d ∧ scale*d < 2^k+d then
      return ⟨k,scale,positive,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2⟩
    else none
  else none

theorem Reciprocal.exact {d hi n : Nat} (r : Reciprocal d hi) (h : n ≤ hi) :
    n*r.scale < 2^64 ∧ n*r.scale / 2^r.shift = n/d ∧
    n - n*r.scale / 2^r.shift * d = n%d := by
  have fits := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right r.scale h) r.fits
  have q : n*r.scale / 2^r.shift = n/d := by
    apply Nat.div_eq_of_lt_le
    · calc
        n/d * 2^r.shift ≤ n/d * (r.scale*d) := Nat.mul_le_mul_left _ r.lower
        _ = n/d * d * r.scale := by rw [Nat.mul_comm r.scale d,Nat.mul_assoc]
        _ ≤ n*r.scale := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    · have step := (Nat.div_lt_iff_lt_mul r.positive).mp (Nat.lt_succ_self (n/d))
      have precise := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d h) r.precise
      apply Nat.lt_of_mul_lt_mul_right (a := d)
      calc
        n*r.scale*d = n*(r.scale*d) := Nat.mul_assoc ..
        _ ≤ n*(2^r.shift+d) := Nat.mul_le_mul_left _ (Nat.le_of_lt r.upper)
        _ = n*2^r.shift+n*d := Nat.mul_add ..
        _ < n*2^r.shift+2^r.shift := Nat.add_lt_add_left precise _
        _ = (n+1)*2^r.shift := (Nat.succ_mul ..).symm
        _ ≤ ((n/d + 1)*d)*2^r.shift := Nat.mul_le_mul_right _ step
        _ = (n/d + 1)*2^r.shift*d := by rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm d]
  refine ⟨fits,q,?_⟩
  rw [q,Nat.mod_eq_sub_mul_div,Nat.mul_comm d]

/-- The emitted low word and shift implement the natural quotient. -/
theorem Reciprocal.word {d hi : Nat} (r : Reciprocal d hi) (x : UInt64) (h : x.toNat ≤ hi) :
    ((x * r.scale.toUInt64) >>> r.shift.toUInt64).toNat = x.toNat / d := by
  have small := r.small
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,UInt64.toNat_mul]
  simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']
  have ⟨fits,eq,_⟩ := r.exact h
  rw [Nat.mod_eq_of_lt r.fitsScale, Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt (show r.shift < 2^64 by omega),Nat.mod_eq_of_lt small,eq]

/-- One conditional subtraction suffices below twice the modulus. -/
theorem reduce_once {x d : Nat} (h : x < 2*d) :
    (if x < d then x else x-d) = x%d := by
  split
  · next h => exact (Nat.mod_eq_of_lt h).symm
  · next g => rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt g),Nat.mod_eq_of_lt (show x-d < d by omega)]

private def quotient (x : VReg) (m : UInt64) (hi : Nat) (rem : Bool) : LowerM VReg := do
  if let some n := pow2Shift? m then return ← emitPow2 (if rem then .mod else .div) x n
  let some r := reciprocal? m.toNat hi | return ← emitConstDiv rem x m
  let k := r.shift
  let scale := r.scale
  let p ← emitRawPrim .mul x (← emitConst scale.toUInt64)
  let q ← aluImm .lshr64 p k.toUInt32
  if !rem then return q
  emitRawPrim .sub64 x (← emitRawPrim .mul q (← emitConst m))

private def emit (p : Plan) (rIndex rAcc : VReg) : LowerM VReg := do
  let mut regs := #[rIndex,rAcc]
  for op in p.code do
    let v ← match op with
    | .lit k => emitConst k
    | .op bin x y => emitRawPrim bin regs[x]! regs[y]!
    | .mod x m hi => do
      if hi < 2*m.toNat then
        let d ← emitConst m
        let less ← emitRawPrim .lt regs[x]! d
        let sub ← emitRawPrim .sub64 regs[x]! d
        let raw ← freshVReg .i64
        emitSlot (.select .i64 raw less regs[x]! sub)
        pure raw
      else quotient regs[x]! m hi true
    | .div x m hi => quotient regs[x]! m hi false
    | .choose c a b => do
      let raw ← freshVReg .i64
      emitSlot (.select .i64 raw regs[c]! regs[a]! regs[b]!)
      pure raw
    regs := regs.push v
  return regs[p.next.id]!

private def hotPrefix (p : Plan) (j : Nat) : PrefixLowering := fun e => do
  match e with
  | .ifScalar (.var x) _ _ =>
    if x == p.index then return (e,some (← resolveWord true (.var x)))
  | .jmp k [.var x,.var y] =>
    if k == j && x == p.index && y == p.state then
      let n ← aluImm .sub64 (← resolveWord true (.var x)) 1
      let acc ← emit p n (← resolveWord true (.var y))
      bindAnfVar x n true
      bindAnfVar y acc true
  | _ => pure ()
  return (e,none)

def lower (fallback : PrefixLowering) : JoinLowering := fun j ps body entry => do
  let st ← get
  if st.baseFuncs < NumLayout.count || st.tmc.isSome || !st.layout.wide.isEmpty ||
      st.layout.returns.isSome || st.layout.wideResult || st.profileHeap then return false
  let some p := analyze? j ps body entry | return false
  let n ← resolveAtom (.var p.count)
  let a ← resolveAtom (.var p.seed)
  let tag ← aluImm .and64 (← emitRawPrim .bitAnd n a) 1
  let g ← emitRawPrim .le n (← emitConst (2*cap+1).toUInt64)
  let h ← emitRawPrim .le a (← emitConst (2*p.limit+1).toUInt64)
  let ok ← emitRawPrim .bitAnd tag (← emitRawPrim .bitAnd g h)
  let hot := do
    modify fun u => {u with layout := {st.layout with wide := st.layout.wide.add ps}}
    let loop := AnfExp.jmp j (ps.map AnfAtom.var)
    let branch := AnfExp.ifScalar (.var p.index) loop p.exit
    lowerExpInBlock true (.jp j ps branch entry) (hotPrefix p j)
  versions ok hot (lowerExpInBlock true (.jp j ps body entry) fallback)
  return true
end Sinter.Core.NatRange
