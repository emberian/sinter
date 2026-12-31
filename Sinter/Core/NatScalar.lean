/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! Fast paths for numeric case splits and reductions. Keep the original
    ownership operations and runtime call together on the boxed edge. -/
set_option autoImplicit false
namespace Sinter.Core.NatScalar
open Sinter.Ir Sinter.Perceus Sinter.Perceus.LowerM

/-- For a dividend below 2^63, the error of rounding 2^(64+k)/d
    upwards is small enough to omit the 65th multiplier bit and average. -/
def multiplier (d : UInt64) (k : Nat) : Option UInt64 := do
  guard (k < 64)
  let h := (1 : UInt64) <<< k.toUInt64
  guard (h < d && d - h < h)
  return reciprocalBits d 64 h 0

private def remainder (x : VReg) (d : UInt64) : LowerM VReg := do
  if let some k := pow2Shift? d then return ← emitPow2 .mod x k
  let k := d.toNat.log2
  let some m := multiplier d k | return ← emitConstDiv true x d
  let lo ← freshVReg
  let hi ← freshVReg
  emitSlot (.wide .umulWide64 lo hi x (← emitConst m) noReg)
  let q ← aluImm .lshr64 hi k.toUInt32
  let prod ← if d < 0x80000000 then aluImm .mul64 q d.toUInt32
    else do emitRawPrim .mul q (← emitConst d)
  emitRawPrim .sub64 x prod

private def sum (a b : AnfAtom) : LowerM VReg := do
  match a, b with
  | .scalar n, x | x, .scalar n =>
    if n < 0x80000000 then return ← aluImm .add64 (← resolveWord true x) n.toUInt32
  | _, _ => pure ()
  emitRawPrim .add (← resolveWord true a) (← resolveWord true b)

private def inputs? (op : NumOp) (xs : List AnfAtom) :
    Option (AnfAtom × Option AnfAtom × UInt64) :=
  match op, xs with
  | .addMod, [a,b,.scalar d] => some (a,some b,d)
  | .mod, [a,.scalar d] => some (a,none,d)
  | _, _ => none

private def narrow : AnfAtom → Bool
  | .scalar n => n < 2^62
  | .var _ => true

/-- A Boolean case split sometimes contains an extra test against true.
    Only expose it if the two intermediate binders die at the branch. -/
private def arms? (v : Nat) : AnfExp → Option (AnfExp × AnfExp)
  | .ifScalar (.var c) y n => do
    guard (c == v && !expMentionsVar v y && !expMentionsVar v n)
    return (y,n)
  | .letVal u (.prim .eq (.var b) (.scalar 1)) (.ifScalar (.var c) y n) _ => do
    guard (b == v && c == u && !expMentionsVar v y && !expMentionsVar v n &&
      !expMentionsVar u y && !expMentionsVar u n)
    return (y,n)
  | _ => none

private def retain (dups : List AnfVar) : LowerM Unit := do
  for v in dups do
    if !(← get).bindings.scalars.contains v then
      let _ ← emitCallSlot runtimeDupIdx [← resolveAtom (.var v)]

private def numeric? (e : AnfExp) :=
  match e with
  | .letVal x (.runtimeCall (.numeric op) args) b _ => some ([],x,op,args,b)
  | _ => guardedNumeric? e

/-- Keep both tagged operands until the branch. The runtime comparison
    returns false as 1 and true as 3. Passing a constant left operand on
    that edge lets the same comparison consume either representation. -/
def comparison? (e : AnfExp) : LowerM (Option (AnfExp × Option VReg)) := do
  let some (dups,c,op,[.var a,.var b],body) := numeric? e | return none
  let cc ← match op with
    | .lt => pure CmpCond.ult
    | .le => pure CmpCond.ule
    | .eq => pure CmpCond.eq
    | _ => return none
  if (← get).baseFuncs < NumLayout.count then return none
  let some (yes,no) := arms? c body | return none
  let x ← resolveAtom (.var a)
  let y ← resolveAtom (.var b)
  let (cold,_,ct,co,cn) ← allocBlockHeader []
  let (done,rs,t,o,k) ← allocBlockHeader [a,b]
  let (off,n) ← pushArgRegs [x,y]
  let ok ← aluImm .and64 (← emitRawPrim .bitAnd x y) 1
  sealAllocatedBlock (.brCond ok done off n cold 0 0 (← get).liveTok)
  startAllocatedBlock cold [] [] ct co cn
  retain dups
  let flag ← emitCallSlot (NumLayout.index op) [x,y]
  let (off,n) ← pushArgRegs [← emitConst (if op == .lt then 1 else 3),flag]
  sealAllocatedBlock (.br done off n (← get).liveTok)
  startAllocatedBlock done [] rs t o k
  let test ← freshVReg
  emitSlot (.cmp cc false test rs[0]! rs[1]!)
  return some (.ifScalar (.var c) yes no, some test)

/-- A nonzero literal small modulus bounds the result on both edges,
    including for multi-limb dividends. -/
private def residueTest (x : Nat) (body : AnfExp) : AnfExp := Id.run do
  let .letVal c (.runtimeCall (.numeric .eq) [.var v,.scalar n]) tail rep := body | return body
  if v != x || n ≥ 2^62 then return body
  let some (y,z) := arms? c tail | return body
  return .letVal c (.prim .eq (.var x) (.scalar n)) (.ifScalar (.var c) y z) rep

private structure Digit where
  dst : AnfVar
  src : AnfVar
  dupCount : Nat
  divisor : UInt64
  shift : Nat
  isRem : Bool

private def digit? (e : AnfExp) : Option (Digit × AnfExp) := do
  let (dups,x,op,[.var a,.scalar d],body) ← numeric? e | none
  guard ((op == .div || op == .mod) && d < 2^62)
  let k ← pow2Shift? d
  return (⟨x,a,dups.length,d,k,op == .mod⟩,body)

private def digits (base : Nat) (e : AnfExp) : List Digit × AnfExp := Id.run do
  let mut rest := e
  let mut result := []
  let mut seen := [base]
  for _ in [:8] do
    let some (d,b) := digit? rest | break
    if !seen.contains d.src || seen.contains d.dst then break
    seen := d.dst :: seen
    result := d :: result
    rest := b
  return (result.reverse,rest)

/-- Share one tag check and one decode across a sequence of shifts and
    masks derived from one input. Keep intermediates raw in the fast arm.
    The boxed arm replays every owned operation in source order. -/
private def digitValues (ds : List Digit) (live : List Nat) (base : Nat) (word : VReg) (fast : Bool) :
    LowerM (List VReg) := do
  let first ← if fast then aluImm .lshr64 word 1 else pure word
  let mut env := [(base,first)]
  for d in ds do
    let src := (env.lookup d.src).getD noReg
    let r ← if fast then
        emitPow2 (if d.isRem then .mod else .div) src d.shift
      else do
        for _ in [:d.dupCount] do
          let _ ← emitCallSlot runtimeDupIdx [src]
        let op := if d.isRem then NumOp.mod else NumOp.div
        emitCallSlot (NumLayout.index op) [src,← emitConst (tagScalar d.divisor)]
    env := (d.dst,r) :: env
  let rs := live.map fun v => (env.lookup v).getD noReg
  if fast then rs.mapM emitTag else pure rs

def digits? (e : AnfExp) : LowerM (Option AnfExp) := do
  let some (first,tail) := digit? e | return none
  if (digit? tail).isNone || (← get).baseFuncs < NumLayout.count then return none
  let (ds,rest) := digits first.src e
  if ds.length < 2 then return none
  let vars := (ds.map (·.dst)).filter (expMentionsVar · rest)
  let x ← resolveAtom (.var first.src)
  let (cold,_,ct,co,cn) ← allocBlockHeader []
  let (done,rs,t,o,n) ← allocBlockHeader vars
  let (off,count) ← pushArgRegs (← digitValues ds vars first.src x true)
  sealAllocatedBlock (.brCond (← aluImm .and64 x 1) done off count cold 0 0 (← get).liveTok)
  startAllocatedBlock cold [] [] ct co cn
  let (off,count) ← pushArgRegs (← digitValues ds vars first.src x false)
  sealAllocatedBlock (.br done off count (← get).liveTok)
  startAllocatedBlock done vars rs t o n
  return some rest

/-- All actuals are owned. The only removed retains target immediate
    operands, since every nonliteral actual participates in the tag test.
    The residue fits even if the sum itself exceeds the small Nat limit. -/
def residue? (e : AnfExp) : LowerM (Option AnfExp) := do
  let some (dups,x,op,args,body) := numeric? e | return none
  let some (a,b,d) := inputs? op args | return none
  if d == 0 || !args.all narrow || (← get).baseFuncs < NumLayout.count then return none
  let mut guardWord := none
  for arg in args do
    if let .var _ := arg then
      let r ← resolveAtom arg
      guardWord ← match guardWord with
        | some t => do pure (some (← emitRawPrim .bitAnd t r))
        | none => pure (some r)
  let some word := guardWord | return none
  let candidate ← match b, pow2Shift? d with
    | none, some k => emitPow2 .mod (← resolveAtom a) (k+1)
    | _, _ => do
      let raw ← match b with
        | some y => sum a y
        | none => resolveWord true a
      emitTag (← remainder raw d)
  let (cold,_,ct,co,cn) ← allocBlockHeader []
  let (done,rs,t,o,n) ← allocBlockHeader [x]
  let (off,count) ← pushArgRegs [candidate]
  let ok ← aluImm .and64 word 1
  sealAllocatedBlock (.brCond ok done off count cold 0 0 (← get).liveTok)
  startAllocatedBlock cold [] [] ct co cn
  retain dups
  let slow ← emitCallSlot (NumLayout.index op) (← args.mapM resolveAtom)
  let (off,count) ← pushArgRegs [slow]
  sealAllocatedBlock (.br done off count (← get).liveTok)
  startAllocatedBlock done [x] rs t o n
  return some (residueTest x body)

private def aboveOne (r : VReg) : LowerM VReg := do
  let c ← freshVReg
  emitSlot (.cmp .ugt false c r (← emitConst 1))
  return c

/-- Match a consuming natural-number case split after RC elaboration.
    The speculative predecessor is dead on the zero edge. Keep the original
    comparison, including the retain, and conditional subtraction for boxes.
    Both edges present a word greater than one exactly on the successor arm. -/
def countdown? (e : AnfExp) : LowerM (Option (AnfExp × Option VReg)) := do
  let .dup i (.letVal c (.runtimeCall (.numeric op) args) body _) := e | return none
  let matched := match op, args with
    | .lt, [.scalar 0,.var n] | .eq, [.var n,.scalar 0] | .eq, [.scalar 0,.var n] => i == n
    | _, _ => false
  if !matched || i == c || (← get).baseFuncs < NumLayout.count then return none
  let some (t,f) := arms? c body | return none
  let (pos,no) := if op == .lt then (t,f) else (f,t)
  let some (dups,p,.sub,[.var m,.scalar 1],yes) := numeric? pos | return none
  if i != m || i == p || p == c || expMentionsVar p no then return none
  let x ← resolveAtom (.var i)
  let pred ← aluImm .sub64 x 2
  let (cold,_,ct,co,cn) ← allocBlockHeader []
  let (step,_,st,so,sn) ← allocBlockHeader []
  let (done,rs,t,o,k) ← allocBlockHeader [c,p]
  let (a,b) ← pushArgRegs [x,pred]
  sealAllocatedBlock (.brCond (← aluImm .and64 x 1) done a b cold 0 0 (← get).liveTok)
  startAllocatedBlock cold [] [] ct co cn
  retain [i]
  let flag ← emitCallSlot (NumLayout.index op) (← args.mapM resolveAtom)
  -- A test for zero takes the opposite arm. Flip only the Boolean payload.
  let flag ← if op == .eq then aluImm .xor64 flag 2 else pure flag
  let (a,b) ← pushArgRegs [flag,flag]
  sealAllocatedBlock (.brCond (← aboveOne flag) step 0 0 done a b (← get).liveTok)
  startAllocatedBlock step [] [] st so sn
  -- A loop may need both n and its predecessor.
  retain dups
  let prev ← emitCallSlot (NumLayout.index .sub) [x,← emitConst 3]
  let (a,b) ← pushArgRegs [flag,prev]
  sealAllocatedBlock (.br done a b (← get).liveTok)
  startAllocatedBlock done [] rs t o k
  bindAnfVar p rs[1]!
  let raw ← aboveOne rs[0]!
  return some (.ifScalar (.var c) yes no,some raw)

end Sinter.Core.NatScalar
