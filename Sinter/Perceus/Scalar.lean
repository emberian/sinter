/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-!
Scalar-region lowering for the tagged ABI. Keep raw registers until a use
observes the high bit, and materialize tagged values only at live exits.
This is separate from pure ANF folding, where literals have all 64 bits.
-/
set_option autoImplicit false

namespace Sinter.Perceus.Scalar

open Sinter.Ir LowerM

def payload (x : UInt64) : UInt64 := x &&& 0x7FFFFFFFFFFFFFFF

private theorem payload_nat (x : UInt64) : (payload x).toNat = x.toNat % 2^63 := by
  rw [payload, UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

private theorem tag_payload (x : UInt64) : tagScalar (payload x) = tagScalar x := by
  have shift : payload x <<< 1 = x <<< 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, payload_nat,
      show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  unfold tagScalar
  rw [shift]

example : untagScalar (tagScalar (0x7FFFFFFFFFFFFFFF + 6)) = 5 := rfl

theorem untag_tag_mask (x : UInt64) :
    untagScalar (tagScalar x) = x &&& 0x7FFFFFFFFFFFFFFF := by
  rw [← tag_payload x]
  exact untagScalar_tagScalar _ (by rw [payload_nat]; exact Nat.mod_lt _ (by decide))

#trjitt_verify_axioms untag_tag_mask

example : untagScalar (tagScalar (evalAnfPrim .lt 8 12)) = 1 := rfl

theorem untag_tag_bool (p : Bool) :
    untagScalar (tagScalar (if p then 1 else 0)) = (if p then 1 else 0) := by
  cases p <;> rfl

#trjitt_verify_axioms untag_tag_bool

example : tagScalar (untagScalar (tagScalar (0x7FFFFFFFFFFFFFFF + 6)) + 37) = tagScalar 42 := rfl

/-- An intermediate carry into bit 63 cannot change the next tagged sum. -/
theorem add_chain (x y : UInt64) :
    tagScalar (untagScalar (tagScalar x) + untagScalar (tagScalar y)) = tagScalar (x + y) := by
  rw [untag_tag_mask, untag_tag_mask]
  change tagScalar (payload x + payload y) = _
  rw [← tag_payload (payload x + payload y), ← tag_payload (x+y)]
  apply congrArg tagScalar
  apply UInt64.toNat_inj.mp
  rw [payload_nat, payload_nat, UInt64.toNat_add, UInt64.toNat_add, payload_nat, payload_nat]
  omega

#trjitt_verify_axioms add_chain

example : tagScalar (untagScalar (tagScalar (0x8000000000000007 * 2)) * 3) = tagScalar 42 := rfl

theorem mul_chain (x y : UInt64) :
    tagScalar (untagScalar (tagScalar x) * untagScalar (tagScalar y)) = tagScalar (x * y) := by
  rw [untag_tag_mask, untag_tag_mask]
  change tagScalar (payload x * payload y) = _
  rw [← tag_payload (payload x * payload y), ← tag_payload (x*y)]
  apply congrArg tagScalar
  apply UInt64.toNat_inj.mp
  rw [payload_nat, payload_nat, UInt64.toNat_mul, UInt64.toNat_mul, payload_nat, payload_nat,
    Nat.mod_mod_of_dvd _ (by decide : 2^63 ∣ (2^64 : Nat)),
    Nat.mod_mod_of_dvd _ (by decide : 2^63 ∣ (2^64 : Nat))]
  exact (Nat.mul_mod _ _ _).symm

#trjitt_verify_axioms mul_chain

example : (untagScalar (tagScalar 0x1234AB) &&& 0xFF) &&& 0xFFFF = 0xAB := rfl

theorem mask_chain (x a b : UInt64) (h : a &&& b = a) : (x &&& a) &&& b = x &&& a := by
  apply UInt64.eq_of_toBitVec_eq
  exact (BitVec.and_assoc x.toBitVec a.toBitVec b.toBitVec).trans
    (congrArg (fun y => x.toBitVec &&& y.toBitVec) h)

#trjitt_verify_axioms mask_chain


/-! Values with width 64 may carry an extra high bit. The low 63 bits are
always the payload. Unsigned comparison, subtraction, division and logical
right shift must consume exact payloads. -/

private inductive Raw where
  | lit (x : UInt64)
  | reg (r : VReg) (width : Nat)
  deriving Inhabited

private def Raw.width : Raw → Nat
  | .lit n => if n < 256 then 8 else if n < 65536 then 16 else if n < 4294967296 then 32 else 63
  | .reg _ w => w

private structure Region where
  values : List (AnfVar × Raw) := []
  pending : List AnfVar := []
  constants : List (UInt64 × VReg) := []
  masked : List (VReg × VReg) := []

private abbrev M := StateT Region LowerM

private def findRaw (s : Region) (x : AnfVar) :=
  (s.values.find? (fun p => p.1 == x)).map Prod.snd

/-- Reuse the first dominating materialization. Only entry constants survive the region. -/
private def constant (x : UInt64) : M VReg := do
  if let some (_,r) := (← get).constants.find? (fun p => p.1 == x) then
    return r
  let r ← liftM (emitConst x)
  modify fun s => { s with constants := (x,r) :: s.constants }
  return r

private def read (a : AnfAtom) : M Raw := do
  match a with
  | .scalar n => return .lit (payload n)
  | .var x =>
    if let some v := findRaw (← get) x then return v
    let tagged ← liftM (resolveAtom a)
    let r ← liftM (freshVReg .i64)
    liftM (emitSlot (.aluImm .lshr64 r tagged 1))
    let v := Raw.reg r 63
    modify fun s => { s with values := (x,v) :: s.values }
    return v

private def operand (exactPayload : Bool) : Raw → M VReg
  | .lit n => constant n
  | .reg r w => do
    if !exactPayload || w ≤ 63 then return r
    if let some (_,a) := (← get).masked.find? (fun p => p.1 == r) then return a
    let mask ← constant 0x7FFFFFFFFFFFFFFF
    let a ← liftM (freshVReg .i64)
    liftM (emitSlot (.alu .and64 a r mask))
    modify fun s => { s with masked := (r,a) :: s.masked }
    return a

private def maskWidth : AnfPrimOp → Option Nat
  | .mask8 => some 8
  | .mask16 => some 16
  | .mask32 => some 32
  | _ => none

private def resultWidth (op : AnfPrimOp) (a b : Nat) : Nat :=
  match op with
  | .eq | .lt | .le => 1
  | .add => min 64 (1 + max a b)
  | .mul => min 64 (a+b)
  | .shl | .sub64 | .fp _ => 64
  | .bitAnd => min a b
  | .bitOr | .bitXor => max a b
  | .mask8 => 8
  | .mask16 => 16
  | .mask32 => 32
  | _ => 63

def rawAlu? : AnfPrimOp → Option AluOp
  | .add => some .add64
  | .mul => some .mul64
  | .bitAnd => some .and64
  | .bitOr => some .or64
  | .bitXor => some .xor64
  | _ => none

private theorem tag_congr {x y : UInt64} (h : payload x = payload y) :
    tagScalar x = tagScalar y := by
  rw [← tag_payload x, h, tag_payload]

example : (evalAlu .xor64 0x8000000000000028 2).map tagScalar = some (tagScalar 42) := rfl

/-- For every op admitted by the one-slot path, the raw ALU and the
decode/compute/encode sequence agree, including both possible carry bits. -/
theorem raw_alu_chain (op : AnfPrimOp) (alu : AluOp) (x y : UInt64)
    (h : rawAlu? op = some alu) :
    (evalAlu alu x y).map tagScalar =
      some (tagScalar (evalAnfPrim op (untagScalar (tagScalar x)) (untagScalar (tagScalar y)))) := by
  cases op <;> simp [rawAlu?] at h <;> subst alu
  · exact congrArg some (add_chain x y).symm
  · exact congrArg some (mul_chain x y).symm
  all_goals
    simp only [evalAlu, evalAnfPrim, Option.map_some, Option.some.injEq, untag_tag_mask]
    apply tag_congr
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [payload, UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_xor,
      Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases Nat.testBit (0x7FFFFFFFFFFFFFFF : UInt64).toNat i <;> simp

#trjitt_verify_axioms raw_alu_chain

private def primitive (op : AnfPrimOp) (a b : Raw) : M Raw := do
  if let .lit x := a then
    if let .lit y := b then return .lit (payload (evalAnfPrim op x y))
  if let some width := maskWidth op then
    if a.width ≤ width then return a
    let x ← operand false a
    return .reg (← liftM (emitRawPrim op x x)) width
  let width := resultWidth op a.width b.width
  if let some alu := rawAlu? op then
    let (x,y) := match a with | .lit _ => (b,a) | _ => (a,b)
    if let .lit y := y then
      -- SinterSlot.aluImm sign-extends its immediate.
      if y ≤ 0x7FFFFFFF then
        let r ← operand false x
        let d ← liftM (freshVReg .i64)
        liftM (emitSlot (.aluImm alu d r y.toUInt32))
        return .reg d width
  if op == .div || op == .mod then
    if let .lit d := b then
      if let some k := pow2Shift? d then
        return .reg (← liftM (emitPow2 op (← operand true a) k)) width
  let strict := (rawAlu? op).isNone
  let x ← operand strict a
  let y ← operand strict b
  return .reg (← liftM (emitRawPrim op x y)) width

private def defineRaw (x : Nat) (v : Raw) : M Unit :=
  modify fun s => { s with values := (x,v) :: s.values, pending := x :: s.pending }

/-- Return the untouched suffix, including its first non-scalar operation.
Known scalar dup/drop are no-ops. Heap and unknown RC operations end a region. -/
private def consume : AnfExp → M AnfExp
  | .letVal x (.prim op a b) body => do
    let va ← read a
    let vb ← if (maskWidth op).isSome then pure (Raw.lit 0) else read b
    defineRaw x (← primitive op va vb)
    consume body
  | .letVal x (.atom (.scalar v)) body => do
    defineRaw x (.lit (payload v))
    consume body
  | .dup x body => do
    if (findRaw (← get) x).isSome then consume body else pure (.dup x body)
  | .drop x body => do
    if (findRaw (← get) x).isSome then consume body else pure (.drop x body)
  | e => pure e

private def finish (e : AnfExp) : M (AnfExp × Option VReg) := do
  let s ← get
  let cond ← match e with
    | .ifScalar a _ _ => do pure (some (← operand true (← read a)))
    | _ => pure none
  let live (x : Nat) := match e with
    | .ifScalar _ y n => expMentionsVar x y || expMentionsVar x n
    | _ => expMentionsVar x e
  s.pending.forM fun x => do
    if live x then
      match findRaw s x with
      | some (.reg r _) => liftM (bindAnfVar x (← liftM (emitTag r)))
      | some (.lit n) => liftM (bindAnfVar x (← constant (tagScalar n)))
      | none => pure ()
  return (e,cond)

/-- Hoist at most four non-immediate literals used in join targets. Their
registers are defined in the function entry, which dominates every backedge. -/
private def collectLiteral (op : AnfPrimOp) (n : UInt64) (acc : List UInt64) :=
  let x := payload n
  if acc.length < 4 && (rawAlu? op).isSome && x > 0x7FFFFFFF && !acc.contains x then
    x :: acc
  else acc

mutual
private def invariants (inJoin : Bool) : AnfExp → List UInt64 → List UInt64
  | .letVal _ rhs b, acc =>
    let next := if !inJoin then acc else match rhs with
      | .prim op (.var _) (.scalar n) | .prim op (.scalar n) (.var _) => collectLiteral op n acc
      | _ => acc
    invariants inJoin b next
  | .jp _ _ t b, acc => invariants inJoin b (invariants true t acc)
  | .ifScalar _ t f, acc => invariants inJoin f (invariants inJoin t acc)
  | .cases _ alts d, acc =>
    altInvariants inJoin alts (match d with | some b => invariants inJoin b acc | none => acc)
  | .dup _ b, acc | .drop _ b, acc | .dropReuse _ b, acc | .reset _ _ _ _ b, acc =>
    invariants inJoin b acc
  | _, acc => acc

private def altInvariants (inJoin : Bool) : List AnfAlt → List UInt64 → List UInt64
  | [], acc => acc
  | .mk _ _ _ b :: rest, acc => altInvariants inJoin rest (invariants inJoin b acc)
end

private def seed (e : AnfExp) : LowerM (List (UInt64 × VReg)) := do
  if let some cs := (← get).scalarPool then return cs
  let cs ← (invariants false e []).mapM fun n => do
    let r ← emitConst n
    return (n,r)
  modify fun s => { s with scalarPool := some cs }
  return cs

/-- Leave mixed arithmetic in the raw region. A chain with only
    tag-preserving operations can consume the incoming words directly. -/
private def taggedExit : AnfExp → Bool
  | .letVal _ (.prim op _ _) rest =>
    match op with
    | .add | .bitAnd | .bitXor | .bitOr | .sub => taggedExit rest
    | .eq | .lt | .le => true
    | _ => false
  | .dup _ b | .drop _ b => taggedExit b
  | _ => true

def fuse : PrefixLowering := fun e => do
  let cs ← seed e
  if let .letVal x (.prim op a b) rest := e then
    if op == .eq || op == .lt || op == .le then
      if let .ifScalar (.var c) yes no := rest then
        if c == x && !expMentionsVar x yes && !expMentionsVar x no then
          let cond ← emitRawPrim op (← resolveAtom a) (← resolveAtom b)
          return (rest, some cond)
    if let (.var u, .var v) := (a,b) then
      if taggedExit e then
        -- Like `read` in a raw region, record that the primitive consumed
        -- scalar operands. Their elaborated dup/drop operations are inert.
        modify fun s => { s with scalarVars := u :: v :: s.scalarVars }
        return (e,none)
  let (r,_) ← (consume e >>= finish).run { constants := cs }
  return r

def lower (m : AnfModule) (runtimeFuncs : Array SinterFunc := #[]) (fuel : Nat := 512) :
    SinterModule :=
  lowerAnfToSinterModule m runtimeFuncs fuel fuse


/-! Concrete slab and execution witnesses. The unfused and fused paths both run
the actual Perceus pass. Count slots after encoding, including observe and ret. -/

def chain : AnfModule :=
  let body : AnfExp :=
    .letVal 1 (.prim .add (.scalar 3) (.scalar 4)) (
    .letVal 2 (.prim .add (.var 0) (.var 1)) (
    .letVal 3 (.prim .mul (.var 2) (.scalar 2)) (
    .letVal 4 (.prim .mask8 (.var 3) (.scalar 0)) (
    .letVal 5 (.prim .mask16 (.var 4) (.scalar 0)) (
    .letVal 6 (.prim .mask32 (.var 5) (.scalar 0)) (
    .ret (.var 6)))))))
  ⟨[{ name := "chain", params := [(0,.owned)], body }],0⟩

def overflow : AnfModule :=
  let body : AnfExp :=
    .letVal 1 (.prim .add (.var 0) (.scalar 1)) (
    .letVal 2 (.prim .eq (.var 1) (.scalar 0)) (
    .ifScalar (.var 2) (.ret (.scalar 42)) (.ret (.scalar 0))))
  ⟨[{ name := "overflow", params := [(0,.owned)], body }],0⟩

def runWord (m : SinterModule) (x : UInt64) : Option UInt64 :=
  match evalModule 256 m [tagScalar x] #[] with
  | some (.returned y _ _) => some y
  | _ => none

def slots (m : SinterModule) : Nat :=
  m.funcs.toList.foldl (fun s d => s+d.numOps.toNat) 0

def original (m : AnfModule) := lowerAnfToSinterModule (perceusCompileModule m)
def fused (m : AnfModule) := lower (perceusCompileModule m)

set_option maxRecDepth 8192 in
example : slots (original chain) = 32 := by decide +kernel

set_option maxRecDepth 8192 in
theorem chain_slots :
    slots (original chain) = 32 ∧ slots (fused chain) = 8 ∧
    checkModuleWf (fused chain) = true ∧
    ((fused chain).funcs[0]?.bind (·.decodeAllSlots)) =
      some [.observePt 100 1, .aluImm .lshr64 2 0 1, .aluImm .add64 3 2 7,
        .aluImm .mul64 4 3 2, .aluImm .and64 5 4 255, .aluImm .shl64 6 5 1,
        .aluImm .or64 7 6 1, .ret .i64 7 1] := by decide +kernel

#trjitt_verify_axioms chain_slots

set_option maxRecDepth 16384 in
example : runWord (fused chain) 14 = some (tagScalar 42) := by decide +kernel

set_option maxRecDepth 32768 in
theorem chain_execution :
    runWord (original chain) 14 = some (tagScalar 42) ∧
    runWord (fused chain) 14 = some (tagScalar 42) ∧
    runWord (original overflow) 0x7FFFFFFFFFFFFFFF = some (tagScalar 42) := by decide +kernel

#trjitt_verify_axioms chain_execution

set_option maxRecDepth 16384 in
/-- #tooth. Retaining bit 63 during equality would take the wrong arm. -/
theorem tooth_high_bit :
    evalAnfPrim .eq (0x7FFFFFFFFFFFFFFF + 1) 0 = 0 ∧
    runWord (fused overflow) 0x7FFFFFFFFFFFFFFF = some (tagScalar 42) ∧
    runWord (fused overflow) 0x7FFFFFFFFFFFFFFE = some (tagScalar 0) ∧
    checkModuleWf (fused overflow) = true := by decide +kernel

#trjitt_verify_axioms tooth_high_bit

def loop : AnfModule :=
  let step : AnfExp :=
    .letVal 3 (.prim .add (.var 1) (.scalar 0x100000000)) (
      .ifScalar (.var 2) (.jmp 10 [.var 3,.scalar 0]) (.ret (.var 3)))
  let body := AnfExp.jp 10 [1,2] step (.jmp 10 [.var 0,.scalar 1])
  ⟨[{ name := "loop", params := [(0,.owned)], body }],0⟩

private def literalCounts (m : SinterModule) (n : UInt64) : Option (List Nat) := do
  let f ← m.funcs[0]?
  let blocks ← f.blockSlices
  return blocks.toList.map fun ss => ss.foldl (fun k sl => match sl with
    | .const64 _ _ v => if v == n then k+1 else k
    | _ => k) 0

example : evalPureModule 32 loop [.scalar 42] = some (.scalar 0x20000002A) := rfl

set_option maxRecDepth 32768 in
theorem loop_hoist :
    checkModuleWf (fused loop) = true ∧
    literalCounts (fused loop) 0x100000000 = some [1,0,0,0] ∧
    runWord (fused loop) 42 = some (tagScalar 0x20000002A) := by decide +kernel

#trjitt_verify_axioms loop_hoist

end Sinter.Perceus.Scalar
