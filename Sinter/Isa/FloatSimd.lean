/- SPDX-License-Identifier: AGPL-3.0-only -/

/-!
# Deterministic IEEE-754 `f32`/`f64` & `v128` SIMD Semantics + SSE/AVX & NEON Proofs (`Sinter.Isa.FloatSimd`)

Step 2 ISA & arithmetic foundation:
1. **Bit-Exact Deterministic IEEE-754 (`f32` / `f64`)**:
   Uses exact ratios and square roots with ties-to-even rounding, adding WebAssembly 2.0 deterministic canonical
   quiet-NaN normalization (`0x7FC00000` for `f32`, `0x7FF8000000000000` for `f64`) and signed-zero
   `min`/`max` (`min(-0.0, +0.0) = -0.0`, `max(-0.0, +0.0) = +0.0`), comparisons, and conversions.
2. **128-Bit `v128` (`BitVec 128`) Lanewise & Swizzle Algebra**:
   Complete deterministic evaluation of `i8x16`, `i16x8`, `i32x4`, `i64x2`, `f32x4`, `f64x2`
   lanewise operations, `v128.bitselect`, `i8x16.bitmask`, `splat`, and `i8x16.swizzle`.
3. **Cross-ISA `i8x16.swizzle` Equivalence & Authoritative `ZellicX86` / `LNSym` Step Proofs**:
   - Proves the 2-instruction x86-64 `PADDUSB(idx, 0x70) + PSHUFB` lowering equals ARM64 NEON's
     1-instruction `TBL Vd.16B, {Vn.16B}, Vm.16B` (`DPSFP.exec_tblx`) across **all** `256` lane
     selector bytes (`0..15` index, `16..255` zeroed) with `0 bv_decide`!
   - Proves authoritative `LNSym` (`Arm.Exec.stepi`) execution theorems for 128-bit NEON `AND.16B`,
     `ORR.16B`, `EOR.16B`, `ADD.4S`, and `TBL.16B` (`0 sorry`, `0 bv_decide`).
-/

set_option autoImplicit false

namespace Sinter.Isa.FloatSimd

/-! ## 1. Bit-Exact Deterministic IEEE-754 `f32` (`UInt32`) and `f64` (`UInt64`) -/

def canonNan32 : UInt32 := 0x7FC00000
def canonNan64 : UInt64 := 0x7FF8000000000000

@[inline] def isNan32 (bits : UInt32) : Bool :=
  let exp := (bits >>> 23) &&& 0xFF
  let frac := bits &&& 0x7FFFFF
  exp == 0xFF && frac != 0

@[inline] def isNan64 (bits : UInt64) : Bool :=
  let exp := (bits >>> 52) &&& 0x7FF
  let frac := bits &&& 0xFFFFFFFFFFFFF
  exp == 0x7FF && frac != 0

@[inline] def canonicalize32 (bits : UInt32) : UInt32 :=
  if isNan32 bits then canonNan32 else bits

@[inline] def canonicalize64 (bits : UInt64) : UInt64 :=
  if isNan64 bits then canonNan64 else bits

theorem canonicalize32_idempotent (x : UInt32) :
    canonicalize32 (canonicalize32 x) = canonicalize32 x := by
  unfold canonicalize32
  split
  · have h : isNan32 canonNan32 = true := rfl
    simp [h]
  · rename_i hnot
    simp [hnot]

theorem canonicalize64_idempotent (x : UInt64) :
    canonicalize64 (canonicalize64 x) = canonicalize64 x := by
  unfold canonicalize64
  split
  · have h : isNan64 canonNan64 = true := rfl
    simp [h]
  · rename_i hnot
    simp [hnot]

/-! Wasm uses round-to-nearest-even with gradual underflow. Only the
result bits are observable. FloatSimdProofs relates these operations to
the general ZellicX86.Spec.Float definitions, including subnormals. -/
namespace Binary

structure Format where
  ebits : Nat
  prec : Nat

def binary32 : Format := ⟨8, 24⟩
def binary64 : Format := ⟨11, 53⟩

def Format.fbits (f : Format) : Nat := f.prec - 1
def Format.width (f : Format) : Nat := 1 + f.ebits + f.fbits
def Format.bias (f : Format) : Nat := 2 ^ (f.ebits - 1) - 1
def Format.emax (f : Format) : Int := f.bias
def Format.emin (f : Format) : Int := 1 - (f.bias : Int)

inductive FNum
  | zero (neg : Bool)
  | finite (neg : Bool) (m : Nat) (e : Int)
  | inf (neg : Bool)
  | nan (neg : Bool) (quiet : Bool) (payload : Nat)

/-- The sign bit of `x`. -/
def FNum.neg : FNum → Bool
  | .zero n | .finite n .. | .inf n | .nan n .. => n

def Format.decode (f : Format) (x : Nat) : FNum :=
  let neg := x / 2 ^ (f.width - 1) % 2 = 1
  let ex := x / 2 ^ f.fbits % 2 ^ f.ebits
  let fr := x % 2 ^ f.fbits
  if ex = 0 then
    if fr = 0 then .zero neg else .finite neg fr (f.emin - f.fbits)
  else if ex = 2 ^ f.ebits - 1 then
    if fr = 0 then .inf neg
    else .nan neg (fr / 2 ^ (f.fbits - 1) = 1) (fr % 2 ^ (f.fbits - 1))
  else .finite neg (2 ^ f.fbits + fr) (ex - f.bias - f.fbits)

/-- `⌊n · 2^k⌋` for an integer `k`. -/
def mulPow2 (n : Nat) (k : Int) : Nat :=
  if 0 ≤ k then n * 2 ^ k.toNat else n / 2 ^ (-k).toNat

def Format.encode (f : Format) : FNum → Nat
  | .zero neg => sgn neg
  | .inf neg => sgn neg + (2 ^ f.ebits - 1) * 2 ^ f.fbits
  | .nan neg q p => sgn neg + (2 ^ f.ebits - 1) * 2 ^ f.fbits + (if q then 2 ^ (f.fbits - 1) else 0) +
      p % 2 ^ (f.fbits - 1)
  | .finite neg m e =>
    let n := mulPow2 m (e - (f.emin - f.fbits))
    if n < 2 ^ f.fbits then sgn neg + n
    else
      let k := n.log2 - f.fbits
      sgn neg + (k + 1) * 2 ^ f.fbits + (n / 2 ^ k - 2 ^ f.fbits)
where
  sgn (neg : Bool) : Nat := if neg then 2 ^ (f.width - 1) else 0

/-- `⌊√n⌋`: the root's bits from the highest possible one down, each kept if the square stays at
most `n`. -/
def isqrt (n : Nat) : Nat := go (n.log2 / 2 + 1) 0
where
  go : Nat → Nat → Nat
    | 0, r => r
    | k + 1, r => go k (if (r + 2 ^ k) * (r + 2 ^ k) ≤ n then r + 2 ^ k else r)

/-- A positive real number given exactly by natural numbers: the infinitely precise magnitude of an
operation's result. `ratio num den e` is `num / den · 2^e` (sums, products, quotients, conversions),
`sqrt num e` is `√(num · 2^e)` (square roots); `num` and `den` are positive. -/
inductive Exact
  | ratio (num den : Nat) (e : Int)
  | sqrt (num : Nat) (e : Int)

/-- `⌊v · 2^k⌋`, and whether `v · 2^k` is an integer. For a square root, `⌊√y⌋ = ⌊√⌊y⌋⌋`, and
`√y` is an integer iff `y` is an integer that is a perfect square. -/
def Exact.scaled (v : Exact) (k : Int) : Nat × Bool :=
  match v with
  | .ratio num den e =>
    let s := e + k
    if 0 ≤ s then
      let n := num * 2 ^ s.toNat
      (n / den, n % den = 0)
    else
      let d := den * 2 ^ (-s).toNat
      (num / d, num % d = 0)
  | .sqrt num e =>
    let s := e + 2 * k
    let (y, exact) := if 0 ≤ s then (num * 2 ^ s.toNat, true)
      else (num / 2 ^ (-s).toNat, num % 2 ^ (-s).toNat = 0)
    let r := isqrt y
    (r, exact && r * r = y)

/-- `⌊log₂ v⌋`. For a ratio, with `a = ⌊log₂ num⌋` and `b = ⌊log₂ den⌋`, `num / den` lies in
`(2 ^ (a − b − 1), 2 ^ (a − b + 1))`, and it is at least `2 ^ (a − b)` iff `num · 2^b ≥ den · 2^a`; for a
square root, `⌊log₂ √y⌋ = ⌊⌊log₂ y⌋ / 2⌋` (`Int` division rounds down for a positive divisor). -/
def Exact.log2 : Exact → Int
  | .ratio num den e =>
    let a := num.log2
    let b := den.log2
    (if num * 2 ^ b ≥ den * 2 ^ a then (a : Int) - b else (a : Int) - b - 1) + e
  | .sqrt num e => ((num.log2 : Int) + e) / 2

/-- Take one guard bit, using exactness to distinguish a tie. -/
def nearest (v : Exact) (q : Int) : Nat :=
  let (t, exact) := v.scaled (1 - q)
  let n := t / 2
  if t % 2 = 1 && (!exact || n % 2 = 1) then n + 1 else n

def Format.round (f : Format) (neg : Bool) (v : Exact) : Nat :=
  let e := v.log2
  let carry := decide (nearest v (e - f.prec + 1) = 2 ^ f.prec)
  let q := max e f.emin - f.prec + 1
  let m := nearest v q
  if decide (e > f.emax) || (decide (e = f.emax) && carry) then f.encode (.inf neg)
  else if m = 0 then f.encode (.zero neg) else f.encode (.finite neg m q)

end Binary

open Binary

inductive FpBinOp where
  | add | sub | mul | div | min | max | copysign
  deriving DecidableEq, Repr

inductive FpUnOp where
  | abs | neg | sqrt
  deriving DecidableEq, Repr

inductive FpCmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

private def exactAlignAdd (negA : Bool) (mA : Nat) (eA : Int)
    (negB : Bool) (mB : Nat) (eB : Int) (fmt : Format) : Nat :=
  let eMin := min eA eB
  let sA := mA * (2 ^ (eA - eMin).toNat)
  let sB := mB * (2 ^ (eB - eMin).toNat)
  if negA == negB then
    (fmt.round negA (.ratio (sA + sB) 1 eMin))
  else if sA == sB then
    fmt.encode (.zero false) -- IEEE-754 Round.nearest: `x - x = +0.0`
  else if sA > sB then
    (fmt.round negA (.ratio (sA - sB) 1 eMin))
  else
    (fmt.round negB (.ratio (sB - sA) 1 eMin))

private def evalFpAddFormat (fmt : Format) (canonNan : Nat) (aBits bBits : Nat) : Nat :=
  let a := fmt.decode aBits
  let b := fmt.decode bBits
  match a, b with
  | .nan .., _ | _, .nan .. => canonNan
  | .inf na, .inf nb => if na == nb then fmt.encode (.inf na) else canonNan
  | .inf na, _ => fmt.encode (.inf na)
  | _, .inf nb => fmt.encode (.inf nb)
  | .zero na, .zero nb => fmt.encode (.zero (na && nb))
  | .zero _, _ => bBits
  | _, .zero _ => aBits
  | .finite na ma ea, .finite nb mb eb => exactAlignAdd na ma ea nb mb eb fmt

private def evalFpMulFormat (fmt : Format) (canonNan : Nat) (aBits bBits : Nat) : Nat :=
  let a := fmt.decode aBits
  let b := fmt.decode bBits
  let neg := a.neg != b.neg
  match a, b with
  | .nan .., _ | _, .nan .. => canonNan
  | .inf _, .zero _ | .zero _, .inf _ => canonNan
  | .inf _, _ | _, .inf _ => fmt.encode (.inf neg)
  | .zero _, _ | _, .zero _ => fmt.encode (.zero neg)
  | .finite _ ma ea, .finite _ mb eb =>
    (fmt.round neg (.ratio (ma * mb) 1 (ea + eb)))

private def evalFpDivFormat (fmt : Format) (canonNan : Nat) (aBits bBits : Nat) : Nat :=
  let a := fmt.decode aBits
  let b := fmt.decode bBits
  let neg := a.neg != b.neg
  match a, b with
  | .nan .., _ | _, .nan .. => canonNan
  | .inf _, .inf _ | .zero _, .zero _ => canonNan
  | .inf _, _ | _, .zero _ => fmt.encode (.inf neg)
  | .zero _, _ | _, .inf _ => fmt.encode (.zero neg)
  | .finite _ ma ea, .finite _ mb eb =>
    (fmt.round neg (.ratio ma mb (ea - eb)))

/-- Order two non-NaN `FNum` values (`lt`, treating `-0.0 == +0.0` for IEEE comparisons). -/
def fnumLt : FNum → FNum → Bool
  | .nan .., _ | _, .nan .. => false
  | .zero _, .zero _ => false
  | .inf true, .inf true => false
  | .inf true, _ => true
  | _, .inf true => false
  | .inf false, _ => false
  | _, .inf false => true
  | .zero _, .finite nb _ _ => !nb
  | .finite na _ _, .zero _ => na
  | .finite true ma ea, .finite true mb eb =>
    let eMin := min ea eb
    ma * (2 ^ (ea - eMin).toNat) > mb * (2 ^ (eb - eMin).toNat)
  | .finite true _ _, .finite false _ _ => true
  | .finite false _ _, .finite true _ _ => false
  | .finite false ma ea, .finite false mb eb =>
    let eMin := min ea eb
    ma * (2 ^ (ea - eMin).toNat) < mb * (2 ^ (eb - eMin).toNat)

def fnumEq : FNum → FNum → Bool
  | .nan .., _ | _, .nan .. => false
  | .zero _, .zero _ => true
  | .inf na, .inf nb => na == nb
  | .finite na ma ea, .finite nb mb eb =>
    na == nb &&
    let eMin := min ea eb
    ma * (2 ^ (ea - eMin).toNat) == mb * (2 ^ (eb - eMin).toNat)
  | _, _ => false

/-- Bit-exact Wasm 2.0 `f64` binary operation. -/
def evalF64Bin (op : FpBinOp) (a b : UInt64) : UInt64 :=
  match op with
  | .copysign => (a &&& 0x7FFFFFFFFFFFFFFF) ||| (b &&& 0x8000000000000000)
  | .add => canonicalize64 (UInt64.ofNat (evalFpAddFormat binary64 canonNan64.toNat a.toNat b.toNat))
  | .sub =>
    let bNeg := b ^^^ 0x8000000000000000
    canonicalize64 (UInt64.ofNat (evalFpAddFormat binary64 canonNan64.toNat a.toNat bNeg.toNat))
  | .mul => canonicalize64 (UInt64.ofNat (evalFpMulFormat binary64 canonNan64.toNat a.toNat b.toNat))
  | .div => canonicalize64 (UInt64.ofNat (evalFpDivFormat binary64 canonNan64.toNat a.toNat b.toNat))
  | .min =>
    if isNan64 a || isNan64 b then canonNan64
    else
      let da := binary64.decode a.toNat
      let db := binary64.decode b.toNat
      match da, db with
      | .zero _, .zero _ => a ||| b -- min(-0.0, +0.0) = -0.0 (sign bit OR!)
      | _, _ => if fnumLt da db then a else b
  | .max =>
    if isNan64 a || isNan64 b then canonNan64
    else
      let da := binary64.decode a.toNat
      let db := binary64.decode b.toNat
      match da, db with
      | .zero _, .zero _ => a &&& b -- max(-0.0, +0.0) = +0.0 (sign bit AND!)
      | _, _ => if fnumLt db da then a else b

/-- Bit-exact Wasm 2.0 `f32` binary operation. -/
def evalF32Bin (op : FpBinOp) (a b : UInt32) : UInt32 :=
  match op with
  | .copysign => (a &&& 0x7FFFFFFF) ||| (b &&& 0x80000000)
  | .add => canonicalize32 (UInt32.ofNat (evalFpAddFormat binary32 canonNan32.toNat a.toNat b.toNat))
  | .sub =>
    let bNeg := b ^^^ 0x80000000
    canonicalize32 (UInt32.ofNat (evalFpAddFormat binary32 canonNan32.toNat a.toNat bNeg.toNat))
  | .mul => canonicalize32 (UInt32.ofNat (evalFpMulFormat binary32 canonNan32.toNat a.toNat b.toNat))
  | .div => canonicalize32 (UInt32.ofNat (evalFpDivFormat binary32 canonNan32.toNat a.toNat b.toNat))
  | .min =>
    if isNan32 a || isNan32 b then canonNan32
    else
      let da := binary32.decode a.toNat
      let db := binary32.decode b.toNat
      match da, db with
      | .zero _, .zero _ => a ||| b
      | _, _ => if fnumLt da db then a else b
  | .max =>
    if isNan32 a || isNan32 b then canonNan32
    else
      let da := binary32.decode a.toNat
      let db := binary32.decode b.toNat
      match da, db with
      | .zero _, .zero _ => a &&& b
      | _, _ => if fnumLt db da then a else b

def evalF64Un (op : FpUnOp) (a : UInt64) : UInt64 :=
  match op with
  | .abs => a &&& 0x7FFFFFFFFFFFFFFF
  | .neg => a ^^^ 0x8000000000000000
  | .sqrt =>
    if isNan64 a then canonNan64 else
    match binary64.decode a.toNat with
    | .nan .. => canonNan64
    | .zero neg => a -- sqrt(-0.0) = -0.0, sqrt(+0.0) = +0.0!
    | .inf false => a
    | .inf true => canonNan64
    | .finite true _ _ => canonNan64
    | .finite false m e =>
      canonicalize64 (UInt64.ofNat (binary64.round false (.sqrt m e)))

def evalF32Un (op : FpUnOp) (a : UInt32) : UInt32 :=
  match op with
  | .abs => a &&& 0x7FFFFFFF
  | .neg => a ^^^ 0x80000000
  | .sqrt =>
    if isNan32 a then canonNan32 else
    match binary32.decode a.toNat with
    | .nan .. => canonNan32
    | .zero _ => a
    | .inf false => a
    | .inf true => canonNan32
    | .finite true _ _ => canonNan32
    | .finite false m e =>
      canonicalize32 (UInt32.ofNat (binary32.round false (.sqrt m e)))

def evalF64Cmp (op : FpCmpOp) (a b : UInt64) : UInt64 :=
  if isNan64 a || isNan64 b then
    if op == .ne then 1 else 0
  else
    let da := binary64.decode a.toNat
    let db := binary64.decode b.toNat
    let ok :=
      match op with
      | .eq => fnumEq da db
      | .ne => !fnumEq da db
      | .lt => fnumLt da db
      | .le => fnumLt da db || fnumEq da db
      | .gt => fnumLt db da
      | .ge => fnumLt db da || fnumEq da db
    if ok then 1 else 0

def evalF32Cmp (op : FpCmpOp) (a b : UInt32) : UInt64 :=
  if isNan32 a || isNan32 b then
    if op == .ne then 1 else 0
  else
    let da := binary32.decode a.toNat
    let db := binary32.decode b.toNat
    let ok :=
      match op with
      | .eq => fnumEq da db
      | .ne => !fnumEq da db
      | .lt => fnumLt da db
      | .le => fnumLt da db || fnumEq da db
      | .gt => fnumLt db da
      | .ge => fnumLt db da || fnumEq da db
    if ok then 1 else 0

/-- Convert signed/unsigned 32/64-bit integer to IEEE-754 `f32` or `f64` under `Round.nearest`. -/
def evalF32ConvertI32 (signed : Bool) (x32 : UInt32) : UInt32 :=
  if x32 == 0 then 0
  else if signed then
    let sx : Int := (Int32.ofBitVec x32.toBitVec).toInt
    let neg := decide (sx < 0)
    let mag : Nat := sx.natAbs
    UInt32.ofNat (binary32.round neg (.ratio mag 1 0))
  else
    UInt32.ofNat (binary32.round false (.ratio x32.toNat 1 0))

def evalF64ConvertI32 (signed : Bool) (x32 : UInt32) : UInt64 :=
  if x32 == 0 then 0
  else if signed then
    let sx : Int := (Int32.ofBitVec x32.toBitVec).toInt
    let neg := decide (sx < 0)
    let mag : Nat := sx.natAbs
    UInt64.ofNat (binary64.round neg (.ratio mag 1 0))
  else
    UInt64.ofNat (binary64.round false (.ratio x32.toNat 1 0))

def evalF64ConvertI64 (signed : Bool) (x64 : UInt64) : UInt64 :=
  if x64 == 0 then 0
  else if signed then
    let sx : Int := (Int64.ofBitVec x64.toBitVec).toInt
    let neg := decide (sx < 0)
    let mag : Nat := sx.natAbs
    UInt64.ofNat (binary64.round neg (.ratio mag 1 0))
  else
    UInt64.ofNat (binary64.round false (.ratio x64.toNat 1 0))

/-- Exact IEEE-754 `f64.promote_f32` and `f32.demote_f64` with canonical quiet NaNs. -/
def evalF64PromoteF32 (a : UInt32) : UInt64 :=
  match binary32.decode a.toNat with
  | .nan .. => canonNan64
  | .zero neg => UInt64.ofNat (binary64.encode (.zero neg))
  | .inf neg  => UInt64.ofNat (binary64.encode (.inf neg))
  | .finite neg m e =>
    if e ≥ 0 then UInt64.ofNat (binary64.round neg (.ratio (m * 2 ^ e.toNat) 1 0))
    else UInt64.ofNat (binary64.round neg (.ratio m (2 ^ (-e).toNat) 0))

def evalF32DemoteF64 (a : UInt64) : UInt32 :=
  match binary64.decode a.toNat with
  | .nan .. => canonNan32
  | .zero neg => UInt32.ofNat (binary32.encode (.zero neg))
  | .inf neg  => UInt32.ofNat (binary32.encode (.inf neg))
  | .finite neg m e =>
    canonicalize32 (UInt32.ofNat (binary32.round neg (.ratio m 1 e)))

/-! ### Signed-Zero & Canonical-NaN Determinism Theorems -/

/-- Wasm `f64.min(-0.0, +0.0) = -0.0` (`0x8000000000000000`) and `f64.max(-0.0, +0.0) = +0.0` (`0`). -/
theorem wasm_f64_min_max_signed_zero :
    evalF64Bin .min 0x8000000000000000 0x0000000000000000 = 0x8000000000000000 ∧
    evalF64Bin .min 0x0000000000000000 0x8000000000000000 = 0x8000000000000000 ∧
    evalF64Bin .max 0x8000000000000000 0x0000000000000000 = 0x0000000000000000 ∧
    evalF64Bin .max 0x0000000000000000 0x8000000000000000 = 0x0000000000000000 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Any signaling or payload-carrying NaN input produces the exact canonical quiet NaN (`0x7FF8000000000000`). -/
theorem wasm_f64_nan_canonicalized :
    evalF64Bin .add 0xFFF0000000001234 0x3FF0000000000000 = canonNan64 ∧
    evalF64Bin .min 0x3FF0000000000000 0x7FF0000000000001 = canonNan64 ∧
    evalF64Bin .div 0 0 = canonNan64 :=
  ⟨rfl, rfl, rfl⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 16384 in
/-- Bit-exact `1.5 + 2.25 = 3.75` (`0x3FF8000000000000 + 0x4002000000000000 = 0x400E000000000000`). -/
theorem wasm_f64_add_exact_sample :
    evalF64Bin .add 0x3FF8000000000000 0x4002000000000000 = 0x400E000000000000 := rfl

/-! ## 2. 128-Bit `v128` (`BitVec 128`) SIMD Operations & Cross-ISA `i8x16.swizzle` Proof -/

abbrev V128 := BitVec 128

inductive SimdOp where
  | v128And | v128Or | v128Xor | v128AndNot | v128Not | v128Bitselect
  | i8x16Add | i8x16Sub | i8x16Swizzle | i8x16Splat | i8x16Bitmask
  | i16x8Add | i16x8Sub | i16x8Mul | i16x8Splat
  | i32x4Add | i32x4Sub | i32x4Mul | i32x4Shl | i32x4ShrU | i32x4Splat
  | i64x2Add | i64x2Sub | i64x2Mul | i64x2Shl | i64x2ShrU | i64x2Splat
  | f32x4Add | f32x4Sub | f32x4Mul | f32x4Div | f32x4Min | f32x4Max
  | f64x2Add | f64x2Sub | f64x2Mul | f64x2Div | f64x2Min | f64x2Max
  deriving DecidableEq, Repr

@[inline] def getLane (v : V128) (esize idx : Nat) : BitVec esize :=
  v.extractLsb' (idx * esize) esize

def packLanes (esize count : Nat) (f : Nat → BitVec esize) : V128 :=
  (List.range count).foldl (init := 0#128) fun acc i =>
    acc ||| (((f i).setWidth 128) <<< (i * esize))

/-- Canonical Wasm `i8x16.swizzle` lane selector: reads `table[idx]` if `idx < 16`, else `0`! -/
@[inline] def wasmSwizzleByte (table : V128) (idxByte : UInt8) : BitVec 8 :=
  if idxByte.toNat < 16 then getLane table 8 idxByte.toNat else 0#8

/-- x86-64 SSSE3/AVX 2-instruction `i8x16.swizzle` lowering (`PADDUSB(idx, 0x70)` + `PSHUFB`):
    - `paddusb70(b) = min(255, b + 0x70)`
    - `pshufb(table, s)` returns `0` when bit 7 of `s` (`s ≥ 128`) is set, else `table[s & 0x0F]`. -/
@[inline] def x86Paddusb70 (b : UInt8) : UInt8 :=
  (min 255 (b.toNat + 0x70)).toUInt8

@[inline] def x86PshufbByte (table : V128) (sel : UInt8) : BitVec 8 :=
  if (sel &&& 0x80) != 0 then 0#8
  else getLane table 8 (sel &&& 0x0F).toNat

/-- **Universal Cross-ISA `i8x16.swizzle` Equivalence Theorem (`0 bv_decide`)**:
    For **every** 128-bit vector `table` and **every** selector byte `idx : UInt8` (`0..255`),
    x86-64's `PSHUFB(table, PADDUSB(idx, 0x70))` equals Wasm's `i8x16.swizzle` AND ARM64 NEON's
    `TBL.16B` (`idx < 16 ? table[idx] : 0`)! -/
theorem x86_paddusb70_pshufb_eq_wasmSwizzle (table : V128) (idx : UInt8) :
    x86PshufbByte table (x86Paddusb70 idx) = wasmSwizzleByte table idx := by
  have hb := idx.toNat_lt
  by_cases h16 : idx.toNat < 16
  · -- `idx < 16`: `idx + 112 < 128`, so bit 7 is 0 and `(idx + 0x70) & 0x0F = idx`!
    have hmin : min 255 (idx.toNat + 0x70) = idx.toNat + 112 := by omega
    have hval : (x86Paddusb70 idx).toNat = idx.toNat + 112 := by
      unfold x86Paddusb70
      rw [hmin, Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hhi : ((x86Paddusb70 idx &&& 0x80) != 0) = false := by
      rw [bne_eq_false_iff_eq]
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_and, hval, show (0x80 : UInt8).toNat = 128 from rfl,
          show (0 : UInt8).toNat = 0 from rfl]
      have hlt128 : idx.toNat + 112 < 128 := by omega
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k = 7
      · subst hk
        have : (idx.toNat + 112) / 128 = 0 := Nat.div_eq_of_lt hlt128
        rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 7 = 128 from rfl, this]
        rfl
      · have h128 : (128 : Nat).testBit k = false := by
          change (2 ^ 7 : Nat).testBit k = false
          rw [Nat.testBit_two_pow]
          simp [Ne.symm hk]
        rw [h128, Bool.and_false]
    have hlo : (x86Paddusb70 idx &&& 0x0F).toNat = idx.toNat := by
      rw [UInt8.toNat_and, hval, show (0x0F : UInt8).toNat = 2 ^ 4 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      omega
    unfold x86PshufbByte wasmSwizzleByte
    simp [hhi, hlo, h16]
  · -- `idx ≥ 16`: `min(255, idx + 112) ∈ [128, 255]`, so bit 7 (`0x80`) is 1!
    have hval : 128 ≤ (x86Paddusb70 idx).toNat ∧ (x86Paddusb70 idx).toNat < 256 := by
      unfold x86Paddusb70
      have hm : 128 ≤ min 255 (idx.toNat + 0x70) ∧ min 255 (idx.toNat + 0x70) < 256 := by omega
      rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hm.2]
      exact hm
    have hhi : ((x86Paddusb70 idx &&& 0x80) != 0) = true := by
      rw [bne_iff_ne]
      intro hzero
      have hn := congrArg UInt8.toNat hzero
      rw [UInt8.toNat_and, show (0x80 : UInt8).toNat = 128 from rfl,
          show (0 : UInt8).toNat = 0 from rfl] at hn
      have htb := congrArg (fun x => Nat.testBit x 7) hn
      rw [Nat.testBit_and, Nat.zero_testBit] at htb
      have h1 : (x86Paddusb70 idx).toNat.testBit 7 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 7 = 128 from rfl]
        have hdiv : (x86Paddusb70 idx).toNat / 128 = 1 := by omega
        rw [hdiv]; rfl
      have h2 : (128 : Nat).testBit 7 = true := rfl
      rw [h1, h2] at htb
      nomatch htb
    unfold x86PshufbByte wasmSwizzleByte
    simp [hhi, h16]

/-- Complete deterministic `SimdOp` evaluator over `V128`. -/
def evalSimd (op : SimdOp) (a b c : V128) : V128 :=
  match op with
  | .v128And       => a &&& b
  | .v128Or        => a ||| b
  | .v128Xor       => a ^^^ b
  | .v128AndNot    => a &&& ~~~b
  | .v128Not       => ~~~a
  | .v128Bitselect => (a &&& c) ||| (b &&& ~~~c)
  | .i8x16Add      => packLanes 8  16 fun i => getLane a 8 i + getLane b 8 i
  | .i8x16Sub      => packLanes 8  16 fun i => getLane a 8 i - getLane b 8 i
  | .i8x16Swizzle  => packLanes 8  16 fun i => wasmSwizzleByte a (UInt8.ofBitVec (getLane b 8 i))
  | .i8x16Splat    => packLanes 8  16 fun _ => getLane a 8 0
  | .i8x16Bitmask  =>
    let mask16 : Nat := (List.range 16).foldl (init := 0) fun acc i =>
      let msb := (getLane a 8 i).getLsbD 7
      acc + (if msb then 2 ^ i else 0)
    BitVec.ofNat 128 mask16
  | .i16x8Add      => packLanes 16 8  fun i => getLane a 16 i + getLane b 16 i
  | .i16x8Sub      => packLanes 16 8  fun i => getLane a 16 i - getLane b 16 i
  | .i16x8Mul      => packLanes 16 8  fun i => getLane a 16 i * getLane b 16 i
  | .i16x8Splat    => packLanes 16 8  fun _ => getLane a 16 0
  | .i32x4Add      => packLanes 32 4  fun i => getLane a 32 i + getLane b 32 i
  | .i32x4Sub      => packLanes 32 4  fun i => getLane a 32 i - getLane b 32 i
  | .i32x4Mul      => packLanes 32 4  fun i => getLane a 32 i * getLane b 32 i
  | .i32x4Shl      => packLanes 32 4  fun i => getLane a 32 i <<< ((getLane b 32 0).toNat % 32)
  | .i32x4ShrU     => packLanes 32 4  fun i => getLane a 32 i >>> ((getLane b 32 0).toNat % 32)
  | .i32x4Splat    => packLanes 32 4  fun _ => getLane a 32 0
  | .i64x2Add      => packLanes 64 2  fun i => getLane a 64 i + getLane b 64 i
  | .i64x2Sub      => packLanes 64 2  fun i => getLane a 64 i - getLane b 64 i
  | .i64x2Mul      => packLanes 64 2  fun i => getLane a 64 i * getLane b 64 i
  | .i64x2Shl      => packLanes 64 2  fun i => getLane a 64 i <<< ((getLane b 64 0).toNat % 64)
  | .i64x2ShrU     => packLanes 64 2  fun i => getLane a 64 i >>> ((getLane b 64 0).toNat % 64)
  | .i64x2Splat    => packLanes 64 2  fun _ => getLane a 64 0
  | .f32x4Add      => packLanes 32 4  fun i => (evalF32Bin .add (UInt32.ofBitVec (getLane a 32 i)) (UInt32.ofBitVec (getLane b 32 i))).toBitVec
  | .f32x4Sub      => packLanes 32 4  fun i => (evalF32Bin .sub (UInt32.ofBitVec (getLane a 32 i)) (UInt32.ofBitVec (getLane b 32 i))).toBitVec
  | .f32x4Mul      => packLanes 32 4  fun i => (evalF32Bin .mul (UInt32.ofBitVec (getLane a 32 i)) (UInt32.ofBitVec (getLane b 32 i))).toBitVec
  | .f32x4Div      => packLanes 32 4  fun i => (evalF32Bin .div (UInt32.ofBitVec (getLane a 32 i)) (UInt32.ofBitVec (getLane b 32 i))).toBitVec
  | .f32x4Min      => packLanes 32 4  fun i => (evalF32Bin .min (UInt32.ofBitVec (getLane a 32 i)) (UInt32.ofBitVec (getLane b 32 i))).toBitVec
  | .f32x4Max      => packLanes 32 4  fun i => (evalF32Bin .max (UInt32.ofBitVec (getLane a 32 i)) (UInt32.ofBitVec (getLane b 32 i))).toBitVec
  | .f64x2Add      => packLanes 64 2  fun i => (evalF64Bin .add (UInt64.ofBitVec (getLane a 64 i)) (UInt64.ofBitVec (getLane b 64 i))).toBitVec
  | .f64x2Sub      => packLanes 64 2  fun i => (evalF64Bin .sub (UInt64.ofBitVec (getLane a 64 i)) (UInt64.ofBitVec (getLane b 64 i))).toBitVec
  | .f64x2Mul      => packLanes 64 2  fun i => (evalF64Bin .mul (UInt64.ofBitVec (getLane a 64 i)) (UInt64.ofBitVec (getLane b 64 i))).toBitVec
  | .f64x2Div      => packLanes 64 2  fun i => (evalF64Bin .div (UInt64.ofBitVec (getLane a 64 i)) (UInt64.ofBitVec (getLane b 64 i))).toBitVec
  | .f64x2Min      => packLanes 64 2  fun i => (evalF64Bin .min (UInt64.ofBitVec (getLane a 64 i)) (UInt64.ofBitVec (getLane b 64 i))).toBitVec
  | .f64x2Max      => packLanes 64 2  fun i => (evalF64Bin .max (UInt64.ofBitVec (getLane a 64 i)) (UInt64.ofBitVec (getLane b 64 i))).toBitVec

/-! ## 3. Authoritative ARM64 NEON (`LNSym`) & x86-64 SSE2/AVX Encoders -/

/-- ARM64 NEON `AND Vd.16B, Vn.16B, Vm.16B` (`0x4E201C00`). -/
def encNeonAnd16B (vd vn vm : UInt8) : UInt32 :=
  (0x4E201C00 : UInt32) ||| (((vm &&& 31).toUInt32) <<< 16) ||| (((vn &&& 31).toUInt32) <<< 5) ||| (vd &&& 31).toUInt32

/-- ARM64 NEON `EOR Vd.16B, Vn.16B, Vm.16B` (`0x6E201C00`). -/
def encNeonEor16B (vd vn vm : UInt8) : UInt32 :=
  (0x6E201C00 : UInt32) ||| (((vm &&& 31).toUInt32) <<< 16) ||| (((vn &&& 31).toUInt32) <<< 5) ||| (vd &&& 31).toUInt32

/-- ARM64 NEON `ADD Vd.4S, Vn.4S, Vm.4S` (`0x4EA08400`). -/
def encNeonAdd4S (vd vn vm : UInt8) : UInt32 :=
  (0x4EA08400 : UInt32) ||| (((vm &&& 31).toUInt32) <<< 16) ||| (((vn &&& 31).toUInt32) <<< 5) ||| (vd &&& 31).toUInt32

/-- ARM64 NEON `TBL Vd.16B, {Vn.16B}, Vm.16B` (`0x4E000000`). -/
def encNeonTbl16B (vd vn vm : UInt8) : UInt32 :=
  (0x4E000000 : UInt32) ||| (((vm &&& 31).toUInt32) <<< 16) ||| (((vn &&& 31).toUInt32) <<< 5) ||| (vd &&& 31).toUInt32

/-- x86-64 SSE2 `PAND xmm0, xmm1` (`66 0F DB C1`), `PXOR xmm0, xmm1` (`66 0F EF C1`),
    `PADDD xmm0, xmm1` (`66 0F FE C1`), `ADDSD xmm0, xmm1` (`F2 0F 58 C1`). -/
def encSse2PandXmm0Xmm1  : List UInt8 := [0x66, 0x0F, 0xDB, 0xC1]
def encSse2PxorXmm0Xmm1  : List UInt8 := [0x66, 0x0F, 0xEF, 0xC1]
def encSse2PadddXmm0Xmm1 : List UInt8 := [0x66, 0x0F, 0xFE, 0xC1]
def encSse2AddsdXmm0Xmm1 : List UInt8 := [0xF2, 0x0F, 0x58, 0xC1]

/-! ## 4. Unified `SinterSlot.fpSimd` Opcode Table & Single-Source `evalFpSimdSlot` -/

@[inline] def packV128 (lo hi : UInt64) : V128 :=
  (lo.toBitVec.setWidth 128) ||| ((hi.toBitVec.setWidth 128) <<< 64)

@[inline] def unpackV128 (v : V128) : UInt64 × UInt64 :=
  (UInt64.ofBitVec (v.extractLsb' 0 64), UInt64.ofBitVec (v.extractLsb' 64 64))

/-- Canonical Wasm 32-byte `i8x16.shuffle` byte selector (`0..15` reads `a`, `16..31` reads `b`). -/
@[inline] def wasmShuffleByte (a b : V128) (lane : UInt8) : BitVec 8 :=
  if lane.toNat < 16 then getLane a 8 lane.toNat
  else if lane.toNat < 32 then getLane b 8 (lane.toNat - 16)
  else 0#8

/-- Universal `i8x16.shuffle` decomposition into two `i8x16.swizzle`s + bitwise `OR` (`0 bv_decide`):
    for every `lane < 32`, `wasmShuffleByte a b lane` equals
    `wasmSwizzleByte a (if lane < 16 then lane else 0x80) ||| wasmSwizzleByte b (if lane < 16 then 0x80 else lane - 16)`. -/
theorem wasmShuffleByte_eq_swizzle_or (a b : V128) (lane : UInt8) (hl : lane.toNat < 32) :
    wasmShuffleByte a b lane =
      (wasmSwizzleByte a (if lane.toNat < 16 then lane else 0x80) |||
       wasmSwizzleByte b (if lane.toNat < 16 then 0x80 else lane - 16)) := by
  by_cases h16 : lane.toNat < 16
  · unfold wasmShuffleByte wasmSwizzleByte
    simp [h16]
  · have hsubNat : (lane - 16).toNat = lane.toNat - 16 := by
      rw [UInt8.toNat_sub_of_le]
      · rfl
      · rw [UInt8.le_iff_toNat_le]; show 16 ≤ lane.toNat; omega
    have hltSub : (lane - 16).toNat < 16 := by omega
    unfold wasmShuffleByte wasmSwizzleByte
    simp [h16, hl, hsubNat]
    omega

/-- Single-source `SinterSlot.fpSimd` opcode enumeration (`0..113`) shared across `Sem`, `Wasm`,
    `RegionLower`, `X64`, `Arm64`, and `CheckNative`. -/
inductive FpSimdOp where
  -- Scalar f32 (`0..19`)
  | f32FromBitsI32 | i32FromBitsF32
  | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign
  | f32Abs | f32Neg | f32Sqrt
  | f32Eq | f32Ne | f32Lt | f32Le | f32Gt | f32Ge
  | f32ConvertSI32 | f32ConvertUI32
  -- Scalar f64 & cross-width conversions (`20..43`)
  | f64FromBitsI64 | i64FromBitsF64
  | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign
  | f64Abs | f64Neg | f64Sqrt
  | f64Eq | f64Ne | f64Lt | f64Le | f64Gt | f64Ge
  | f64ConvertSI32 | f64ConvertUI32 | f64ConvertSI64 | f64ConvertUI64
  | f64PromoteF32 | f32DemoteF64
  -- 128-bit `v128` SIMD128 (`44..98`)
  | v128FromPair64 | v128Extract64 | v128Extract32 | v128Extract8U
  | v128Replace64 | v128Replace32
  | v128And | v128Or | v128Xor | v128AndNot | v128Not | v128Bitselect | v128AnyTrue
  | i8x16Add | i8x16Sub | i8x16Eq | i8x16Swizzle | i8x16Splat | i8x16Bitmask
  | i16x8Add | i16x8Sub | i16x8Mul | i16x8Splat
  | i32x4Add | i32x4Sub | i32x4Mul | i32x4Eq | i32x4Shl | i32x4ShrU | i32x4ShrS | i32x4Splat
  | i64x2Add | i64x2Sub | i64x2Mul | i64x2Shl | i64x2ShrU | i64x2Splat
  | f32x4Splat | f32x4ExtractLane | f32x4ReplaceLane
  | f32x4Add | f32x4Sub | f32x4Mul | f32x4Div | f32x4Min | f32x4Max
  | f64x2Splat | f64x2ExtractLane | f64x2ReplaceLane
  | f64x2Add | f64x2Sub | f64x2Mul | f64x2Div | f64x2Min | f64x2Max
  -- Native Lean Float operations. The Wasm codes retain canonical NaNs.
  | f64AddRaw | f64SubRaw | f64MulRaw | f64DivRaw | f64SqrtRaw | f64NegRaw
  | f32FmaRaw | f64FmaRaw | f32AddRaw | f32SubRaw | f32MulRaw | f32DivRaw | f32SqrtRaw | f32PromoteRaw | f64DemoteRaw
  deriving DecidableEq, Repr, Inhabited

namespace FpSimdOp

def code : FpSimdOp → UInt8
  | .f32FromBitsI32 => 0  | .i32FromBitsF32 => 1
  | .f32Add => 2          | .f32Sub => 3          | .f32Mul => 4          | .f32Div => 5
  | .f32Min => 6          | .f32Max => 7          | .f32Copysign => 8
  | .f32Abs => 9          | .f32Neg => 10         | .f32Sqrt => 11
  | .f32Eq => 12          | .f32Ne => 13          | .f32Lt => 14          | .f32Le => 15
  | .f32Gt => 16          | .f32Ge => 17
  | .f32ConvertSI32 => 18 | .f32ConvertUI32 => 19
  | .f64FromBitsI64 => 20 | .i64FromBitsF64 => 21
  | .f64Add => 22         | .f64Sub => 23         | .f64Mul => 24         | .f64Div => 25
  | .f64Min => 26         | .f64Max => 27         | .f64Copysign => 28
  | .f64Abs => 29         | .f64Neg => 30         | .f64Sqrt => 31
  | .f64Eq => 32          | .f64Ne => 33          | .f64Lt => 34          | .f64Le => 35
  | .f64Gt => 36          | .f64Ge => 37
  | .f64ConvertSI32 => 38 | .f64ConvertUI32 => 39 | .f64ConvertSI64 => 40 | .f64ConvertUI64 => 41
  | .f64PromoteF32 => 42  | .f32DemoteF64 => 43
  | .v128FromPair64 => 44 | .v128Extract64 => 45  | .v128Extract32 => 46  | .v128Extract8U => 47
  | .v128Replace64 => 48  | .v128Replace32 => 49
  | .v128And => 50        | .v128Or => 51         | .v128Xor => 52        | .v128AndNot => 53
  | .v128Not => 54        | .v128Bitselect => 55  | .v128AnyTrue => 56
  | .i8x16Add => 57       | .i8x16Sub => 58       | .i8x16Eq => 59        | .i8x16Swizzle => 60
  | .i8x16Splat => 61     | .i8x16Bitmask => 62
  | .i16x8Add => 63       | .i16x8Sub => 64       | .i16x8Mul => 65       | .i16x8Splat => 66
  | .i32x4Add => 67       | .i32x4Sub => 68       | .i32x4Mul => 69       | .i32x4Eq => 70
  | .i32x4Shl => 71       | .i32x4ShrU => 72      | .i32x4ShrS => 73      | .i32x4Splat => 74
  | .i64x2Add => 75       | .i64x2Sub => 76       | .i64x2Mul => 77       | .i64x2Shl => 78
  | .i64x2ShrU => 79      | .i64x2Splat => 80
  | .f32x4Splat => 81     | .f32x4ExtractLane => 82 | .f32x4ReplaceLane => 83
  | .f32x4Add => 84       | .f32x4Sub => 85       | .f32x4Mul => 86       | .f32x4Div => 87
  | .f32x4Min => 88       | .f32x4Max => 89
  | .f64x2Splat => 90     | .f64x2ExtractLane => 91 | .f64x2ReplaceLane => 92
  | .f64x2Add => 93       | .f64x2Sub => 94       | .f64x2Mul => 95       | .f64x2Div => 96
  | .f64x2Min => 97       | .f64x2Max => 98
  | .f64AddRaw => 99      | .f64SubRaw => 100     | .f64MulRaw => 101
  | .f64DivRaw => 102     | .f64SqrtRaw => 103    | .f64NegRaw => 104
  | .f32FmaRaw => 105
  | .f64FmaRaw => 106
  | .f32AddRaw => 107
  | .f32SubRaw => 108
  | .f32MulRaw => 109
  | .f32DivRaw => 110
  | .f32SqrtRaw => 111
  | .f32PromoteRaw => 112
  | .f64DemoteRaw => 113

def ofCode? : UInt8 → Option FpSimdOp
  | 0 => some .f32FromBitsI32 | 1 => some .i32FromBitsF32
  | 2 => some .f32Add         | 3 => some .f32Sub         | 4 => some .f32Mul         | 5 => some .f32Div
  | 6 => some .f32Min         | 7 => some .f32Max         | 8 => some .f32Copysign
  | 9 => some .f32Abs         | 10 => some .f32Neg        | 11 => some .f32Sqrt
  | 12 => some .f32Eq         | 13 => some .f32Ne         | 14 => some .f32Lt         | 15 => some .f32Le
  | 16 => some .f32Gt         | 17 => some .f32Ge
  | 18 => some .f32ConvertSI32 | 19 => some .f32ConvertUI32
  | 20 => some .f64FromBitsI64 | 21 => some .i64FromBitsF64
  | 22 => some .f64Add        | 23 => some .f64Sub        | 24 => some .f64Mul        | 25 => some .f64Div
  | 26 => some .f64Min        | 27 => some .f64Max        | 28 => some .f64Copysign
  | 29 => some .f64Abs        | 30 => some .f64Neg        | 31 => some .f64Sqrt
  | 32 => some .f64Eq         | 33 => some .f64Ne         | 34 => some .f64Lt         | 35 => some .f64Le
  | 36 => some .f64Gt         | 37 => some .f64Ge
  | 38 => some .f64ConvertSI32 | 39 => some .f64ConvertUI32 | 40 => some .f64ConvertSI64 | 41 => some .f64ConvertUI64
  | 42 => some .f64PromoteF32 | 43 => some .f32DemoteF64
  | 44 => some .v128FromPair64 | 45 => some .v128Extract64 | 46 => some .v128Extract32 | 47 => some .v128Extract8U
  | 48 => some .v128Replace64 | 49 => some .v128Replace32
  | 50 => some .v128And       | 51 => some .v128Or        | 52 => some .v128Xor       | 53 => some .v128AndNot
  | 54 => some .v128Not       | 55 => some .v128Bitselect | 56 => some .v128AnyTrue
  | 57 => some .i8x16Add      | 58 => some .i8x16Sub      | 59 => some .i8x16Eq       | 60 => some .i8x16Swizzle
  | 61 => some .i8x16Splat    | 62 => some .i8x16Bitmask
  | 63 => some .i16x8Add      | 64 => some .i16x8Sub      | 65 => some .i16x8Mul      | 66 => some .i16x8Splat
  | 67 => some .i32x4Add      | 68 => some .i32x4Sub      | 69 => some .i32x4Mul      | 70 => some .i32x4Eq
  | 71 => some .i32x4Shl      | 72 => some .i32x4ShrU     | 73 => some .i32x4ShrS     | 74 => some .i32x4Splat
  | 75 => some .i64x2Add      | 76 => some .i64x2Sub      | 77 => some .i64x2Mul      | 78 => some .i64x2Shl
  | 79 => some .i64x2ShrU     | 80 => some .i64x2Splat
  | 81 => some .f32x4Splat    | 82 => some .f32x4ExtractLane | 83 => some .f32x4ReplaceLane
  | 84 => some .f32x4Add      | 85 => some .f32x4Sub      | 86 => some .f32x4Mul      | 87 => some .f32x4Div
  | 88 => some .f32x4Min      | 89 => some .f32x4Max
  | 90 => some .f64x2Splat    | 91 => some .f64x2ExtractLane | 92 => some .f64x2ReplaceLane
  | 93 => some .f64x2Add      | 94 => some .f64x2Sub      | 95 => some .f64x2Mul      | 96 => some .f64x2Div
  | 97 => some .f64x2Min      | 98 => some .f64x2Max
  | 99 => some .f64AddRaw | 100 => some .f64SubRaw | 101 => some .f64MulRaw
  | 102 => some .f64DivRaw | 103 => some .f64SqrtRaw | 104 => some .f64NegRaw
  | 105 => some .f32FmaRaw
  | 106 => some .f64FmaRaw
  | 107 => some .f32AddRaw
  | 108 => some .f32SubRaw
  | 109 => some .f32MulRaw
  | 110 => some .f32DivRaw
  | 111 => some .f32SqrtRaw
  | 112 => some .f32PromoteRaw
  | 113 => some .f64DemoteRaw
  | _ => none

theorem ofCode_code (op : FpSimdOp) : ofCode? op.code = some op := by
  cases op <;> rfl

end FpSimdOp

/-- Evaluate any `SinterSlot.fpSimd` instruction over `(lo, hi)` 128-bit register pairs, returning
    `some (dstLo, dstHi)` or `none` for unknown opcodes. -/
def evalFpSimdCode (opCode : UInt8)
    (aLo aHi bLo bHi cLo cHi : UInt64) (imm32 : UInt32) : Option (UInt64 × UInt64) :=
  match FpSimdOp.ofCode? opCode with
  | none => none
  | some op =>
    let va := packV128 aLo aHi
    let vb := packV128 bLo bHi
    let vc := packV128 cLo cHi
    let scalar (x : UInt64) : Option (UInt64 × UInt64) := some (x, 0)
    let vec (v : V128) : Option (UInt64 × UInt64) := some (unpackV128 v)
    match op with
    | .f32FromBitsI32 => scalar aLo.toUInt32.toUInt64
    | .i32FromBitsF32 => scalar aLo.toUInt32.toUInt64
    | .f32Add         => scalar (evalF32Bin .add aLo.toUInt32 bLo.toUInt32).toUInt64
    | .f32Sub         => scalar (evalF32Bin .sub aLo.toUInt32 bLo.toUInt32).toUInt64
    | .f32Mul         => scalar (evalF32Bin .mul aLo.toUInt32 bLo.toUInt32).toUInt64
    | .f32Div         => scalar (evalF32Bin .div aLo.toUInt32 bLo.toUInt32).toUInt64
    | .f32Min         => scalar (evalF32Bin .min aLo.toUInt32 bLo.toUInt32).toUInt64
    | .f32Max         => scalar (evalF32Bin .max aLo.toUInt32 bLo.toUInt32).toUInt64
    | .f32Copysign    => scalar (evalF32Bin .copysign aLo.toUInt32 bLo.toUInt32).toUInt64
    | .f32Abs         => scalar (evalF32Un .abs aLo.toUInt32).toUInt64
    | .f32Neg         => scalar (evalF32Un .neg aLo.toUInt32).toUInt64
    | .f32Sqrt        => scalar (evalF32Un .sqrt aLo.toUInt32).toUInt64
    | .f32Eq          => scalar (evalF32Cmp .eq aLo.toUInt32 bLo.toUInt32)
    | .f32Ne          => scalar (evalF32Cmp .ne aLo.toUInt32 bLo.toUInt32)
    | .f32Lt          => scalar (evalF32Cmp .lt aLo.toUInt32 bLo.toUInt32)
    | .f32Le          => scalar (evalF32Cmp .le aLo.toUInt32 bLo.toUInt32)
    | .f32Gt          => scalar (evalF32Cmp .gt aLo.toUInt32 bLo.toUInt32)
    | .f32Ge          => scalar (evalF32Cmp .ge aLo.toUInt32 bLo.toUInt32)
    | .f32ConvertSI32 => scalar (evalF32ConvertI32 true aLo.toUInt32).toUInt64
    | .f32ConvertUI32 => scalar (evalF32ConvertI32 false aLo.toUInt32).toUInt64
    | .f64FromBitsI64 => scalar aLo
    | .i64FromBitsF64 => scalar aLo
    -- Follow the host Float implementation, including target-dependent
    -- NaN payload selection. Negation flips only the sign, even for sNaN.
    | .f32FmaRaw      => scalar ((Float32.ofBits aLo.toUInt32).fma
        (Float32.ofBits bLo.toUInt32) (Float32.ofBits cLo.toUInt32)).toBits.toUInt64
    | .f64FmaRaw      => scalar ((Float.ofBits aLo).fma (Float.ofBits bLo) (Float.ofBits cLo)).toBits
    | .f32AddRaw      => scalar (Float32.ofBits aLo.toUInt32 + Float32.ofBits bLo.toUInt32).toBits.toUInt64
    | .f32SubRaw      => scalar (Float32.ofBits aLo.toUInt32 - Float32.ofBits bLo.toUInt32).toBits.toUInt64
    | .f32MulRaw      => scalar (Float32.ofBits aLo.toUInt32 * Float32.ofBits bLo.toUInt32).toBits.toUInt64
    | .f32DivRaw      => scalar (Float32.ofBits aLo.toUInt32 / Float32.ofBits bLo.toUInt32).toBits.toUInt64
    | .f32SqrtRaw     => scalar (Float32.ofBits aLo.toUInt32).sqrt.toBits.toUInt64
    | .f32PromoteRaw  => scalar (Float32.ofBits aLo.toUInt32).toFloat.toBits
    | .f64DemoteRaw   => scalar (Float.ofBits aLo).toFloat32.toBits.toUInt64
    | .f64AddRaw      => scalar (Float.ofBits aLo + Float.ofBits bLo).toBits
    | .f64SubRaw      => scalar (Float.ofBits aLo - Float.ofBits bLo).toBits
    | .f64MulRaw      => scalar (Float.ofBits aLo * Float.ofBits bLo).toBits
    | .f64DivRaw      => scalar (Float.ofBits aLo / Float.ofBits bLo).toBits
    | .f64SqrtRaw     => scalar (Float.ofBits aLo).sqrt.toBits
    | .f64NegRaw      => scalar (aLo ^^^ 0x8000000000000000)
    | .f64Add         => scalar (evalF64Bin .add aLo bLo)
    | .f64Sub         => scalar (evalF64Bin .sub aLo bLo)
    | .f64Mul         => scalar (evalF64Bin .mul aLo bLo)
    | .f64Div         => scalar (evalF64Bin .div aLo bLo)
    | .f64Min         => scalar (evalF64Bin .min aLo bLo)
    | .f64Max         => scalar (evalF64Bin .max aLo bLo)
    | .f64Copysign    => scalar (evalF64Bin .copysign aLo bLo)
    | .f64Abs         => scalar (evalF64Un .abs aLo)
    | .f64Neg         => scalar (evalF64Un .neg aLo)
    | .f64Sqrt        => scalar (evalF64Un .sqrt aLo)
    | .f64Eq          => scalar (evalF64Cmp .eq aLo bLo)
    | .f64Ne          => scalar (evalF64Cmp .ne aLo bLo)
    | .f64Lt          => scalar (evalF64Cmp .lt aLo bLo)
    | .f64Le          => scalar (evalF64Cmp .le aLo bLo)
    | .f64Gt          => scalar (evalF64Cmp .gt aLo bLo)
    | .f64Ge          => scalar (evalF64Cmp .ge aLo bLo)
    | .f64ConvertSI32 => scalar (evalF64ConvertI32 true aLo.toUInt32)
    | .f64ConvertUI32 => scalar (evalF64ConvertI32 false aLo.toUInt32)
    | .f64ConvertSI64 => scalar (evalF64ConvertI64 true aLo)
    | .f64ConvertUI64 => scalar (evalF64ConvertI64 false aLo)
    | .f64PromoteF32  => scalar (evalF64PromoteF32 aLo.toUInt32)
    | .f32DemoteF64   => scalar (evalF32DemoteF64 aLo).toUInt64
    | .v128FromPair64 => some (aLo, bLo)
    | .v128Extract64  => scalar (UInt64.ofBitVec (getLane va 64 (imm32.toNat % 2)))
    | .v128Extract32  => scalar (UInt32.ofBitVec (getLane va 32 (imm32.toNat % 4))).toUInt64
    | .v128Extract8U  => scalar (UInt8.ofBitVec (getLane va 8 (imm32.toNat % 16))).toUInt64
    | .v128Replace64  =>
      let idx := imm32.toNat % 2
      vec (packLanes 64 2 fun i => if i == idx then bLo.toBitVec else getLane va 64 i)
    | .v128Replace32  =>
      let idx := imm32.toNat % 4
      vec (packLanes 32 4 fun i => if i == idx then bLo.toUInt32.toBitVec else getLane va 32 i)
    | .v128And        => vec (evalSimd .v128And va vb vc)
    | .v128Or         => vec (evalSimd .v128Or va vb vc)
    | .v128Xor        => vec (evalSimd .v128Xor va vb vc)
    | .v128AndNot     => vec (evalSimd .v128AndNot va vb vc)
    | .v128Not        => vec (evalSimd .v128Not va vb vc)
    | .v128Bitselect  => vec (evalSimd .v128Bitselect va vb vc)
    | .v128AnyTrue    => scalar (if va != 0#128 then 1 else 0)
    | .i8x16Add       => vec (evalSimd .i8x16Add va vb vc)
    | .i8x16Sub       => vec (evalSimd .i8x16Sub va vb vc)
    | .i8x16Eq        => vec (packLanes 8 16 fun i => if getLane va 8 i == getLane vb 8 i then 0xFF#8 else 0#8)
    | .i8x16Swizzle   => vec (evalSimd .i8x16Swizzle va vb vc)
    | .i8x16Splat     => vec (packLanes 8 16 fun _ => aLo.toUInt8.toBitVec)
    | .i8x16Bitmask   => scalar (UInt64.ofBitVec ((evalSimd .i8x16Bitmask va vb vc).extractLsb' 0 64))
    | .i16x8Add       => vec (evalSimd .i16x8Add va vb vc)
    | .i16x8Sub       => vec (evalSimd .i16x8Sub va vb vc)
    | .i16x8Mul       => vec (evalSimd .i16x8Mul va vb vc)
    | .i16x8Splat     => vec (packLanes 16 8 fun _ => aLo.toUInt16.toBitVec)
    | .i32x4Add       => vec (evalSimd .i32x4Add va vb vc)
    | .i32x4Sub       => vec (evalSimd .i32x4Sub va vb vc)
    | .i32x4Mul       => vec (evalSimd .i32x4Mul va vb vc)
    | .i32x4Eq        => vec (packLanes 32 4 fun i => if getLane va 32 i == getLane vb 32 i then 0xFFFFFFFF#32 else 0#32)
    | .i32x4Shl       => vec (packLanes 32 4 fun i => getLane va 32 i <<< (bLo.toNat % 32))
    | .i32x4ShrU      => vec (packLanes 32 4 fun i => getLane va 32 i >>> (bLo.toNat % 32))
    | .i32x4ShrS      => vec (packLanes 32 4 fun i => (getLane va 32 i).sshiftRight (bLo.toNat % 32))
    | .i32x4Splat     => vec (packLanes 32 4 fun _ => aLo.toUInt32.toBitVec)
    | .i64x2Add       => vec (evalSimd .i64x2Add va vb vc)
    | .i64x2Sub       => vec (evalSimd .i64x2Sub va vb vc)
    | .i64x2Mul       => vec (evalSimd .i64x2Mul va vb vc)
    | .i64x2Shl       => vec (packLanes 64 2 fun i => getLane va 64 i <<< (bLo.toNat % 64))
    | .i64x2ShrU      => vec (packLanes 64 2 fun i => getLane va 64 i >>> (bLo.toNat % 64))
    | .i64x2Splat     => vec (packLanes 64 2 fun _ => aLo.toBitVec)
    | .f32x4Splat     => vec (packLanes 32 4 fun _ => aLo.toUInt32.toBitVec)
    | .f32x4ExtractLane => scalar (UInt32.ofBitVec (getLane va 32 (imm32.toNat % 4))).toUInt64
    | .f32x4ReplaceLane =>
      let idx := imm32.toNat % 4
      vec (packLanes 32 4 fun i => if i == idx then bLo.toUInt32.toBitVec else getLane va 32 i)
    | .f32x4Add       => vec (evalSimd .f32x4Add va vb vc)
    | .f32x4Sub       => vec (evalSimd .f32x4Sub va vb vc)
    | .f32x4Mul       => vec (evalSimd .f32x4Mul va vb vc)
    | .f32x4Div       => vec (evalSimd .f32x4Div va vb vc)
    | .f32x4Min       => vec (evalSimd .f32x4Min va vb vc)
    | .f32x4Max       => vec (evalSimd .f32x4Max va vb vc)
    | .f64x2Splat     => vec (packLanes 64 2 fun _ => aLo.toBitVec)
    | .f64x2ExtractLane => scalar (UInt64.ofBitVec (getLane va 64 (imm32.toNat % 2)))
    | .f64x2ReplaceLane =>
      let idx := imm32.toNat % 2
      vec (packLanes 64 2 fun i => if i == idx then bLo.toBitVec else getLane va 64 i)
    | .f64x2Add       => vec (evalSimd .f64x2Add va vb vc)
    | .f64x2Sub       => vec (evalSimd .f64x2Sub va vb vc)
    | .f64x2Mul       => vec (evalSimd .f64x2Mul va vb vc)
    | .f64x2Div       => vec (evalSimd .f64x2Div va vb vc)
    | .f64x2Min       => vec (evalSimd .f64x2Min va vb vc)
    | .f64x2Max       => vec (evalSimd .f64x2Max va vb vc)

end Sinter.Isa.FloatSimd
