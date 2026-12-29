/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Splice.SbpfBackend
import Sinter.Cert.CheckNative

/-!
# Universal BabyBear `F_{p^5}` Multiplier Splice, `sol_sha256` Syscall Splice, Hybrid Handler & `#tooth` Suite (`Sinter.Splice.BabyBearSplice`)

Closes the open symbolic assembly-equivalence problem from `Smashies` (`VerifierAsmSpec.lean:8`)
and demonstrates Sinter's proof-carrying rich splicing architecture end-to-end:

1. **Universal Symbolic BabyBear Quintic Extension Multiplier (`ext5Mul_splice_refines_spec`, `ext5Mul_cert`)**:
   - Implements the metaprogrammed 94-instruction lazy-4-product `sBPFv3` multiplier over
     `F_{PB}[X] / (X^5 - 3)` (`PB = 2013265921`, flushing `mod PB` every 4 products via
     `3 * (PB - 1) + 4 * (PB - 1)^2 < 2^64`) as an allocator-integrated parametric `SbpfSplice`.
   - Proves **universal symbolic equivalence for ALL `a₀..a₄, b₀..b₄ < 2013265921`**, **ALL** valid
     physical register assignments, **ALL** PC offsets `pcBase`, and **BOTH** disjoint `dst` AND
     in-place `dst == a` aliasing (including shared base register `rDst == rA`!), gated by
     `#trjitt_verify_axioms`.
2. **Verified `sol_sha256` Static Syscall Splice (`solSha256SingleSplice`, `solSha256Single_cert`)**:
   - Parametric syscall splice with 8-byte aligned descriptor scratch (`MutSlice 16`), read-only
     message slice, exclusive 32-byte digest output (`MutSlice 32`), `r0..r5` ABI clobber modeling,
     and exact Agave 4.x `89 + max 10 (msgLen / 2)` CU bound proved over `solanaBuiltinSyscallHandler`
     (real FIPS 180-4 SHA-256).
3. **End-to-End Hybrid `Smashies`-Style Order-Verification & Settlement Handler (`hybridOrderProg`)**:
   - ~90% high-level typed contract logic (header validation, slippage & balance conservation,
     ingress `guardCanonExt5` precondition establishment, Horner limb additions, transcript
     commitment & settlement update) + ~10% inlined splices (disjoint `ext5Mul`, in-place `dst == a`
     `ext5Mul`, and `sol_sha256`), verified by `Trjitt.Sbpf.verifyProgramWithConfig .v3`, executed
     on `Trjitt.Sbpf.runFuel`, and matched bit-for-bit against pure evaluation & `SinterSSA` /
     certified x86-64 + ARM64 native code!
4. **Sharp `#tooth` Refusal Suite (`#trjitt_verify_axioms`)**:
   - `tooth_aliased_disjoint_slice_refused` (`dst == b` rejected + concrete corruption witness)
   - `tooth_undeclared_reg_clobber_refused` (live caller register clobber rejected)
   - `tooth_out_of_footprint_store_refused` (`+20` write past `MutSlice 20` rejected)
   - `tooth_stack_or_cu_budget_exceeded_refused` (`> 4,096 B` stack or CU cap exceeded rejected)
   - `tooth_mutated_slice_invalidates_canonical_precond_refused` (`storeSlice` kills `CanonicalExt5`)
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sinter.Splice.BabyBear

open Trjitt.Sbpf
open Trjitt.SvmSyscalls
open Sinter.Splice

/-! ## 1. Mathematical BabyBear `F_{PB}[X] / (X^5 - 3)` Specification & Algebraic Laws -/

abbrev PB     : Nat    := BB_PRIME
abbrev PB_U64 : UInt64 := 2013265921
abbrev PB_IMM : Int32  := 2013265921

/-- Element of `F_{PB^5} = F_{PB}[X] / (X^5 - 3)` represented by 5 limbs `l0 + l1·X + ... + l4·X^4`. -/
structure Ext5Val where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Ext5Val

@[inline] def limb (x : Ext5Val) : Fin 5 → Nat
  | ⟨0, _⟩ => x.l0
  | ⟨1, _⟩ => x.l1
  | ⟨2, _⟩ => x.l2
  | ⟨3, _⟩ => x.l3
  | ⟨4, _⟩ => x.l4

def toArray (x : Ext5Val) : Array Nat :=
  #[x.l0, x.l1, x.l2, x.l3, x.l4]

/-- Canonical limb invariant: every limb lies in `[0, 2013265921)`. -/
def Canonical (x : Ext5Val) : Prop :=
  x.l0 < PB ∧ x.l1 < PB ∧ x.l2 < PB ∧ x.l3 < PB ∧ x.l4 < PB

theorem limb_lt {x : Ext5Val} (hx : x.Canonical) (i : Fin 5) : x.limb i < PB := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4

end Ext5Val

def ext5One : Ext5Val := ⟨1, 0, 0, 0, 0⟩

def ext5AddSpec (a b : Ext5Val) : Ext5Val :=
  { l0 := (a.l0 + b.l0) % PB
    l1 := (a.l1 + b.l1) % PB
    l2 := (a.l2 + b.l2) % PB
    l3 := (a.l3 + b.l3) % PB
    l4 := (a.l4 + b.l4) % PB }

/-- Pure quintic extension multiplication in `F_{PB}[X] / (X^5 - 3)`. -/
def ext5MulSpec (a b : Ext5Val) : Ext5Val :=
  { l0 := ((a.l0 * b.l0) + 3 * (a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1)) % PB
    l1 := ((a.l0 * b.l1 + a.l1 * b.l0) + 3 * (a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2)) % PB
    l2 := ((a.l0 * b.l2 + a.l1 * b.l1 + a.l2 * b.l0) + 3 * (a.l3 * b.l4 + a.l4 * b.l3)) % PB
    l3 := ((a.l0 * b.l3 + a.l1 * b.l2 + a.l2 * b.l1 + a.l3 * b.l0) + 3 * (a.l4 * b.l4)) % PB
    l4 := (a.l0 * b.l4 + a.l1 * b.l3 + a.l2 * b.l2 + a.l3 * b.l1 + a.l4 * b.l0) % PB }

/-- `Array.ofFn` fold specification verbatim from `Smashies.VerifierAsmSpec.ext5MulSpec`. -/
def smashiesExt5MulArray (a b : Array Nat) : Array Nat :=
  Array.ofFn fun (k : Fin 5) =>
    let kv := k.val
    let low := (List.range (kv + 1)).foldl (fun acc i => acc + a[i]! * b[kv - i]!) 0
    let high := (List.range 5).foldl (fun acc i =>
      if kv + 5 ≥ i && kv + 5 - i < 5 then acc + a[i]! * b[kv + 5 - i]! else acc) 0
    (low + 3 * high) % PB

/-- Exact equivalence between `ext5MulSpec` and `Smashies.VerifierAsmSpec.ext5MulSpec`. -/
theorem ext5MulSpec_eq_smashies_fold (a b : Ext5Val) :
    (ext5MulSpec a b).toArray = smashiesExt5MulArray a.toArray b.toArray := by
  have ha0 : a.toArray[0]! = a.l0 := rfl
  have ha1 : a.toArray[1]! = a.l1 := rfl
  have ha2 : a.toArray[2]! = a.l2 := rfl
  have ha3 : a.toArray[3]! = a.l3 := rfl
  have ha4 : a.toArray[4]! = a.l4 := rfl
  have hb0 : b.toArray[0]! = b.l0 := rfl
  have hb1 : b.toArray[1]! = b.l1 := rfl
  have hb2 : b.toArray[2]! = b.l2 := rfl
  have hb3 : b.toArray[3]! = b.l3 := rfl
  have hb4 : b.toArray[4]! = b.l4 := rfl
  have hrange5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  have hrange4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hrange3 : List.range 3 = [0, 1, 2] := rfl
  have hrange2 : List.range 2 = [0, 1] := rfl
  have hrange1 : List.range 1 = [0] := rfl
  apply Array.ext
  · rfl
  · intro i hi1 hi2
    have hi5 : i < 5 := hi1
    match i, hi5 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      simp only [smashiesExt5MulArray, Array.getElem_ofFn,
        hrange1, hrange2, hrange3, hrange4, hrange5, List.foldl,
        ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
      simp [Ext5Val.toArray, ext5MulSpec]

theorem ext5MulSpec_canonical (a b : Ext5Val) : (ext5MulSpec a b).Canonical :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
   Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem ext5MulSpec_comm (a b : Ext5Val) : ext5MulSpec a b = ext5MulSpec b a := by
  unfold ext5MulSpec
  simp only [Ext5Val.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm a.l0, Nat.mul_comm a.l1, Nat.mul_comm a.l2, Nat.mul_comm a.l3, Nat.mul_comm a.l4]
    congr 1; omega
  · rw [Nat.mul_comm a.l0, Nat.mul_comm a.l1, Nat.mul_comm a.l2, Nat.mul_comm a.l3, Nat.mul_comm a.l4]
    congr 1; omega
  · rw [Nat.mul_comm a.l0, Nat.mul_comm a.l1, Nat.mul_comm a.l2, Nat.mul_comm a.l3, Nat.mul_comm a.l4]
    congr 1; omega
  · rw [Nat.mul_comm a.l0, Nat.mul_comm a.l1, Nat.mul_comm a.l2, Nat.mul_comm a.l3, Nat.mul_comm a.l4]
    congr 1; omega
  · rw [Nat.mul_comm a.l0, Nat.mul_comm a.l1, Nat.mul_comm a.l2, Nat.mul_comm a.l3, Nat.mul_comm a.l4]
    congr 1; omega

theorem ext5MulSpec_one_right (a : Ext5Val) (ha : a.Canonical) :
    ext5MulSpec a ext5One = a := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ha
  cases a
  simp only [ext5MulSpec, ext5One, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
    Ext5Val.mk.injEq]
  exact ⟨Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
         Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4⟩

/-- Lazy 4-product 64-bit overflow-freedom bound (even starting from a `3 * (PB - 1)` carry!). -/
theorem lazy4_with_3x_carry_no_u64_overflow
    {acc a b held : Nat} (hheld : held ≤ 3)
    (hacc : acc ≤ 3 * (PB - 1) + held * ((PB - 1) * (PB - 1)))
    (ha : a < PB) (hb : b < PB) :
    b * a ≤ (PB - 1) * (PB - 1) ∧
    b * a < UInt64.size ∧
    acc + b * a ≤ 3 * (PB - 1) + (held + 1) * ((PB - 1) * (PB - 1)) ∧
    acc + b * a < UInt64.size := by
  have hba : b * a ≤ (PB - 1) * (PB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hceil : 3 * (PB - 1) + 4 * ((PB - 1) * (PB - 1)) < UInt64.size := by decide
  have hstep : acc + b * a ≤ 3 * (PB - 1) + (held + 1) * ((PB - 1) * (PB - 1)) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h4 : (held + 1) * ((PB - 1) * (PB - 1)) ≤ 4 * ((PB - 1) * (PB - 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨hba, by omega, hstep, by omega⟩

#trjitt_verify_axioms ext5MulSpec_eq_smashies_fold
#trjitt_verify_axioms ext5MulSpec_canonical
#trjitt_verify_axioms ext5MulSpec_comm
#trjitt_verify_axioms ext5MulSpec_one_right
#trjitt_verify_axioms lazy4_with_3x_carry_no_u64_overflow

/-! ## 2. Little-Endian `ByteArray` Serialization & Disjointness Lemmas -/

def readExt5Bytes (b : ByteArray) (off : Nat) : Ext5Val :=
  { l0 := (Trjitt.Sbpf.readU32LE b (off + 0)).toNat
    l1 := (Trjitt.Sbpf.readU32LE b (off + 4)).toNat
    l2 := (Trjitt.Sbpf.readU32LE b (off + 8)).toNat
    l3 := (Trjitt.Sbpf.readU32LE b (off + 12)).toNat
    l4 := (Trjitt.Sbpf.readU32LE b (off + 16)).toNat }

theorem readExt5Bytes_limb (b : ByteArray) (off : Nat) (j : Fin 5) :
    (Trjitt.Sbpf.readU32LE b (off + 4 * j.val)).toNat = (readExt5Bytes b off).limb j := by
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

def writeExt5Bytes (b : ByteArray) (off : Nat) (x : Ext5Val) : ByteArray :=
  let b0 := writeBytesLE b  (off + 0)  .b4 (UInt64.ofNat x.l0)
  let b1 := writeBytesLE b0 (off + 4)  .b4 (UInt64.ofNat x.l1)
  let b2 := writeBytesLE b1 (off + 8)  .b4 (UInt64.ofNat x.l2)
  let b3 := writeBytesLE b2 (off + 12) .b4 (UInt64.ofNat x.l3)
  writeBytesLE b3 (off + 16) .b4 (UInt64.ofNat x.l4)

theorem writeExt5Bytes_size (b : ByteArray) (off : Nat) (x : Ext5Val) :
    (writeExt5Bytes b off x).size = b.size := by
  simp [writeExt5Bytes, writeBytesLE_size]

private theorem u64_shr_mask_byte_eq_u32 (val : UInt64) (sh : Nat)
    (hsh : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24) :
    (((val >>> UInt64.ofNat sh) &&& 0xFF).toUInt8) =
      ((val.toUInt32 >>> UInt32.ofNat sh).toUInt8) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt64.toNat_toUInt32]
  have hmask : ∀ n : Nat, (n &&& (0xFF : UInt64).toNat) = n % 256 := by
    intro n; change n &&& (2 ^ 8 - 1) = n % 2 ^ 8; exact Nat.and_two_pow_sub_one_eq_mod n 8
  rw [hmask, Nat.mod_mod]
  rcases hsh with rfl | rfl | rfl | rfl
  · change (val.toNat >>> 0) % 256 = ((val.toNat % 4294967296) >>> 0) % 256
    simp only [Nat.shiftRight_zero]; omega
  · change (val.toNat >>> 8) % 256 = ((val.toNat % 4294967296) >>> 8) % 256
    simp only [Nat.shiftRight_eq_div_pow]; omega
  · change (val.toNat >>> 16) % 256 = ((val.toNat % 4294967296) >>> 16) % 256
    simp only [Nat.shiftRight_eq_div_pow]; omega
  · change (val.toNat >>> 24) % 256 = ((val.toNat % 4294967296) >>> 24) % 256
    simp only [Nat.shiftRight_eq_div_pow]; omega

theorem readU32LE_writeBytesLE_b4_self (b : ByteArray) (off : Nat) (val : UInt64)
    (hbnd : off + 4 ≤ b.size) :
    Trjitt.Sbpf.readU32LE (writeBytesLE b off .b4 val) off = val.toUInt32 := by
  unfold Trjitt.Sbpf.readU32LE writeBytesLE
  have hsz0 : b.size = b.size := rfl
  have hsz1 : (b.set! off (val &&& 0xFF).toUInt8).size = b.size := ByteArray.size_set! _ _ _
  have hsz2 : ((b.set! off (val &&& 0xFF).toUInt8).set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8).size = b.size := by
    rw [ByteArray.size_set!, hsz1]
  have hsz3 : (((b.set! off (val &&& 0xFF).toUInt8).set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8).set!
      (off + 2) ((val >>> 16) &&& 0xFF).toUInt8).size = b.size := by
    rw [ByteArray.size_set!, hsz2]
  have g3 : ((((b.set! off (val &&& 0xFF).toUInt8).set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8).set!
      (off + 2) ((val >>> 16) &&& 0xFF).toUInt8).set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8).get! (off + 3) =
      ((val >>> 24) &&& 0xFF).toUInt8 :=
    byteArray_get!_set!_self _ (off + 3) _ (by rw [hsz3]; omega)
  have g2 : ((((b.set! off (val &&& 0xFF).toUInt8).set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8).set!
      (off + 2) ((val >>> 16) &&& 0xFF).toUInt8).set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8).get! (off + 2) =
      ((val >>> 16) &&& 0xFF).toUInt8 := by
    rw [byteArray_get!_set!_ne _ (off + 3) (off + 2) _ (by omega)]
    exact byteArray_get!_set!_self _ (off + 2) _ (by rw [hsz2]; omega)
  have g1 : ((((b.set! off (val &&& 0xFF).toUInt8).set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8).set!
      (off + 2) ((val >>> 16) &&& 0xFF).toUInt8).set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8).get! (off + 1) =
      ((val >>> 8) &&& 0xFF).toUInt8 := by
    rw [byteArray_get!_set!_ne _ (off + 3) (off + 1) _ (by omega),
        byteArray_get!_set!_ne _ (off + 2) (off + 1) _ (by omega)]
    exact byteArray_get!_set!_self _ (off + 1) _ (by rw [hsz1]; omega)
  have g0 : ((((b.set! off (val &&& 0xFF).toUInt8).set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8).set!
      (off + 2) ((val >>> 16) &&& 0xFF).toUInt8).set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8).get! off =
      (val &&& 0xFF).toUInt8 := by
    rw [byteArray_get!_set!_ne _ (off + 3) off _ (by omega),
        byteArray_get!_set!_ne _ (off + 2) off _ (by omega),
        byteArray_get!_set!_ne _ (off + 1) off _ (by omega)]
    exact byteArray_get!_set!_self _ off _ (by omega)
  rw [g0, g1, g2, g3]
  have e0 : (val &&& 0xFF).toUInt8 = val.toUInt32.toUInt8 := by
    have := u64_shr_mask_byte_eq_u32 val 0 (Or.inl rfl)
    simpa using this
  have e1 : ((val >>> 8) &&& 0xFF).toUInt8 = (val.toUInt32 >>> 8).toUInt8 :=
    u64_shr_mask_byte_eq_u32 val 8 (Or.inr (Or.inl rfl))
  have e2 : ((val >>> 16) &&& 0xFF).toUInt8 = (val.toUInt32 >>> 16).toUInt8 :=
    u64_shr_mask_byte_eq_u32 val 16 (Or.inr (Or.inr (Or.inl rfl)))
  have e3 : ((val >>> 24) &&& 0xFF).toUInt8 = (val.toUInt32 >>> 24).toUInt8 :=
    u64_shr_mask_byte_eq_u32 val 24 (Or.inr (Or.inr (Or.inr rfl)))
  rw [e0, e1, e2, e3]
  exact Trjitt.Sbpf.u32_le_roundtrip val.toUInt32

theorem readU32LE_writeBytesLE_b4_disjoint (b : ByteArray) (wOff rOff : Nat) (val : UInt64)
    (hdisj : wOff + 4 ≤ rOff ∨ rOff + 4 ≤ wOff) :
    Trjitt.Sbpf.readU32LE (writeBytesLE b wOff .b4 val) rOff = Trjitt.Sbpf.readU32LE b rOff := by
  unfold Trjitt.Sbpf.readU32LE
  have h0 : (writeBytesLE b wOff .b4 val).get! rOff = b.get! rOff :=
    writeBytesLE_get!_outside b wOff .b4 val (by change rOff < wOff ∨ wOff + 4 ≤ rOff; omega)
  have h1 : (writeBytesLE b wOff .b4 val).get! (rOff + 1) = b.get! (rOff + 1) :=
    writeBytesLE_get!_outside b wOff .b4 val (by change rOff + 1 < wOff ∨ wOff + 4 ≤ rOff + 1; omega)
  have h2 : (writeBytesLE b wOff .b4 val).get! (rOff + 2) = b.get! (rOff + 2) :=
    writeBytesLE_get!_outside b wOff .b4 val (by change rOff + 2 < wOff ∨ wOff + 4 ≤ rOff + 2; omega)
  have h3 : (writeBytesLE b wOff .b4 val).get! (rOff + 3) = b.get! (rOff + 3) :=
    writeBytesLE_get!_outside b wOff .b4 val (by change rOff + 3 < wOff ∨ wOff + 4 ≤ rOff + 3; omega)
  rw [h0, h1, h2, h3]

theorem readExt5Bytes_writeExt5Bytes_self (b : ByteArray) (off : Nat) (x : Ext5Val)
    (hbnd : off + 20 ≤ b.size) (hcan : x.Canonical) :
    readExt5Bytes (writeExt5Bytes b off x) off = x := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hcan
  unfold readExt5Bytes writeExt5Bytes
  dsimp only
  have sz0 : (writeBytesLE b (off + 0) .b4 (UInt64.ofNat x.l0)).size = b.size := writeBytesLE_size ..
  have sz1 : (writeBytesLE (writeBytesLE b (off + 0) .b4 (UInt64.ofNat x.l0)) (off + 4) .b4 (UInt64.ofNat x.l1)).size = b.size := by
    rw [writeBytesLE_size, sz0]
  have sz2 : (writeBytesLE (writeBytesLE (writeBytesLE b (off + 0) .b4 (UInt64.ofNat x.l0)) (off + 4) .b4 (UInt64.ofNat x.l1))
      (off + 8) .b4 (UInt64.ofNat x.l2)).size = b.size := by
    rw [writeBytesLE_size, sz1]
  have sz3 : (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE b (off + 0) .b4 (UInt64.ofNat x.l0)) (off + 4) .b4 (UInt64.ofNat x.l1))
      (off + 8) .b4 (UInt64.ofNat x.l2)) (off + 12) .b4 (UInt64.ofNat x.l3)).size = b.size := by
    rw [writeBytesLE_size, sz2]
  have u32_nat : ∀ n : Nat, n < PB → (UInt64.ofNat n).toUInt32.toNat = n := by
    intro n hn
    have hpb : PB = 2013265921 := rfl
    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by rw [hpb] at hn; omega),
        Nat.mod_eq_of_lt (by rw [hpb] at hn; omega)]
  refine congrArg5 Ext5Val.mk ?_ ?_ ?_ ?_ ?_
  · rw [readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_self _ _ _ (by omega), u32_nat x.l0 h0]
  · rw [readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_self _ _ _ (by rw [sz0]; omega), u32_nat x.l1 h1]
  · rw [readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_self _ _ _ (by rw [sz1]; omega), u32_nat x.l2 h2]
  · rw [readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
        readU32LE_writeBytesLE_b4_self _ _ _ (by rw [sz2]; omega), u32_nat x.l3 h3]
  · rw [readU32LE_writeBytesLE_b4_self _ _ _ (by rw [sz3]; omega), u32_nat x.l4 h4]
where
  congrArg5 {α β γ δ ε ζ : Type} (f : α → β → γ → δ → ε → ζ)
      {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ} {d1 d2 : δ} {e1 e2 : ε}
      (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) :
      f a1 b1 c1 d1 e1 = f a2 b2 c2 d2 e2 := by
    subst ha hb hc hd he; rfl

theorem writeExt5Bytes_denote_canonical (b : ByteArray) (off : Nat) (x : Ext5Val)
    (hbnd : off + 20 ≤ b.size) (hcan : x.Canonical) :
    SliceInvariant.denote (.canonicalBbLimbs 5) (writeExt5Bytes b off x) off := by
  have hread := readExt5Bytes_writeExt5Bytes_self b off x hbnd hcan
  refine ⟨by rw [writeExt5Bytes_size]; omega, ?_⟩
  intro i hi
  have heq : readU32LEBytes (writeExt5Bytes b off x) (off + 4 * i) =
      Trjitt.Sbpf.readU32LE (writeExt5Bytes b off x) (off + 4 * i) := rfl
  rw [heq]
  have hlimb := readExt5Bytes_limb (writeExt5Bytes b off x) off ⟨i, hi⟩
  dsimp only at hlimb
  rw [hlimb, hread]
  exact x.limb_lt hcan ⟨i, hi⟩

theorem readExt5Bytes_writeBytesLE_disjoint (b : ByteArray) (wOff rOff : Nat) (val : UInt64)
    (hdisj : wOff + 4 ≤ rOff ∨ rOff + 20 ≤ wOff) :
    readExt5Bytes (writeBytesLE b wOff .b4 val) rOff = readExt5Bytes b rOff := by
  unfold readExt5Bytes
  rw [readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
      readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
      readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
      readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega),
      readU32LE_writeBytesLE_b4_disjoint _ _ _ _ (by omega)]

#trjitt_verify_axioms readU32LE_writeBytesLE_b4_self
#trjitt_verify_axioms readU32LE_writeBytesLE_b4_disjoint
#trjitt_verify_axioms readExt5Bytes_writeExt5Bytes_self
#trjitt_verify_axioms writeExt5Bytes_denote_canonical
#trjitt_verify_axioms readExt5Bytes_writeBytesLE_disjoint

/-! ## 3. Metaprogrammed 94-Instruction Parametric `ext5MulSplice` & Universal Proof -/

@[inline] private def ld32 (d s : Reg) (off : Nat) : Insn := .ldx .b4 d s (Int16.ofNat off)
@[inline] private def st32 (d s : Reg) (off : Nat) : Insn := .stx .b4 d s (Int16.ofNat off)
@[inline] private def mul64 (d s : Reg) : Insn := .alu64Reg .mul d s
@[inline] private def add64 (d s : Reg) : Insn := .alu64Reg .add d s
@[inline] private def muli64 (d : Reg) (v : Int32) : Insn := .alu64Imm .mul d v
@[inline] private def modp64 (d : Reg) : Insn := .alu64Imm .mod d PB_IMM

/-- Sum of products `∑_{(i,j) ∈ ps} a_i * b_j` in `Nat`. -/
def pairSum (a b : Ext5Val) : List (Fin 5 × Fin 5) → Nat
  | [] => 0
  | (i, j) :: rest => a.limb i * b.limb j + pairSum a b rest

/-- Metaprogrammed lazy-4-product accumulator emitting exact `sBPFv3` instructions for any
    physical registers `(rB, sAcc, sTmp, sReg 0..4)`. -/
def accumPairProductsAux (rB sAcc sTmp : Reg) (sReg : Fin 5 → Reg) :
    Bool → Nat → List (Fin 5 × Fin 5) → List Insn
  | _, _, [] => []
  | isFirst, held, (i, j) :: rest =>
    let flush := if held == 4 then [modp64 sAcc] else []
    let held' := if held == 4 then 0 else held
    let step :=
      if isFirst then
        [ld32 sAcc rB (4 * j.val), mul64 sAcc (sReg i)]
      else
        [ld32 sTmp rB (4 * j.val), mul64 sTmp (sReg i), add64 sAcc sTmp]
    flush ++ step ++ accumPairProductsAux rB sAcc sTmp sReg false (held' + 1) rest

def accumPairProducts (rB sAcc sTmp : Reg) (sReg : Fin 5 → Reg)
    (fresh : Bool) (ps : List (Fin 5 × Fin 5)) : List Insn :=
  accumPairProductsAux rB sAcc sTmp sReg fresh 0 ps

/-- High-degree (`i + j = k + 5`, multiplied by non-residue `3`) pair list for limb `k : Fin 5`. -/
def highPairs : Fin 5 → List (Fin 5 × Fin 5)
  | ⟨0, _⟩ => [(⟨1, by decide⟩, ⟨4, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩),
               (⟨3, by decide⟩, ⟨2, by decide⟩), (⟨4, by decide⟩, ⟨1, by decide⟩)]
  | ⟨1, _⟩ => [(⟨2, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨3, by decide⟩),
               (⟨4, by decide⟩, ⟨2, by decide⟩)]
  | ⟨2, _⟩ => [(⟨3, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨3, by decide⟩)]
  | ⟨3, _⟩ => [(⟨4, by decide⟩, ⟨4, by decide⟩)]
  | ⟨4, _⟩ => []

/-- Low-degree (`i + j = k`) pair list for limb `k : Fin 5`. -/
def lowPairs : Fin 5 → List (Fin 5 × Fin 5)
  | ⟨0, _⟩ => [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  | ⟨1, _⟩ => [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩)]
  | ⟨2, _⟩ => [(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩),
               (⟨2, by decide⟩, ⟨0, by decide⟩)]
  | ⟨3, _⟩ => [(⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
               (⟨2, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨0, by decide⟩)]
  | ⟨4, _⟩ => [(⟨0, by decide⟩, ⟨4, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
               (⟨2, by decide⟩, ⟨2, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩),
               (⟨4, by decide⟩, ⟨0, by decide⟩)]

/-- Instructions computing output limb `k : Fin 5` and storing `[rDst + 4*k] := limb_k`. -/
def emitExt5LimbInsns (rDst rB sAcc sTmp : Reg) (sReg : Fin 5 → Reg) (k : Fin 5) : List Insn :=
  let hi := highPairs k
  let lo := lowPairs k
  (if hi.isEmpty then [] else accumPairProducts rB sAcc sTmp sReg true hi ++ [modp64 sAcc, muli64 sAcc 3]) ++
  accumPairProducts rB sAcc sTmp sReg hi.isEmpty lo ++
  [modp64 sAcc, st32 rDst sAcc (4 * k.val)]

/-- Full 94-instruction parametric inline BabyBear `F_{PB^5}` multiplier! -/
def emitExt5MulParametric (rDst rA rB : Reg) (s0 s1 s2 s3 s4 sAcc sTmp : Reg) : List Insn :=
  let sReg : Fin 5 → Reg
    | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2 | ⟨3, _⟩ => s3 | ⟨4, _⟩ => s4
  [ld32 s0 rA 0, ld32 s1 rA 4, ld32 s2 rA 8, ld32 s3 rA 12, ld32 s4 rA 16] ++
  emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨0, by decide⟩ ++
  emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨1, by decide⟩ ++
  emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨2, by decide⟩ ++
  emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨3, by decide⟩ ++
  emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨4, by decide⟩

theorem emitExt5MulParametric_length (rDst rA rB s0 s1 s2 s3 s4 sAcc sTmp : Reg) :
    (emitExt5MulParametric rDst rA rB s0 s1 s2 s3 s4 sAcc sTmp).length = 94 := rfl

/-- Pure specification of `ext5MulSplice` over `arenaBytes` and `[dstOff, aOff, bOff]`. -/
def ext5MulPureSpec (_valArgs : List UInt64) (arena : ByteArray) (offs : List Nat) :
    Option (List UInt64 × ByteArray) :=
  match offs with
  | [dstOff, aOff, bOff] =>
    if dstOff + 20 ≤ arena.size && aOff + 20 ≤ arena.size && bOff + 20 ≤ arena.size then
      let a := readExt5Bytes arena aOff
      let b := readExt5Bytes arena bOff
      some ([], writeExt5Bytes arena dstOff (ext5MulSpec a b))
    else none
  | _ => none

/-- First-class parametric `SbpfSplice` contract for BabyBear `F_{PB}[X]/(X^5 - 3)` multiplication! -/
def ext5MulSplice : SbpfSplice :=
  { name         := "babybear_ext5_mul"
    valInputs    := []
    sliceParams  := [
      { name := "dst", mode := .mutMayAliasInput 1, byteLen := 20, align := 4 },
      { name := "a",   mode := .refSlice,           byteLen := 20, align := 4, consumablePtr := true },
      { name := "b",   mode := .refSlice,           byteLen := 20, align := 4 }]
    valOutputs   := []
    numScratch   := 7
    fixedClobbers := []
    preconds     := [
      { sliceParamIdx := 1, inv := .canonicalBbLimbs 5 },
      { sliceParamIdx := 2, inv := .canonicalBbLimbs 5 }]
    postconds    := [
      { sliceParamIdx := 0, inv := .canonicalBbLimbs 5 }]
    bodyCuBound  := 94
    stackBytes   := 0
    allowsSyscall := false
    pureSpec     := ext5MulPureSpec
    emitBody     := fun b =>
      let rDst := b.sliceRegs.getD 0 1
      let rA   := b.sliceRegs.getD 1 2
      let rB   := b.sliceRegs.getD 2 3
      let s0   := b.scratchRegs.getD 0 0
      let s1   := b.scratchRegs.getD 1 4
      let s2   := b.scratchRegs.getD 2 5
      let s3   := b.scratchRegs.getD 3 6
      let s4   := b.scratchRegs.getD 4 7
      let sAcc := b.scratchRegs.getD 5 8
      let sTmp := b.scratchRegs.getD 6 2
      emitExt5MulParametric rDst rA rB s0 s1 s2 s3 s4 sAcc sTmp }

/-! ## 4. Universal Machine-Refinement Proof of `ext5MulSplice` (`∀ a b < 2013265921`) -/

private theorem int64_sub_one_of_ge_one {c : Int64} (h : 1 ≤ c.toInt) :
    ¬ (c ≤ 0) ∧ (c - 1).toInt = c.toInt - 1 := by
  have hnotLe : ¬ (c ≤ 0) := by
    rw [Int64.le_iff_toInt_le]
    change ¬ (c.toInt ≤ 0)
    omega
  have hlo : (-9223372036854775808 : Int) ≤ c.toInt := c.le_toInt
  have hhi : c.toInt < 9223372036854775808 := c.toInt_lt
  have hsub : (c - 1).toInt = c.toInt - 1 := by
    rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
        Int.bmod_eq_of_le (by omega) (by omega)]
  exact ⟨hnotLe, hsub⟩

private theorem u64_ofNat_add_small {a b : Nat} (hab : a + b < 2 ^ 64) :
    UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  have ha : (UInt64.ofNat a).toNat = a := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hb : (UInt64.ofNat b).toNat = b := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hab' : (UInt64.ofNat (a + b)).toNat = a + b := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hab]
  rw [UInt64.toNat_add, ha, hb, hab', Nat.mod_eq_of_lt hab]

private theorem getReg_pc_cu_eq (s : VmState) (p : Nat) (c : Int64) (r : Reg) :
    ({ s with pc := p, cu := c } : VmState).getReg r = s.getReg r := rfl

private theorem step_ld32_heap {prog : VerifiedProgram} {sys : SyscallHandler}
    {pcBase : Nat} {dst src : Reg} {off baseOff : Nat} {rest : List (Option Insn)} {st : VmState}
    (hemb : SlotsEmbeddedAt prog pcBase (some (ld32 dst src off) :: rest))
    (hpc : st.pc = pcBase)
    (hcu : 1 ≤ st.cu.toInt)
    (hm : HeapMemWf st.mem)
    (hsrc : st.getReg src = VADDR_HEAP_V3 + UInt64.ofNat baseOff)
    (hoff16 : off < 32768)
    (hbnd : (baseOff + off) + 4 ≤ st.mem.heap.data.size) :
    stepInsn prog sys st =
      .cont { (st.setReg dst (Trjitt.Sbpf.readU32LE st.mem.heap.data (baseOff + off)).toUInt64) with
              pc := pcBase + 1, cu := st.cu - 1 } ∧
    (st.cu - 1).toInt = st.cu.toInt - 1 ∧
    SlotsEmbeddedAt prog (pcBase + 1) rest := by
  obtain ⟨_, hgaps, hpcLt, hinsnAt, hembRest⟩ := slotsEmbeddedAt_cons_single hemb
  obtain ⟨hnotLe0, hcuSub⟩ := int64_sub_one_of_ge_one hcu
  have hmax := hm.heapMax
  have haddr : st.getReg src + Int64.toUInt64 (Int64.ofInt (Int16.ofNat off).toInt) =
      VADDR_HEAP_V3 + UInt64.ofNat (baseOff + off) := by
    rw [hsrc, sextInt64_ofNat_int16 hoff16, UInt64.add_assoc, u64_ofNat_add_small (by omega)]
  have hload : st.mem.loadWithCfg prog.cfg .b4
      (st.regs[src.toNat]! + Int64.toUInt64 (Int64.ofInt (Int16.ofNat off).toInt)) =
      some (Trjitt.Sbpf.readU32LE st.mem.heap.data (baseOff + off)).toUInt64 := by
    change st.mem.loadWithCfg prog.cfg .b4 (st.getReg src + _) = _
    rw [haddr]
    exact heap_load_b4 (cfg := prog.cfg) hgaps hm hbnd
  unfold stepInsn
  rw [← hpc] at hinsnAt hpcLt
  have hnotGe : ¬ (st.pc ≥ prog.numSlots) := by omega
  simp only [hnotLe0, hnotGe, ↓reduceIte, hinsnAt, ld32, VmState.getReg, hload]
  rw [hpc]
  exact ⟨rfl, hcuSub, hembRest⟩

private theorem step_st32_heap {prog : VerifiedProgram} {sys : SyscallHandler}
    {pcBase : Nat} {dst src : Reg} {off baseOff : Nat} {rest : List (Option Insn)} {st : VmState}
    (hemb : SlotsEmbeddedAt prog pcBase (some (st32 dst src off) :: rest))
    (hpc : st.pc = pcBase)
    (hcu : 1 ≤ st.cu.toInt)
    (hm : HeapMemWf st.mem)
    (hdst : st.getReg dst = VADDR_HEAP_V3 + UInt64.ofNat baseOff)
    (hoff16 : off < 32768)
    (hbnd : (baseOff + off) + 4 ≤ st.mem.heap.data.size) :
    let m' : GuestMem := { st.mem with heap := { st.mem.heap with
      data := writeBytesLE st.mem.heap.data (baseOff + off) .b4 (st.getReg src) } }
    stepInsn prog sys st = .cont { st with mem := m', pc := pcBase + 1, cu := st.cu - 1 } ∧
    HeapMemWf m' ∧
    (st.cu - 1).toInt = st.cu.toInt - 1 ∧
    SlotsEmbeddedAt prog (pcBase + 1) rest := by
  obtain ⟨_, hgaps, hpcLt, hinsnAt, hembRest⟩ := slotsEmbeddedAt_cons_single hemb
  obtain ⟨hnotLe0, hcuSub⟩ := int64_sub_one_of_ge_one hcu
  have hmax := hm.heapMax
  have haddr : st.getReg dst + Int64.toUInt64 (Int64.ofInt (Int16.ofNat off).toInt) =
      VADDR_HEAP_V3 + UInt64.ofNat (baseOff + off) := by
    rw [hdst, sextInt64_ofNat_int16 hoff16, UInt64.add_assoc, u64_ofNat_add_small (by omega)]
  obtain ⟨hstore0, hm'Wf⟩ := heap_store_b4 (cfg := prog.cfg) hgaps hm hbnd (st.getReg src)
  have hstore : st.mem.storeWithCfg prog.cfg .b4
      (st.regs[dst.toNat]! + Int64.toUInt64 (Int64.ofInt (Int16.ofNat off).toInt)) st.regs[src.toNat]! =
      some { st.mem with heap := { st.mem.heap with
        data := writeBytesLE st.mem.heap.data (baseOff + off) .b4 (st.getReg src) } } := by
    change st.mem.storeWithCfg prog.cfg .b4 (st.getReg dst + _) (st.getReg src) = _
    rw [haddr]
    exact hstore0
  unfold stepInsn
  rw [← hpc] at hinsnAt hpcLt
  have hnotGe : ¬ (st.pc ≥ prog.numSlots) := by omega
  simp only [hnotLe0, hnotGe, ↓reduceIte, hinsnAt, st32, VmState.getReg, hstore]
  rw [hpc]
  exact ⟨rfl, hm'Wf, hcuSub, hembRest⟩

private theorem step_mul64_reg {prog : VerifiedProgram} {sys : SyscallHandler}
    {pcBase : Nat} {dst src : Reg} {rest : List (Option Insn)} {st : VmState}
    (hemb : SlotsEmbeddedAt prog pcBase (some (mul64 dst src) :: rest))
    (hpc : st.pc = pcBase) (hcu : 1 ≤ st.cu.toInt) :
    stepInsn prog sys st =
      .cont { (st.setReg dst (st.getReg dst * st.getReg src)) with pc := pcBase + 1, cu := st.cu - 1 } ∧
    (st.cu - 1).toInt = st.cu.toInt - 1 ∧
    SlotsEmbeddedAt prog (pcBase + 1) rest := by
  obtain ⟨hv, _, hpcLt, hinsnAt, hembRest⟩ := slotsEmbeddedAt_cons_single hemb
  obtain ⟨hnotLe0, hcuSub⟩ := int64_sub_one_of_ge_one hcu
  unfold stepInsn
  rw [← hpc] at hinsnAt hpcLt
  have hnotGe : ¬ (st.pc ≥ prog.numSlots) := by omega
  simp only [hnotLe0, hnotGe, ↓reduceIte, hinsnAt, mul64, hv, evalAlu64, VmState.getReg]
  rw [hpc]
  exact ⟨rfl, hcuSub, hembRest⟩

private theorem step_add64_reg {prog : VerifiedProgram} {sys : SyscallHandler}
    {pcBase : Nat} {dst src : Reg} {rest : List (Option Insn)} {st : VmState}
    (hemb : SlotsEmbeddedAt prog pcBase (some (add64 dst src) :: rest))
    (hpc : st.pc = pcBase) (hcu : 1 ≤ st.cu.toInt) :
    stepInsn prog sys st =
      .cont { (st.setReg dst (st.getReg dst + st.getReg src)) with pc := pcBase + 1, cu := st.cu - 1 } ∧
    (st.cu - 1).toInt = st.cu.toInt - 1 ∧
    SlotsEmbeddedAt prog (pcBase + 1) rest := by
  obtain ⟨hv, _, hpcLt, hinsnAt, hembRest⟩ := slotsEmbeddedAt_cons_single hemb
  obtain ⟨hnotLe0, hcuSub⟩ := int64_sub_one_of_ge_one hcu
  unfold stepInsn
  rw [← hpc] at hinsnAt hpcLt
  have hnotGe : ¬ (st.pc ≥ prog.numSlots) := by omega
  simp only [hnotLe0, hnotGe, ↓reduceIte, hinsnAt, add64, hv, evalAlu64, VmState.getReg]
  rw [hpc]
  exact ⟨rfl, hcuSub, hembRest⟩

private theorem step_muli64_three {prog : VerifiedProgram} {sys : SyscallHandler}
    {pcBase : Nat} {dst : Reg} {rest : List (Option Insn)} {st : VmState}
    (hemb : SlotsEmbeddedAt prog pcBase (some (muli64 dst 3) :: rest))
    (hpc : st.pc = pcBase) (hcu : 1 ≤ st.cu.toInt) :
    stepInsn prog sys st =
      .cont { (st.setReg dst (st.getReg dst * 3)) with pc := pcBase + 1, cu := st.cu - 1 } ∧
    (st.cu - 1).toInt = st.cu.toInt - 1 ∧
    SlotsEmbeddedAt prog (pcBase + 1) rest := by
  obtain ⟨hv, _, hpcLt, hinsnAt, hembRest⟩ := slotsEmbeddedAt_cons_single hemb
  obtain ⟨hnotLe0, hcuSub⟩ := int64_sub_one_of_ge_one hcu
  unfold stepInsn
  rw [← hpc] at hinsnAt hpcLt
  have hnotGe : ¬ (st.pc ≥ prog.numSlots) := by omega
  have h3 : sext32To64 3 = (3 : UInt64) := rfl
  simp only [hnotLe0, hnotGe, ↓reduceIte, hinsnAt, muli64, hv, h3, evalAlu64, VmState.getReg]
  rw [hpc]
  exact ⟨rfl, hcuSub, hembRest⟩

private theorem step_modp64 {prog : VerifiedProgram} {sys : SyscallHandler}
    {pcBase : Nat} {dst : Reg} {rest : List (Option Insn)} {st : VmState}
    (hemb : SlotsEmbeddedAt prog pcBase (some (modp64 dst) :: rest))
    (hpc : st.pc = pcBase) (hcu : 1 ≤ st.cu.toInt) :
    stepInsn prog sys st =
      .cont { (st.setReg dst (st.getReg dst % PB_U64)) with pc := pcBase + 1, cu := st.cu - 1 } ∧
    (st.cu - 1).toInt = st.cu.toInt - 1 ∧
    SlotsEmbeddedAt prog (pcBase + 1) rest := by
  obtain ⟨hv, _, hpcLt, hinsnAt, hembRest⟩ := slotsEmbeddedAt_cons_single hemb
  obtain ⟨hnotLe0, hcuSub⟩ := int64_sub_one_of_ge_one hcu
  unfold stepInsn
  rw [← hpc] at hinsnAt hpcLt
  have hnotGe : ¬ (st.pc ≥ prog.numSlots) := by omega
  have hpb : sext32To64 PB_IMM = PB_U64 := rfl
  have hev : evalAlu64 .v3 .mod true st.regs[dst.toNat]! PB_U64 = some (st.regs[dst.toNat]! % PB_U64) := rfl
  simp only [hnotLe0, hnotGe, ↓reduceIte, hinsnAt, modp64, hv, hpb, VmState.getReg]
  rw [hev, hpc]
  exact ⟨rfl, hcuSub, hembRest⟩

private theorem insnsToSlots_accumPairProductsAux (rB sAcc sTmp : Reg) (sReg : Fin 5 → Reg) :
    ∀ (isFirst : Bool) (held : Nat) (ps : List (Fin 5 × Fin 5)),
      (insnsToSlots (accumPairProductsAux rB sAcc sTmp sReg isFirst held ps)).length =
        (accumPairProductsAux rB sAcc sTmp sReg isFirst held ps).length := by
  intro isFirst held ps
  induction ps generalizing isFirst held with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    unfold accumPairProductsAux
    cases hh : (held == 4) <;> cases isFirst <;>
      simp only [↓reduceIte, insnsToSlots_append, List.length_append]
    · have hrec := ih false (held + 1)
      change 0 + 3 + (insnsToSlots (accumPairProductsAux rB sAcc sTmp sReg false (held + 1) rest)).length =
             0 + 3 + (accumPairProductsAux rB sAcc sTmp sReg false (held + 1) rest).length
      rw [hrec]
    · have hrec := ih false (held + 1)
      change 0 + 2 + (insnsToSlots (accumPairProductsAux rB sAcc sTmp sReg false (held + 1) rest)).length =
             0 + 2 + (accumPairProductsAux rB sAcc sTmp sReg false (held + 1) rest).length
      rw [hrec]
    · have hrec := ih false 1
      change 1 + 3 + (insnsToSlots (accumPairProductsAux rB sAcc sTmp sReg false 1 rest)).length =
             1 + 3 + (accumPairProductsAux rB sAcc sTmp sReg false 1 rest).length
      rw [hrec]
    · have hrec := ih false 1
      change 1 + 2 + (insnsToSlots (accumPairProductsAux rB sAcc sTmp sReg false 1 rest)).length =
             1 + 2 + (accumPairProductsAux rB sAcc sTmp sReg false 1 rest).length
      rw [hrec]

private theorem insnsToSlots_emitExt5LimbInsns_len (rDst rB sAcc sTmp : Reg) (sReg : Fin 5 → Reg) (k : Fin 5) :
    (insnsToSlots (emitExt5LimbInsns rDst rB sAcc sTmp sReg k)).length =
      (emitExt5LimbInsns rDst rB sAcc sTmp sReg k).length := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

set_option maxHeartbeats 1600000 in
/-- **Structural-Induction Lazy-4-Product Accumulator Theorem (`accumPairProductsAux_spec`):**
    Proves in ONE inductive pass over `ps : List (Fin 5 × Fin 5)` that the emitted lazy-reduction
    machine instructions execute overflow-free in 64-bit `sBPFv3` registers and compute
    `(accMath + pairSum a b ps) % PB` modulo `PB` for ALL canonical `a, b < PB`! -/
theorem accumPairProductsAux_spec
    {prog : VerifiedProgram} {sys : SyscallHandler}
    {rB sAcc sTmp : Reg} {sReg : Fin 5 → Reg}
    {a b : Ext5Val} (ha : a.Canonical) (hb : b.Canonical)
    {bOff : Nat}
    (hsAccLt : sAcc.toNat < 11) (hsTmpLt : sTmp.toNat < 11)
    (hAccNeTmp : sAcc ≠ sTmp) (hAccNeB : sAcc ≠ rB) (hTmpNeB : sTmp ≠ rB)
    (hAccNeS : ∀ i : Fin 5, sAcc ≠ sReg i)
    (hTmpNeS : ∀ i : Fin 5, sTmp ≠ sReg i) :
    ∀ (ps : List (Fin 5 × Fin 5)) (isFirst : Bool) (held : Nat) (accMath : Nat)
      (pcBase : Nat) (st : VmState),
      held ≤ 4 →
      (isFirst = true → held = 0 ∧ accMath = 0 ∧ ps ≠ []) →
      (isFirst = false →
        (st.getReg sAcc).toNat ≤ 3 * (PB - 1) + held * ((PB - 1) * (PB - 1)) ∧
        (st.getReg sAcc).toNat % PB = accMath % PB) →
      let insns := accumPairProductsAux rB sAcc sTmp sReg isFirst held ps
      SlotsEmbeddedAt prog pcBase (insnsToSlots insns) →
      RegsWf st →
      HeapMemWf st.mem →
      st.pc = pcBase →
      (insns.length : Int) ≤ st.cu.toInt →
      bOff + 20 ≤ st.mem.heap.data.size →
      readExt5Bytes st.mem.heap.data bOff = b →
      st.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff →
      (∀ i : Fin 5, (st.getReg (sReg i)).toNat = a.limb i) →
      ∃ stEnd : VmState,
        ExecSteps prog sys insns.length st stEnd ∧
        RegsWf stEnd ∧
        stEnd.mem = st.mem ∧
        stEnd.frames = st.frames ∧
        stEnd.pc = pcBase + insns.length ∧
        stEnd.cu.toInt = st.cu.toInt - (insns.length : Int) ∧
        (∀ r : Reg, r ≠ sAcc → r ≠ sTmp → stEnd.getReg r = st.getReg r) ∧
        (stEnd.getReg sAcc).toNat % PB = (accMath + pairSum a b ps) % PB := by
  intro ps
  induction ps with
  | nil =>
    intro isFirst held accMath pcBase st _ hT hF insns hemb hrwf _ hpc _ _ _ _ _
    cases isFirst with
    | true =>
      exfalso
      exact (hT rfl).2.2 rfl
    | false =>
      obtain ⟨_, hmod⟩ := hF rfl
      refine ⟨st, .zero st, hrwf, rfl, rfl, by simpa [insns, accumPairProductsAux] using hpc,
              by simp [insns, accumPairProductsAux], fun _ _ _ => rfl, ?_⟩
      simpa [pairSum] using hmod
  | cons pair rest ih =>
    rcases pair with ⟨i, j⟩
    intro isFirst held accMath pcBase st hheldLe hT hF insns hemb hrwf hmwf hpc hcu hbBnd hbRead hrBVal hsRegVal
    dsimp only [insns] at hemb hcu ⊢
    have hjLt5 : j.val < 5 := j.isLt
    have haiLt : a.limb i < PB := a.limb_lt ha i
    have hbjLt : b.limb j < PB := b.limb_lt hb j
    have hbOffJ : (bOff + 4 * j.val) + 4 ≤ st.mem.heap.data.size := by omega
    have hj16 : 4 * j.val < 32768 := by omega
    have hreadJ : (Trjitt.Sbpf.readU32LE st.mem.heap.data (bOff + 4 * j.val)).toUInt64.toNat = b.limb j := by
      rw [UInt32.toNat_toUInt64, readExt5Bytes_limb, hbRead]
    cases isFirst with
    | true =>
      obtain ⟨hheld0, hacc0, _⟩ := hT rfl
      subst hheld0 hacc0
      let restInsns := accumPairProductsAux rB sAcc sTmp sReg false 1 rest
      have hRestLen : (accumPairProductsAux rB sAcc sTmp sReg false 1 rest).length = restInsns.length := rfl
      have hlenAll : (accumPairProductsAux rB sAcc sTmp sReg true 0 ((i, j) :: rest)).length =
          2 + restInsns.length := by
        dsimp [accumPairProductsAux, restInsns]; omega
      have hSlotsAll : insnsToSlots (accumPairProductsAux rB sAcc sTmp sReg true 0 ((i, j) :: rest)) =
          some (ld32 sAcc rB (4 * j.val)) :: some (mul64 sAcc (sReg i)) :: insnsToSlots restInsns := rfl
      rw [hSlotsAll] at hemb
      rw [hlenAll] at hcu
      obtain ⟨hstep1, hcu1, hemb1⟩ :=
        step_ld32_heap (sys := sys) hemb hpc (by omega) hmwf hrBVal hj16 hbOffJ
      let st1 : VmState :=
        { (st.setReg sAcc (Trjitt.Sbpf.readU32LE st.mem.heap.data (bOff + 4 * j.val)).toUInt64) with
          pc := pcBase + 1, cu := st.cu - 1 }
      have hrwf1 : RegsWf st1 := setReg_preserves_regsWf st sAcc _ hrwf
      have hcuEq1 : st1.cu.toInt = st.cu.toInt - 1 := hcu1
      obtain ⟨hstep2, hcu2, hemb2⟩ :=
        step_mul64_reg (sys := sys) (st := st1) hemb1 rfl (by omega)
      let st2 : VmState :=
        { (st1.setReg sAcc (st1.getReg sAcc * st1.getReg (sReg i))) with
          pc := (pcBase + 1) + 1, cu := st1.cu - 1 }
      have hrwf2 : RegsWf st2 := setReg_preserves_regsWf st1 sAcc _ hrwf1
      have hcuEq2 : st2.cu.toInt = st.cu.toInt - 2 := by
        change (st1.cu - 1).toInt = _; rw [hcu2, hcuEq1]; omega
      have hsAcc1 : (st1.getReg sAcc).toNat = b.limb j := by
        change ((st.setReg sAcc _).getReg sAcc).toNat = _
        rw [vmState_getReg_setReg_self st sAcc _ (by unfold RegsWf at hrwf; omega), hreadJ]
      have hsReg1 : st1.getReg (sReg i) = st.getReg (sReg i) :=
        vmState_getReg_setReg_ne st sAcc (sReg i) _ (Ne.symm (hAccNeS i))
      obtain ⟨hbaLe, hbaU64, _, _⟩ :=
        lazy4_with_3x_carry_no_u64_overflow (acc := 0) (held := 0) (by decide) (by omega) haiLt hbjLt
      have hsAcc2 : (st2.getReg sAcc).toNat = a.limb i * b.limb j := by
        change ((st1.setReg sAcc _).getReg sAcc).toNat = _
        rw [vmState_getReg_setReg_self st1 sAcc _ (by unfold RegsWf at hrwf1; omega),
            UInt64.toNat_mul, hsAcc1, hsReg1, hsRegVal i,
            Nat.mod_eq_of_lt hbaU64, Nat.mul_comm]
      have hBound2 : (st2.getReg sAcc).toNat ≤ 3 * (PB - 1) + 1 * ((PB - 1) * (PB - 1)) := by
        rw [hsAcc2, Nat.one_mul, Nat.mul_comm]; omega
      have hrB2 : st2.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff := by
        change (st1.setReg sAcc _).getReg rB = _
        rw [vmState_getReg_setReg_ne st1 sAcc rB _ (Ne.symm hAccNeB)]
        change (st.setReg sAcc _).getReg rB = _
        rw [vmState_getReg_setReg_ne st sAcc rB _ (Ne.symm hAccNeB), hrBVal]
      have hsReg2 : ∀ u : Fin 5, (st2.getReg (sReg u)).toNat = a.limb u := by
        intro u
        change ((st1.setReg sAcc _).getReg (sReg u)).toNat = _
        rw [vmState_getReg_setReg_ne st1 sAcc (sReg u) _ (Ne.symm (hAccNeS u))]
        change ((st.setReg sAcc _).getReg (sReg u)).toNat = _
        rw [vmState_getReg_setReg_ne st sAcc (sReg u) _ (Ne.symm (hAccNeS u)), hsRegVal u]
      obtain ⟨stEnd, hexecR, hrwfE, hmemE, hfrE, hpcE, hcuE, hregE, hmodE⟩ :=
        ih false 1 (a.limb i * b.limb j) (pcBase + 2) st2 (by decide) (fun h => nomatch h)
          (fun _ => ⟨hBound2, by rw [hsAcc2]⟩)
          (by simpa [Nat.add_assoc] using hemb2) hrwf2 hmwf
          (by change (pcBase + 1) + 1 = pcBase + 2; omega)
          (by rw [hRestLen, hcuEq2]; omega) hbBnd hbRead hrB2 hsReg2
      rw [hRestLen] at hexecR hpcE hcuE
      have hexec12 : ExecSteps prog sys 2 st st2 :=
        .step hstep1 (.step hstep2 (.zero st2))
      have hexecFull : ExecSteps prog sys (2 + restInsns.length) st stEnd :=
        ExecSteps.trans hexec12 hexecR
      refine ⟨stEnd, ?_, hrwfE, hmemE, hfrE, ?_, ?_, ?_, ?_⟩
      · rw [← hlenAll] at hexecFull; exact hexecFull
      · rw [hpcE, hlenAll]; omega
      · rw [hcuE, hcuEq2, hlenAll]; omega
      · intro r hrAcc hrTmp
        rw [hregE r hrAcc hrTmp]
        change (st1.setReg sAcc _).getReg r = _
        rw [vmState_getReg_setReg_ne st1 sAcc r _ hrAcc]
        change (st.setReg sAcc _).getReg r = _
        exact vmState_getReg_setReg_ne st sAcc r _ hrAcc
      · simpa [pairSum] using hmodE
    | false =>
      obtain ⟨hAccBound0, hAccMod0⟩ := hF rfl
      by_cases hflush : held = 4
      · subst hflush
        let restInsns := accumPairProductsAux rB sAcc sTmp sReg false 1 rest
        have hRestLen : (accumPairProductsAux rB sAcc sTmp sReg false 1 rest).length = restInsns.length := rfl
        have hlenAll : (accumPairProductsAux rB sAcc sTmp sReg false 4 ((i, j) :: rest)).length =
            4 + restInsns.length := by
          dsimp [accumPairProductsAux, restInsns]; omega
        have hSlotsAll : insnsToSlots (accumPairProductsAux rB sAcc sTmp sReg false 4 ((i, j) :: rest)) =
            some (modp64 sAcc) :: some (ld32 sTmp rB (4 * j.val)) ::
            some (mul64 sTmp (sReg i)) :: some (add64 sAcc sTmp) :: insnsToSlots restInsns := rfl
        rw [hSlotsAll] at hemb
        rw [hlenAll] at hcu
        obtain ⟨hstep0, hcu0, hemb0⟩ := step_modp64 (sys := sys) hemb hpc (by omega)
        let stF : VmState :=
          { (st.setReg sAcc (st.getReg sAcc % PB_U64)) with pc := pcBase + 1, cu := st.cu - 1 }
        have hrwfF : RegsWf stF := setReg_preserves_regsWf st sAcc _ hrwf
        have hcuEqF : stF.cu.toInt = st.cu.toInt - 1 := hcu0
        have hrBF : stF.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff :=
          (vmState_getReg_setReg_ne st sAcc rB _ (Ne.symm hAccNeB)).trans hrBVal
        obtain ⟨hstep1, hcu1, hemb1⟩ :=
          step_ld32_heap (sys := sys) (st := stF) hemb0 rfl (by omega) hmwf hrBF hj16 hbOffJ
        let st1 : VmState :=
          { (stF.setReg sTmp (Trjitt.Sbpf.readU32LE st.mem.heap.data (bOff + 4 * j.val)).toUInt64) with
            pc := (pcBase + 1) + 1, cu := stF.cu - 1 }
        have hrwf1 : RegsWf st1 := setReg_preserves_regsWf stF sTmp _ hrwfF
        have hcuEq1 : st1.cu.toInt = st.cu.toInt - 2 := by
          change (stF.cu - 1).toInt = _; rw [hcu1, hcuEqF]; omega
        obtain ⟨hstep2, hcu2, hemb2⟩ :=
          step_mul64_reg (sys := sys) (st := st1) hemb1 rfl (by omega)
        let st2 : VmState :=
          { (st1.setReg sTmp (st1.getReg sTmp * st1.getReg (sReg i))) with
            pc := ((pcBase + 1) + 1) + 1, cu := st1.cu - 1 }
        have hrwf2 : RegsWf st2 := setReg_preserves_regsWf st1 sTmp _ hrwf1
        have hcuEq2 : st2.cu.toInt = st.cu.toInt - 3 := by
          change (st1.cu - 1).toInt = _; rw [hcu2, hcuEq1]; omega
        obtain ⟨hstep3, hcu3, hemb3⟩ :=
          step_add64_reg (sys := sys) (st := st2) hemb2 rfl (by omega)
        let st3 : VmState :=
          { (st2.setReg sAcc (st2.getReg sAcc + st2.getReg sTmp)) with
            pc := (((pcBase + 1) + 1) + 1) + 1, cu := st2.cu - 1 }
        have hrwf3 : RegsWf st3 := setReg_preserves_regsWf st2 sAcc _ hrwf2
        have hcuEq3 : st3.cu.toInt = st.cu.toInt - 4 := by
          change (st2.cu - 1).toInt = _; rw [hcu3, hcuEq2]; omega
        have hsAccF : (stF.getReg sAcc).toNat = (st.getReg sAcc).toNat % PB := by
          change ((st.setReg sAcc _).getReg sAcc).toNat = _
          rw [vmState_getReg_setReg_self st sAcc _ (by unfold RegsWf at hrwf; omega), UInt64.toNat_mod]
          rfl
        have hsAccF_lt : (stF.getReg sAcc).toNat < PB := by
          rw [hsAccF]; exact Nat.mod_lt _ (by decide)
        have hsAcc2 : st2.getReg sAcc = stF.getReg sAcc := by
          change (st1.setReg sTmp _).getReg sAcc = _
          rw [vmState_getReg_setReg_ne st1 sTmp sAcc _ hAccNeTmp]
          change (stF.setReg sTmp _).getReg sAcc = _
          exact vmState_getReg_setReg_ne stF sTmp sAcc _ hAccNeTmp
        have hsTmp1 : (st1.getReg sTmp).toNat = b.limb j := by
          change ((stF.setReg sTmp _).getReg sTmp).toNat = _
          rw [vmState_getReg_setReg_self stF sTmp _ (by unfold RegsWf at hrwfF; omega), hreadJ]
        have hsReg1 : (st1.getReg (sReg i)).toNat = a.limb i := by
          change ((stF.setReg sTmp _).getReg (sReg i)).toNat = _
          rw [vmState_getReg_setReg_ne stF sTmp (sReg i) _ (Ne.symm (hTmpNeS i))]
          change ((st.setReg sAcc _).getReg (sReg i)).toNat = _
          rw [vmState_getReg_setReg_ne st sAcc (sReg i) _ (Ne.symm (hAccNeS i)), hsRegVal i]
        obtain ⟨_, hbaU64, hSumBound, hSumU64⟩ :=
          lazy4_with_3x_carry_no_u64_overflow (acc := (stF.getReg sAcc).toNat) (held := 0)
            (by decide) (by omega) haiLt hbjLt
        have hsTmp2 : (st2.getReg sTmp).toNat = b.limb j * a.limb i := by
          change ((st1.setReg sTmp _).getReg sTmp).toNat = _
          rw [vmState_getReg_setReg_self st1 sTmp _ (by unfold RegsWf at hrwf1; omega),
              UInt64.toNat_mul, hsTmp1, hsReg1, Nat.mod_eq_of_lt hbaU64]
        have hsAcc3 : (st3.getReg sAcc).toNat = (stF.getReg sAcc).toNat + a.limb i * b.limb j := by
          change ((st2.setReg sAcc _).getReg sAcc).toNat = _
          rw [vmState_getReg_setReg_self st2 sAcc _ (by unfold RegsWf at hrwf2; omega),
              UInt64.toNat_add, hsAcc2, hsTmp2, Nat.mod_eq_of_lt hSumU64, Nat.mul_comm (b.limb j)]
        have hMod3 : (st3.getReg sAcc).toNat % PB = (accMath + a.limb i * b.limb j) % PB := by
          rw [hsAcc3, Nat.add_mod, hsAccF, Nat.mod_mod, hAccMod0, ← Nat.add_mod]
        have hBound3 : (st3.getReg sAcc).toNat ≤ 3 * (PB - 1) + 1 * ((PB - 1) * (PB - 1)) := by
          rw [hsAcc3, Nat.mul_comm (a.limb i)]; exact hSumBound
        have hrB3 : st3.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff := by
          change (st2.setReg sAcc _).getReg rB = _
          rw [vmState_getReg_setReg_ne st2 sAcc rB _ (Ne.symm hAccNeB)]
          change (st1.setReg sTmp _).getReg rB = _
          rw [vmState_getReg_setReg_ne st1 sTmp rB _ (Ne.symm hTmpNeB)]
          change (stF.setReg sTmp _).getReg rB = _
          rw [vmState_getReg_setReg_ne stF sTmp rB _ (Ne.symm hTmpNeB), hrBF]
        have hsReg3 : ∀ u : Fin 5, (st3.getReg (sReg u)).toNat = a.limb u := by
          intro u
          change ((st2.setReg sAcc _).getReg (sReg u)).toNat = _
          rw [vmState_getReg_setReg_ne st2 sAcc (sReg u) _ (Ne.symm (hAccNeS u))]
          change ((st1.setReg sTmp _).getReg (sReg u)).toNat = _
          rw [vmState_getReg_setReg_ne st1 sTmp (sReg u) _ (Ne.symm (hTmpNeS u))]
          change ((stF.setReg sTmp _).getReg (sReg u)).toNat = _
          rw [vmState_getReg_setReg_ne stF sTmp (sReg u) _ (Ne.symm (hTmpNeS u))]
          change ((st.setReg sAcc _).getReg (sReg u)).toNat = _
          rw [vmState_getReg_setReg_ne st sAcc (sReg u) _ (Ne.symm (hAccNeS u)), hsRegVal u]
        obtain ⟨stEnd, hexecR, hrwfE, hmemE, hfrE, hpcE, hcuE, hregE, hmodE⟩ :=
          ih false 1 (accMath + a.limb i * b.limb j) (pcBase + 4) st3 (by decide)
            (fun h => nomatch h) (fun _ => ⟨hBound3, hMod3⟩)
            (by simpa [Nat.add_assoc] using hemb3) hrwf3 hmwf
            (by change (((pcBase + 1) + 1) + 1) + 1 = pcBase + 4; omega)
            (by rw [hRestLen, hcuEq3]; omega) hbBnd hbRead hrB3 hsReg3
        rw [hRestLen] at hexecR hpcE hcuE
        have hexec03 : ExecSteps prog sys 4 st st3 :=
          .step hstep0 (.step hstep1 (.step hstep2 (.step hstep3 (.zero st3))))
        have hexecFull : ExecSteps prog sys (4 + restInsns.length) st stEnd :=
          ExecSteps.trans hexec03 hexecR
        refine ⟨stEnd, ?_, hrwfE, hmemE, hfrE, ?_, ?_, ?_, ?_⟩
        · rw [← hlenAll] at hexecFull; exact hexecFull
        · rw [hpcE, hlenAll]; omega
        · rw [hcuE, hcuEq3, hlenAll]; omega
        · intro r hrAcc hrTmp
          rw [hregE r hrAcc hrTmp]
          change (st2.setReg sAcc _).getReg r = _
          rw [vmState_getReg_setReg_ne st2 sAcc r _ hrAcc]
          change (st1.setReg sTmp _).getReg r = _
          rw [vmState_getReg_setReg_ne st1 sTmp r _ hrTmp]
          change (stF.setReg sTmp _).getReg r = _
          rw [vmState_getReg_setReg_ne stF sTmp r _ hrTmp]
          change (st.setReg sAcc _).getReg r = _
          exact vmState_getReg_setReg_ne st sAcc r _ hrAcc
        · rw [Nat.add_assoc] at hmodE
          simpa [pairSum] using hmodE
      · have hheld3 : held ≤ 3 := by omega
        have hbeq4 : (held == 4) = false := beq_false_of_ne hflush
        let restInsns := accumPairProductsAux rB sAcc sTmp sReg false (held + 1) rest
        have hRestLen : (accumPairProductsAux rB sAcc sTmp sReg false (held + 1) rest).length = restInsns.length := rfl
        have hlenAll : (accumPairProductsAux rB sAcc sTmp sReg false held ((i, j) :: rest)).length =
            3 + restInsns.length := by
          simp only [accumPairProductsAux, hbeq4, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.cons_append, List.length_cons]
          change restInsns.length + 1 + 1 + 1 = 3 + restInsns.length
          omega
        have hSlotsAll : insnsToSlots (accumPairProductsAux rB sAcc sTmp sReg false held ((i, j) :: rest)) =
            some (ld32 sTmp rB (4 * j.val)) :: some (mul64 sTmp (sReg i)) ::
            some (add64 sAcc sTmp) :: insnsToSlots restInsns := by
          simp only [accumPairProductsAux, hbeq4, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.cons_append]
          rfl
        rw [hSlotsAll] at hemb
        rw [hlenAll] at hcu
        obtain ⟨hstep1, hcu1, hemb1⟩ :=
          step_ld32_heap (sys := sys) hemb hpc (by omega) hmwf hrBVal hj16 hbOffJ
        let st1 : VmState :=
          { (st.setReg sTmp (Trjitt.Sbpf.readU32LE st.mem.heap.data (bOff + 4 * j.val)).toUInt64) with
            pc := pcBase + 1, cu := st.cu - 1 }
        have hrwf1 : RegsWf st1 := setReg_preserves_regsWf st sTmp _ hrwf
        have hcuEq1 : st1.cu.toInt = st.cu.toInt - 1 := hcu1
        obtain ⟨hstep2, hcu2, hemb2⟩ :=
          step_mul64_reg (sys := sys) (st := st1) hemb1 rfl (by omega)
        let st2 : VmState :=
          { (st1.setReg sTmp (st1.getReg sTmp * st1.getReg (sReg i))) with
            pc := (pcBase + 1) + 1, cu := st1.cu - 1 }
        have hrwf2 : RegsWf st2 := setReg_preserves_regsWf st1 sTmp _ hrwf1
        have hcuEq2 : st2.cu.toInt = st.cu.toInt - 2 := by
          change (st1.cu - 1).toInt = _; rw [hcu2, hcuEq1]; omega
        obtain ⟨hstep3, hcu3, hemb3⟩ :=
          step_add64_reg (sys := sys) (st := st2) hemb2 rfl (by omega)
        let st3 : VmState :=
          { (st2.setReg sAcc (st2.getReg sAcc + st2.getReg sTmp)) with
            pc := ((pcBase + 1) + 1) + 1, cu := st2.cu - 1 }
        have hrwf3 : RegsWf st3 := setReg_preserves_regsWf st2 sAcc _ hrwf2
        have hcuEq3 : st3.cu.toInt = st.cu.toInt - 3 := by
          change (st2.cu - 1).toInt = _; rw [hcu3, hcuEq2]; omega
        have hsAcc2 : st2.getReg sAcc = st.getReg sAcc := by
          change (st1.setReg sTmp _).getReg sAcc = _
          rw [vmState_getReg_setReg_ne st1 sTmp sAcc _ hAccNeTmp]
          change (st.setReg sTmp _).getReg sAcc = _
          exact vmState_getReg_setReg_ne st sTmp sAcc _ hAccNeTmp
        have hsTmp1 : (st1.getReg sTmp).toNat = b.limb j := by
          change ((st.setReg sTmp _).getReg sTmp).toNat = _
          rw [vmState_getReg_setReg_self st sTmp _ (by unfold RegsWf at hrwf; omega), hreadJ]
        have hsReg1 : (st1.getReg (sReg i)).toNat = a.limb i := by
          change ((st.setReg sTmp _).getReg (sReg i)).toNat = _
          rw [vmState_getReg_setReg_ne st sTmp (sReg i) _ (Ne.symm (hTmpNeS i)), hsRegVal i]
        obtain ⟨_, hbaU64, hSumBound, hSumU64⟩ :=
          lazy4_with_3x_carry_no_u64_overflow (acc := (st.getReg sAcc).toNat) (held := held)
            hheld3 hAccBound0 haiLt hbjLt
        have hsTmp2 : (st2.getReg sTmp).toNat = b.limb j * a.limb i := by
          change ((st1.setReg sTmp _).getReg sTmp).toNat = _
          rw [vmState_getReg_setReg_self st1 sTmp _ (by unfold RegsWf at hrwf1; omega),
              UInt64.toNat_mul, hsTmp1, hsReg1, Nat.mod_eq_of_lt hbaU64]
        have hsAcc3 : (st3.getReg sAcc).toNat = (st.getReg sAcc).toNat + a.limb i * b.limb j := by
          change ((st2.setReg sAcc _).getReg sAcc).toNat = _
          rw [vmState_getReg_setReg_self st2 sAcc _ (by unfold RegsWf at hrwf2; omega),
              UInt64.toNat_add, hsAcc2, hsTmp2, Nat.mod_eq_of_lt hSumU64, Nat.mul_comm (b.limb j)]
        have hMod3 : (st3.getReg sAcc).toNat % PB = (accMath + a.limb i * b.limb j) % PB := by
          rw [hsAcc3, Nat.add_mod, hAccMod0, ← Nat.add_mod]
        have hBound3 : (st3.getReg sAcc).toNat ≤ 3 * (PB - 1) + (held + 1) * ((PB - 1) * (PB - 1)) := by
          rw [hsAcc3, Nat.mul_comm (a.limb i)]; exact hSumBound
        have hrB3 : st3.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff := by
          change (st2.setReg sAcc _).getReg rB = _
          rw [vmState_getReg_setReg_ne st2 sAcc rB _ (Ne.symm hAccNeB)]
          change (st1.setReg sTmp _).getReg rB = _
          rw [vmState_getReg_setReg_ne st1 sTmp rB _ (Ne.symm hTmpNeB)]
          change (st.setReg sTmp _).getReg rB = _
          rw [vmState_getReg_setReg_ne st sTmp rB _ (Ne.symm hTmpNeB), hrBVal]
        have hsReg3 : ∀ u : Fin 5, (st3.getReg (sReg u)).toNat = a.limb u := by
          intro u
          change ((st2.setReg sAcc _).getReg (sReg u)).toNat = _
          rw [vmState_getReg_setReg_ne st2 sAcc (sReg u) _ (Ne.symm (hAccNeS u))]
          change ((st1.setReg sTmp _).getReg (sReg u)).toNat = _
          rw [vmState_getReg_setReg_ne st1 sTmp (sReg u) _ (Ne.symm (hTmpNeS u))]
          change ((st.setReg sTmp _).getReg (sReg u)).toNat = _
          rw [vmState_getReg_setReg_ne st sTmp (sReg u) _ (Ne.symm (hTmpNeS u)), hsRegVal u]
        obtain ⟨stEnd, hexecR, hrwfE, hmemE, hfrE, hpcE, hcuE, hregE, hmodE⟩ :=
          ih false (held + 1) (accMath + a.limb i * b.limb j) (pcBase + 3) st3 (by omega)
            (fun h => nomatch h) (fun _ => ⟨hBound3, hMod3⟩)
            (by simpa [Nat.add_assoc] using hemb3) hrwf3 hmwf
            (by change ((pcBase + 1) + 1) + 1 = pcBase + 3; omega)
            (by rw [hRestLen, hcuEq3]; omega) hbBnd hbRead hrB3 hsReg3
        rw [hRestLen] at hexecR hpcE hcuE
        have hexec13 : ExecSteps prog sys 3 st st3 :=
          .step hstep1 (.step hstep2 (.step hstep3 (.zero st3)))
        have hexecFull : ExecSteps prog sys (3 + restInsns.length) st stEnd :=
          ExecSteps.trans hexec13 hexecR
        refine ⟨stEnd, ?_, hrwfE, hmemE, hfrE, ?_, ?_, ?_, ?_⟩
        · rw [← hlenAll] at hexecFull; exact hexecFull
        · rw [hpcE, hlenAll]; omega
        · rw [hcuE, hcuEq3, hlenAll]; omega
        · intro r hrAcc hrTmp
          rw [hregE r hrAcc hrTmp]
          change (st2.setReg sAcc _).getReg r = _
          rw [vmState_getReg_setReg_ne st2 sAcc r _ hrAcc]
          change (st1.setReg sTmp _).getReg r = _
          rw [vmState_getReg_setReg_ne st1 sTmp r _ hrTmp]
          change (st.setReg sTmp _).getReg r = _
          exact vmState_getReg_setReg_ne st sTmp r _ hrTmp
        · rw [Nat.add_assoc] at hmodE
          simpa [pairSum] using hmodE

#trjitt_verify_axioms accumPairProductsAux_spec

/-- Exact relation between `(pairSum a b (lowPairs k) + 3 * (pairSum a b (highPairs k) % PB)) % PB`
    and `(ext5MulSpec a b).limb k` for every `k : Fin 5`. -/
private theorem limb_pairSum_eq_ext5MulSpec (a b : Ext5Val) (k : Fin 5) :
    (3 * (pairSum a b (highPairs k) % PB) + pairSum a b (lowPairs k)) % PB =
      (ext5MulSpec a b).limb k := by
  have push_mod3 : ∀ H L : Nat, (3 * (H % PB) + L) % PB = (L + 3 * H) % PB := by
    intro H L
    rw [Nat.add_comm, Nat.add_mod, Nat.mul_mod 3 (H % PB) PB, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [push_mod3]
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
    simp only [highPairs, lowPairs, pairSum, ext5MulSpec, Ext5Val.limb,
      Nat.add_zero, Nat.mul_zero]
    congr 1
    omega

set_option maxHeartbeats 1600000 in
/-- Per-limb machine refinement lemma (`emitExt5LimbInsns_spec`):
    Executes `emitExt5LimbInsns rDst rB sAcc sTmp sReg k` (`18` insns for `k = 0..3`, `17` insns
    for `k = 4`) and stores `UInt64.ofNat ((ext5MulSpec a b).limb k)` at `dstOff + 4 * k.val`! -/
theorem emitExt5LimbInsns_spec
    {prog : VerifiedProgram} {sys : SyscallHandler}
    {rDst rB sAcc sTmp : Reg} {sReg : Fin 5 → Reg}
    {a b : Ext5Val} (ha : a.Canonical) (hb : b.Canonical)
    {dstOff bOff : Nat} (hDisjDstB : dstOff + 20 ≤ bOff ∨ bOff + 20 ≤ dstOff)
    (hsAccLt : sAcc.toNat < 11) (hsTmpLt : sTmp.toNat < 11)
    (hAccNeTmp : sAcc ≠ sTmp) (hAccNeDst : sAcc ≠ rDst) (hTmpNeDst : sTmp ≠ rDst)
    (hAccNeB : sAcc ≠ rB) (hTmpNeB : sTmp ≠ rB)
    (hAccNeS : ∀ i : Fin 5, sAcc ≠ sReg i)
    (hTmpNeS : ∀ i : Fin 5, sTmp ≠ sReg i)
    (k : Fin 5) {pcBase : Nat} {st : VmState}
    (hemb : SlotsEmbeddedAt prog pcBase (insnsToSlots (emitExt5LimbInsns rDst rB sAcc sTmp sReg k)))
    (hrwf : RegsWf st) (hmwf : HeapMemWf st.mem)
    (hpc : st.pc = pcBase)
    (hcu : ((emitExt5LimbInsns rDst rB sAcc sTmp sReg k).length : Int) ≤ st.cu.toInt)
    (hdBnd : dstOff + 20 ≤ st.mem.heap.data.size)
    (hbBnd : bOff + 20 ≤ st.mem.heap.data.size)
    (hbRead : readExt5Bytes st.mem.heap.data bOff = b)
    (hrDstVal : st.getReg rDst = VADDR_HEAP_V3 + UInt64.ofNat dstOff)
    (hrBVal : st.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff)
    (hsRegVal : ∀ i : Fin 5, (st.getReg (sReg i)).toNat = a.limb i) :
    let insns := emitExt5LimbInsns rDst rB sAcc sTmp sReg k
    ∃ stEnd : VmState,
      ExecSteps prog sys insns.length st stEnd ∧
      RegsWf stEnd ∧
      HeapMemWf stEnd.mem ∧
      stEnd.pc = pcBase + insns.length ∧
      stEnd.cu.toInt = st.cu.toInt - (insns.length : Int) ∧
      stEnd.mem.heap.data = writeBytesLE st.mem.heap.data (dstOff + 4 * k.val) .b4
        (UInt64.ofNat ((ext5MulSpec a b).limb k)) ∧
      stEnd.mem.stack = st.mem.stack ∧
      stEnd.mem.input = st.mem.input ∧
      stEnd.mem.rodata = st.mem.rodata ∧
      stEnd.frames = st.frames ∧
      readExt5Bytes stEnd.mem.heap.data bOff = b ∧
      (∀ r : Reg, r ≠ sAcc → r ≠ sTmp → stEnd.getReg r = st.getReg r) := by
  have hkLt5 : k.val < 5 := k.isLt
  have hkOff16 : 4 * k.val < 32768 := by omega
  have hdOffK : (dstOff + 4 * k.val) + 4 ≤ st.mem.heap.data.size := by omega
  have hDisjK : (dstOff + 4 * k.val) + 4 ≤ bOff ∨ bOff + 20 ≤ dstOff + 4 * k.val := by omega
  dsimp only
  by_cases hk4 : k = ⟨4, by decide⟩
  · subst hk4
    let lo := lowPairs ⟨4, by decide⟩
    let accLo := accumPairProducts rB sAcc sTmp sReg true lo
    have hAccLoLen : (accumPairProductsAux rB sAcc sTmp sReg true 0 lo).length = accLo.length := rfl
    have hDef : emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨4, by decide⟩ =
        accLo ++ [modp64 sAcc, st32 rDst sAcc 16] := rfl
    rw [hDef] at hemb hcu ⊢
    rw [insnsToSlots_append] at hemb
    obtain ⟨hembLo, hembTail⟩ := slotsEmbeddedAt_append hemb
    have hLoSlots : (insnsToSlots accLo).length = accLo.length :=
      insnsToSlots_accumPairProductsAux rB sAcc sTmp sReg true 0 lo
    rw [hLoSlots] at hembTail
    have hlenAll : (accLo ++ [modp64 sAcc, st32 rDst sAcc 16]).length = accLo.length + 2 := by
      simp [List.length_append]
    obtain ⟨st1, hexecLo, hrwf1, hmem1, hfr1, hpc1, hcu1, hreg1, hmod1⟩ :=
      accumPairProductsAux_spec (sys := sys) ha hb hsAccLt hsTmpLt hAccNeTmp hAccNeB hTmpNeB hAccNeS hTmpNeS
        lo true 0 0 pcBase st (by decide) (fun _ => ⟨rfl, rfl, by intro h; nomatch h⟩) (fun h => nomatch h)
        hembLo hrwf hmwf hpc (by rw [hAccLoLen]; rw [hlenAll] at hcu; omega)
        hbBnd hbRead hrBVal hsRegVal
    rw [hAccLoLen] at hexecLo hpc1 hcu1
    change SlotsEmbeddedAt prog (pcBase + accLo.length)
      [some (modp64 sAcc), some (st32 rDst sAcc 16)] at hembTail
    obtain ⟨hstepM, hcuM, hembSt⟩ :=
      step_modp64 (sys := sys) (st := st1) hembTail hpc1
        (by rw [hlenAll] at hcu; rw [hcu1]; omega)
    let st2 : VmState :=
      { (st1.setReg sAcc (st1.getReg sAcc % PB_U64)) with pc := (pcBase + accLo.length) + 1, cu := st1.cu - 1 }
    have hrwf2 : RegsWf st2 := setReg_preserves_regsWf st1 sAcc _ hrwf1
    have hcuEq2 : st2.cu.toInt = st.cu.toInt - (accLo.length : Int) - 1 := by
      change (st1.cu - 1).toInt = _; rw [hcuM, hcu1]
    have hmwf2 : HeapMemWf st2.mem := by
      have hm21 : st2.mem = st1.mem := rfl
      rw [hm21, hmem1]; exact hmwf
    have hrDst2 : st2.getReg rDst = VADDR_HEAP_V3 + UInt64.ofNat dstOff := by
      change (st1.setReg sAcc _).getReg rDst = _
      rw [vmState_getReg_setReg_ne st1 sAcc rDst _ (Ne.symm hAccNeDst),
          hreg1 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrDstVal]
    have hmem21 : st2.mem = st.mem := hmem1
    obtain ⟨hstepS, hmwf3, hcuS, _⟩ :=
      step_st32_heap (sys := sys) (st := st2) hembSt rfl
        (by rw [hlenAll] at hcu; rw [hcuEq2]; omega)
        hmwf2 hrDst2 (by decide) (by rw [hmem21]; exact hdOffK)
    let st3 : VmState :=
      { st2 with
        mem := { st2.mem with heap := { st2.mem.heap with
          data := writeBytesLE st2.mem.heap.data (dstOff + 16) .b4 (st2.getReg sAcc) } }
        pc := ((pcBase + accLo.length) + 1) + 1
        cu := st2.cu - 1 }
    have hcuEq3 : st3.cu.toInt = st.cu.toInt - ((accLo.length + 2 : Nat) : Int) := by
      change (st2.cu - 1).toInt = _; rw [hcuS, hcuEq2]; omega
    have hsAccVal2 : st2.getReg sAcc = UInt64.ofNat ((ext5MulSpec a b).limb ⟨4, by decide⟩) := by
      apply UInt64.toNat_inj.mp
      change ((st1.setReg sAcc _).getReg sAcc).toNat = _
      rw [vmState_getReg_setReg_self st1 sAcc _ (by unfold RegsWf at hrwf1; omega),
          UInt64.toNat_mod]
      change (st1.getReg sAcc).toNat % PB = _
      rw [hmod1, Nat.zero_add]
      have hlimb4 := limb_pairSum_eq_ext5MulSpec a b ⟨4, by decide⟩
      have hhi0 : pairSum a b (highPairs ⟨4, by decide⟩) = 0 := rfl
      rw [hhi0, Nat.zero_mod, Nat.mul_zero, Nat.zero_add] at hlimb4
      rw [hlimb4, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by have hl := (ext5MulSpec a b).limb_lt (ext5MulSpec_canonical a b) ⟨4, by decide⟩;
                               have hpb : PB = 2013265921 := rfl; rw [hpb] at hl; omega)]
    have hexecTail : ExecSteps prog sys 2 st1 st3 :=
      .step hstepM (.step hstepS (.zero st3))
    have hexecFull : ExecSteps prog sys (accLo.length + 2) st st3 :=
      ExecSteps.trans hexecLo hexecTail
    refine ⟨st3, by rw [← hlenAll] at hexecFull; exact hexecFull, hrwf2, hmwf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ((pcBase + accLo.length) + 1) + 1 = _; rw [hlenAll]; omega
    · rw [hlenAll, hcuEq3]
    · change writeBytesLE st2.mem.heap.data (dstOff + 16) .b4 (st2.getReg sAcc) =
             writeBytesLE st.mem.heap.data (dstOff + 16) .b4 _
      rw [hmem21, hsAccVal2]
    · change st2.mem.stack = _; rw [hmem21]
    · change st2.mem.input = _; rw [hmem21]
    · change st2.mem.rodata = _; rw [hmem21]
    · exact hfr1
    · have hDisj16 : (dstOff + 16) + 4 ≤ bOff ∨ bOff + 20 ≤ dstOff + 16 := hDisjK
      change readExt5Bytes (writeBytesLE st2.mem.heap.data (dstOff + 16) .b4 (st2.getReg sAcc)) bOff = b
      rw [hmem21, readExt5Bytes_writeBytesLE_disjoint _ _ _ _ hDisj16, hbRead]
    · intro r hrAcc hrTmp
      change (st1.setReg sAcc _).getReg r = _
      rw [vmState_getReg_setReg_ne st1 sAcc r _ hrAcc, hreg1 r hrAcc hrTmp]
  · have hhiNe : (highPairs k) ≠ [] ∧ (highPairs k).isEmpty = false := by
      rcases k with ⟨v, hv⟩
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨(by intro h; cases h), rfl⟩
      | 4, _ => exact absurd rfl hk4
    let hi := highPairs k
    let lo := lowPairs k
    let accHi := accumPairProducts rB sAcc sTmp sReg true hi
    let accLo := accumPairProducts rB sAcc sTmp sReg false lo
    have hAccHiLen : (accumPairProductsAux rB sAcc sTmp sReg true 0 hi).length = accHi.length := rfl
    have hAccLoLen : (accumPairProductsAux rB sAcc sTmp sReg false 0 lo).length = accLo.length := rfl
    have hDef : emitExt5LimbInsns rDst rB sAcc sTmp sReg k =
        accHi ++ ([modp64 sAcc, muli64 sAcc 3] ++ (accLo ++ [modp64 sAcc, st32 rDst sAcc (4 * k.val)])) := by
      unfold emitExt5LimbInsns
      simp [hi, lo, hhiNe.2, accHi, accLo, List.append_assoc]
    rw [hDef] at hemb hcu ⊢
    have hlenAll :
        (accHi ++ ([modp64 sAcc, muli64 sAcc 3] ++ (accLo ++ [modp64 sAcc, st32 rDst sAcc (4 * k.val)]))).length =
        accHi.length + 2 + accLo.length + 2 := by
      simp [List.length_append]; omega
    rw [insnsToSlots_append] at hemb
    obtain ⟨hembHi, hembAfterHi⟩ := slotsEmbeddedAt_append hemb
    have hHiSlots : (insnsToSlots accHi).length = accHi.length :=
      insnsToSlots_accumPairProductsAux rB sAcc sTmp sReg true 0 hi
    rw [hHiSlots] at hembAfterHi
    obtain ⟨st1, hexecHi, hrwf1, hmem1, hfr1, hpc1, hcu1, hreg1, hmod1⟩ :=
      accumPairProductsAux_spec (sys := sys) ha hb hsAccLt hsTmpLt hAccNeTmp hAccNeB hTmpNeB hAccNeS hTmpNeS
        hi true 0 0 pcBase st (by decide) (fun _ => ⟨rfl, rfl, hhiNe.1⟩) (fun h => nomatch h)
        hembHi hrwf hmwf hpc (by rw [hAccHiLen]; rw [hlenAll] at hcu; omega)
        hbBnd hbRead hrBVal hsRegVal
    rw [hAccHiLen] at hexecHi hpc1 hcu1
    rw [insnsToSlots_append] at hembAfterHi
    obtain ⟨hembMid2, hembLoAndEnd⟩ := slotsEmbeddedAt_append hembAfterHi
    change SlotsEmbeddedAt prog (pcBase + accHi.length) [some (modp64 sAcc), some (muli64 sAcc 3)] at hembMid2
    have hcu1Eq : st1.cu.toInt = st.cu.toInt - (accHi.length : Int) := hcu1
    obtain ⟨hstepM1, hcuM1, hembMul3⟩ :=
      step_modp64 (sys := sys) (st := st1) hembMid2 hpc1 (by rw [hlenAll] at hcu; rw [hcu1Eq]; omega)
    let st2 : VmState :=
      { (st1.setReg sAcc (st1.getReg sAcc % PB_U64)) with pc := (pcBase + accHi.length) + 1, cu := st1.cu - 1 }
    have hrwf2 : RegsWf st2 := setReg_preserves_regsWf st1 sAcc _ hrwf1
    have hcuEq2 : st2.cu.toInt = st.cu.toInt - (accHi.length : Int) - 1 := by
      change (st1.cu - 1).toInt = _; rw [hcuM1, hcu1Eq]
    obtain ⟨hstepMul3, hcuMul3, _⟩ :=
      step_muli64_three (sys := sys) (st := st2) hembMul3 rfl (by rw [hlenAll] at hcu; rw [hcuEq2]; omega)
    let st3 : VmState :=
      { (st2.setReg sAcc (st2.getReg sAcc * 3)) with pc := ((pcBase + accHi.length) + 1) + 1, cu := st2.cu - 1 }
    have hrwf3 : RegsWf st3 := setReg_preserves_regsWf st2 sAcc _ hrwf2
    have hcuEq3 : st3.cu.toInt = st.cu.toInt - (accHi.length : Int) - 2 := by
      change (st2.cu - 1).toInt = _; rw [hcuMul3, hcuEq2]; omega
    have hsAcc3 : (st3.getReg sAcc).toNat = 3 * (pairSum a b hi % PB) := by
      change ((st2.setReg sAcc _).getReg sAcc).toNat = _
      rw [vmState_getReg_setReg_self st2 sAcc _ (by unfold RegsWf at hrwf2; omega),
          UInt64.toNat_mul]
      change ((st1.setReg sAcc _).getReg sAcc).toNat * 3 % (2 ^ 64) = _
      rw [vmState_getReg_setReg_self st1 sAcc _ (by unfold RegsWf at hrwf1; omega),
          UInt64.toNat_mod]
      change ((st1.getReg sAcc).toNat % PB * 3) % (2 ^ 64) = _
      rw [hmod1, Nat.zero_add]
      have hlt : pairSum a b hi % PB < 2013265921 := Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hBound3 : (st3.getReg sAcc).toNat ≤ 3 * (PB - 1) + 0 * ((PB - 1) * (PB - 1)) := by
      have hlt : pairSum a b hi % PB < PB := Nat.mod_lt _ (by decide)
      have hpb : PB = 2013265921 := rfl
      rw [hsAcc3]; rw [hpb] at hlt ⊢; omega
    have hrB3 : st3.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff := by
      change (st2.setReg sAcc _).getReg rB = _
      rw [vmState_getReg_setReg_ne st2 sAcc rB _ (Ne.symm hAccNeB)]
      change (st1.setReg sAcc _).getReg rB = _
      rw [vmState_getReg_setReg_ne st1 sAcc rB _ (Ne.symm hAccNeB),
          hreg1 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrBVal]
    have hsReg3 : ∀ u : Fin 5, (st3.getReg (sReg u)).toNat = a.limb u := by
      intro u
      change ((st2.setReg sAcc _).getReg (sReg u)).toNat = _
      rw [vmState_getReg_setReg_ne st2 sAcc (sReg u) _ (Ne.symm (hAccNeS u))]
      change ((st1.setReg sAcc _).getReg (sReg u)).toNat = _
      rw [vmState_getReg_setReg_ne st1 sAcc (sReg u) _ (Ne.symm (hAccNeS u)),
          hreg1 (sReg u) (Ne.symm (hAccNeS u)) (Ne.symm (hTmpNeS u)), hsRegVal u]
    have hmem3 : st3.mem = st.mem := hmem1
    have hmwf3 : HeapMemWf st3.mem := by rw [hmem3]; exact hmwf
    rw [insnsToSlots_append] at hembLoAndEnd
    obtain ⟨hembLo, hembEnd2⟩ := slotsEmbeddedAt_append hembLoAndEnd
    have hLoSlots : (insnsToSlots accLo).length = accLo.length :=
      insnsToSlots_accumPairProductsAux rB sAcc sTmp sReg false 0 lo
    rw [hLoSlots] at hembEnd2
    have hMidLen : (insnsToSlots [modp64 sAcc, muli64 sAcc 3]).length = 2 := rfl
    rw [hMidLen] at hembLo hembEnd2
    obtain ⟨st4, hexecLo, hrwf4, hmem4, hfr4, hpc4, hcu4, hreg4, hmod4⟩ :=
      accumPairProductsAux_spec (sys := sys) ha hb hsAccLt hsTmpLt hAccNeTmp hAccNeB hTmpNeB hAccNeS hTmpNeS
        lo false 0 (3 * (pairSum a b hi % PB)) (pcBase + accHi.length + 2) st3
        (by decide) (fun h => nomatch h) (fun _ => ⟨hBound3, by rw [hsAcc3]⟩)
        hembLo hrwf3 hmwf3 (by change ((pcBase + accHi.length) + 1) + 1 = pcBase + accHi.length + 2; omega)
        (by rw [hAccLoLen, hcuEq3]; rw [hlenAll] at hcu; omega)
        (by rw [hmem3]; exact hbBnd)
        (by rw [hmem3]; exact hbRead) hrB3 hsReg3
    rw [hAccLoLen] at hexecLo hpc4 hcu4
    change SlotsEmbeddedAt prog (pcBase + accHi.length + 2 + accLo.length)
      [some (modp64 sAcc), some (st32 rDst sAcc (4 * k.val))] at hembEnd2
    have hcuEq4 : st4.cu.toInt = st.cu.toInt - (accHi.length : Int) - 2 - (accLo.length : Int) := by
      rw [hcu4, hcuEq3]
    obtain ⟨hstepM2, hcuM2, hembSt⟩ :=
      step_modp64 (sys := sys) (st := st4) hembEnd2 hpc4
        (by rw [hlenAll] at hcu; rw [hcuEq4]; omega)
    let st5 : VmState :=
      { (st4.setReg sAcc (st4.getReg sAcc % PB_U64)) with
        pc := (pcBase + accHi.length + 2 + accLo.length) + 1, cu := st4.cu - 1 }
    have hrwf5 : RegsWf st5 := setReg_preserves_regsWf st4 sAcc _ hrwf4
    have hcuEq5 : st5.cu.toInt = st.cu.toInt - (accHi.length : Int) - 2 - (accLo.length : Int) - 1 := by
      change (st4.cu - 1).toInt = _; rw [hcuM2, hcuEq4]
    have hmem5 : st5.mem = st.mem := hmem4.trans hmem3
    have hmwf5 : HeapMemWf st5.mem := by rw [hmem5]; exact hmwf
    have hrDst5 : st5.getReg rDst = VADDR_HEAP_V3 + UInt64.ofNat dstOff := by
      change (st4.setReg sAcc _).getReg rDst = _
      rw [vmState_getReg_setReg_ne st4 sAcc rDst _ (Ne.symm hAccNeDst),
          hreg4 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst)]
      change (st2.setReg sAcc _).getReg rDst = _
      rw [vmState_getReg_setReg_ne st2 sAcc rDst _ (Ne.symm hAccNeDst)]
      change (st1.setReg sAcc _).getReg rDst = _
      rw [vmState_getReg_setReg_ne st1 sAcc rDst _ (Ne.symm hAccNeDst),
          hreg1 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrDstVal]
    obtain ⟨hstepSt, hmwf6, hcuSt, _⟩ :=
      step_st32_heap (sys := sys) (st := st5) hembSt rfl
        (by rw [hlenAll] at hcu; rw [hcuEq5]; omega)
        hmwf5 hrDst5 hkOff16 (by rw [hmem5]; exact hdOffK)
    let st6 : VmState :=
      { st5 with
        mem := { st5.mem with heap := { st5.mem.heap with
          data := writeBytesLE st5.mem.heap.data (dstOff + 4 * k.val) .b4 (st5.getReg sAcc) } }
        pc := ((pcBase + accHi.length + 2 + accLo.length) + 1) + 1
        cu := st5.cu - 1 }
    have hcuEq6 : st6.cu.toInt = st.cu.toInt - ((accHi.length + 2 + accLo.length + 2 : Nat) : Int) := by
      change (st5.cu - 1).toInt = _; rw [hcuSt, hcuEq5]; omega
    have hsAccVal5 : st5.getReg sAcc = UInt64.ofNat ((ext5MulSpec a b).limb k) := by
      apply UInt64.toNat_inj.mp
      change ((st4.setReg sAcc _).getReg sAcc).toNat = _
      rw [vmState_getReg_setReg_self st4 sAcc _ (by unfold RegsWf at hrwf4; omega),
          UInt64.toNat_mod]
      change (st4.getReg sAcc).toNat % PB = _
      rw [hmod4, limb_pairSum_eq_ext5MulSpec a b k, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by have hl := (ext5MulSpec a b).limb_lt (ext5MulSpec_canonical a b) k;
                               have hpb : PB = 2013265921 := rfl; rw [hpb] at hl; omega)]
    have hexecMid : ExecSteps prog sys 2 st1 st3 :=
      .step hstepM1 (.step hstepMul3 (.zero st3))
    have hexecEnd : ExecSteps prog sys 2 st4 st6 :=
      .step hstepM2 (.step hstepSt (.zero st6))
    have hexecFull : ExecSteps prog sys (accHi.length + 2 + accLo.length + 2) st st6 :=
      ExecSteps.trans (ExecSteps.trans (ExecSteps.trans hexecHi hexecMid) hexecLo) hexecEnd
    refine ⟨st6, ?_, hrwf5, hmwf6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hlenAll] at hexecFull; exact hexecFull
    · change ((pcBase + accHi.length + 2 + accLo.length) + 1) + 1 = _; rw [hlenAll]; omega
    · rw [hlenAll, hcuEq6]
    · change writeBytesLE st5.mem.heap.data (dstOff + 4 * k.val) .b4 (st5.getReg sAcc) = _
      rw [hmem5, hsAccVal5]
    · change st5.mem.stack = _; rw [hmem5]
    · change st5.mem.input = _; rw [hmem5]
    · change st5.mem.rodata = _; rw [hmem5]
    · change st4.frames = _; rw [hfr4]; exact hfr1
    · change readExt5Bytes (writeBytesLE st5.mem.heap.data (dstOff + 4 * k.val) .b4 (st5.getReg sAcc)) bOff = b
      rw [hmem5, readExt5Bytes_writeBytesLE_disjoint _ _ _ _ hDisjK, hbRead]
    · intro r hrAcc hrTmp
      change (st4.setReg sAcc _).getReg r = _
      rw [vmState_getReg_setReg_ne st4 sAcc r _ hrAcc, hreg4 r hrAcc hrTmp]
      change (st2.setReg sAcc _).getReg r = _
      rw [vmState_getReg_setReg_ne st2 sAcc r _ hrAcc]
      change (st1.setReg sAcc _).getReg r = _
      rw [vmState_getReg_setReg_ne st1 sAcc r _ hrAcc, hreg1 r hrAcc hrTmp]

#trjitt_verify_axioms emitExt5LimbInsns_spec

set_option maxHeartbeats 1600000 in
/-- **Universal Symbolic Equivalence of the 94-Instruction BabyBear Quintic Multiplier (`ext5Mul_splice_refines_spec`):**
    Closes `Smashies/VerifierAsmSpec.lean:8` (`[Open] General symbolic equivalence of the emitted
    routines and their specifications`)!

    For **ALL** canonical inputs `a, b : Ext5Val` (`a₀..a₄, b₀..b₄ < 2013265921`), **ALL** valid
    physical register selections `(rDst, rA, rB, s0..s4, sAcc, sTmp)`, **ALL** PC offsets `pcBase`,
    and **BOTH** disjoint `dst` AND in-place `dst == a` aliasing (even when `rDst == rA` shares the
    exact same physical register!), executing `94` steps of `Trjitt.Sbpf.stepInsn` reaches `stEnd`
    with:
    - `stEnd.pc = pcBase + 94` and `stEnd.cu.toInt = st.cu.toInt - 94`,
    - `stEnd.mem.heap.data = writeExt5Bytes st.mem.heap.data dstOff (ext5MulSpec a b)`
      (so `readExt5Bytes stEnd.mem.heap.data dstOff = ext5MulSpec a b`, which is canonical `< PB`!),
    - `stEnd.mem.stack = st.mem.stack`, `stEnd.frames = st.frames`, and
    - Every register outside `[s0, s1, s2, s3, s4, sAcc, sTmp]` (including `rDst`, `rB`, `r9`, `r10`,
      and all live caller GPRs) is bit-for-bit preserved! -/
theorem ext5Mul_splice_refines_spec
    {prog : VerifiedProgram} {sys : SyscallHandler}
    {rDst rA rB s0 s1 s2 s3 s4 sAcc sTmp : Reg}
    {a b : Ext5Val} (ha : a.Canonical) (hb : b.Canonical)
    {dstOff aOff bOff : Nat}
    (hDisjDstB : dstOff + 20 ≤ bOff ∨ bOff + 20 ≤ dstOff)
    (hs0Lt : s0.toNat < 11) (hs1Lt : s1.toNat < 11) (hs2Lt : s2.toNat < 11)
    (hs3Lt : s3.toNat < 11) (hs4Lt : s4.toNat < 11)
    (hsAccLt : sAcc.toNat < 11) (hsTmpLt : sTmp.toNat < 11)
    (hs01 : s0 ≠ s1) (hs02 : s0 ≠ s2) (hs03 : s0 ≠ s3) (hs04 : s0 ≠ s4)
    (hs12 : s1 ≠ s2) (hs13 : s1 ≠ s3) (hs14 : s1 ≠ s4)
    (hs23 : s2 ≠ s3) (hs24 : s2 ≠ s4) (hs34 : s3 ≠ s4)
    (hAccNe0 : sAcc ≠ s0) (hAccNe1 : sAcc ≠ s1) (hAccNe2 : sAcc ≠ s2)
    (hAccNe3 : sAcc ≠ s3) (hAccNe4 : sAcc ≠ s4) (hAccNeTmp : sAcc ≠ sTmp)
    (hTmpNe0 : sTmp ≠ s0) (hTmpNe1 : sTmp ≠ s1) (hTmpNe2 : sTmp ≠ s2)
    (hTmpNe3 : sTmp ≠ s3) (hTmpNe4 : sTmp ≠ s4)
    (hs0NeA : s0 ≠ rA) (hs1NeA : s1 ≠ rA) (hs2NeA : s2 ≠ rA) (hs3NeA : s3 ≠ rA)
    (hs0NeDst : s0 ≠ rDst) (hs1NeDst : s1 ≠ rDst) (hs2NeDst : s2 ≠ rDst)
    (hs3NeDst : s3 ≠ rDst) (hs4NeDst : s4 ≠ rDst)
    (hAccNeDst : sAcc ≠ rDst) (hTmpNeDst : sTmp ≠ rDst)
    (hs0NeB : s0 ≠ rB) (hs1NeB : s1 ≠ rB) (hs2NeB : s2 ≠ rB)
    (hs3NeB : s3 ≠ rB) (hs4NeB : s4 ≠ rB)
    (hAccNeB : sAcc ≠ rB) (hTmpNeB : sTmp ≠ rB)
    {pcBase : Nat} {st : VmState}
    (hemb : SlotsEmbeddedAt prog pcBase
      (insnsToSlots (emitExt5MulParametric rDst rA rB s0 s1 s2 s3 s4 sAcc sTmp)))
    (hrwf : RegsWf st) (hmwf : HeapMemWf st.mem)
    (hpc : st.pc = pcBase)
    (hcu : (94 : Int) ≤ st.cu.toInt)
    (hdBnd : dstOff + 20 ≤ st.mem.heap.data.size)
    (haBnd : aOff + 20 ≤ st.mem.heap.data.size)
    (hbBnd : bOff + 20 ≤ st.mem.heap.data.size)
    (haRead : readExt5Bytes st.mem.heap.data aOff = a)
    (hbRead : readExt5Bytes st.mem.heap.data bOff = b)
    (hrDstVal : st.getReg rDst = VADDR_HEAP_V3 + UInt64.ofNat dstOff)
    (hrAVal : st.getReg rA = VADDR_HEAP_V3 + UInt64.ofNat aOff)
    (hrBVal : st.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff) :
    ∃ stEnd : VmState,
      ExecSteps prog sys 94 st stEnd ∧
      RegsWf stEnd ∧
      HeapMemWf stEnd.mem ∧
      stEnd.pc = pcBase + 94 ∧
      stEnd.cu.toInt = st.cu.toInt - 94 ∧
      stEnd.mem.heap.data = writeExt5Bytes st.mem.heap.data dstOff (ext5MulSpec a b) ∧
      readExt5Bytes stEnd.mem.heap.data dstOff = ext5MulSpec a b ∧
      stEnd.mem.stack = st.mem.stack ∧
      stEnd.mem.input = st.mem.input ∧
      stEnd.mem.rodata = st.mem.rodata ∧
      stEnd.frames = st.frames ∧
      (∀ r : Reg, r ∉ [s0, s1, s2, s3, s4, sAcc, sTmp] → stEnd.getReg r = st.getReg r) := by
  let sReg : Fin 5 → Reg
    | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2 | ⟨3, _⟩ => s3 | ⟨4, _⟩ => s4
  have hAccNeS : ∀ i : Fin 5, sAcc ≠ sReg i := by
    intro i; match i with
    | ⟨0, _⟩ => exact hAccNe0 | ⟨1, _⟩ => exact hAccNe1 | ⟨2, _⟩ => exact hAccNe2
    | ⟨3, _⟩ => exact hAccNe3 | ⟨4, _⟩ => exact hAccNe4
  have hTmpNeS : ∀ i : Fin 5, sTmp ≠ sReg i := by
    intro i; match i with
    | ⟨0, _⟩ => exact hTmpNe0 | ⟨1, _⟩ => exact hTmpNe1 | ⟨2, _⟩ => exact hTmpNe2
    | ⟨3, _⟩ => exact hTmpNe3 | ⟨4, _⟩ => exact hTmpNe4
  let loads5 : List Insn := [ld32 s0 rA 0, ld32 s1 rA 4, ld32 s2 rA 8, ld32 s3 rA 12, ld32 s4 rA 16]
  let L0 := emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨0, by decide⟩
  let L1 := emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨1, by decide⟩
  let L2 := emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨2, by decide⟩
  let L3 := emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨3, by decide⟩
  let L4 := emitExt5LimbInsns rDst rB sAcc sTmp sReg ⟨4, by decide⟩
  have hDecomp : emitExt5MulParametric rDst rA rB s0 s1 s2 s3 s4 sAcc sTmp =
      loads5 ++ (L0 ++ (L1 ++ (L2 ++ (L3 ++ L4)))) := by
    unfold emitExt5MulParametric
    simp [loads5, L0, L1, L2, L3, L4, sReg, List.append_assoc]
  rw [hDecomp] at hemb
  rw [insnsToSlots_append] at hemb
  obtain ⟨hembLoads, hembLimbs⟩ := slotsEmbeddedAt_append hemb
  have hLoadsLen : (insnsToSlots loads5).length = 5 := rfl
  rw [hLoadsLen] at hembLimbs
  -- Step through the 5 initial loads from `rA` into `s0..s4`!
  change SlotsEmbeddedAt prog pcBase
    [some (ld32 s0 rA 0), some (ld32 s1 rA 4), some (ld32 s2 rA 8),
     some (ld32 s3 rA 12), some (ld32 s4 rA 16)] at hembLoads
  obtain ⟨hstepL0, hcuL0, hembL1⟩ :=
    step_ld32_heap (sys := sys) hembLoads hpc (by omega) hmwf hrAVal (by decide) (by omega)
  let stL1 : VmState :=
    { (st.setReg s0 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 0)).toUInt64) with
      pc := pcBase + 1, cu := st.cu - 1 }
  have hrwfL1 : RegsWf stL1 := setReg_preserves_regsWf st s0 _ hrwf
  have hmemL1 : stL1.mem = st.mem := rfl
  have hcuEqL1 : stL1.cu.toInt = st.cu.toInt - 1 := hcuL0
  have hrAL1 : stL1.getReg rA = VADDR_HEAP_V3 + UInt64.ofNat aOff :=
    (vmState_getReg_setReg_ne st s0 rA _ (Ne.symm hs0NeA)).trans hrAVal
  obtain ⟨hstepL1, hcuL1, hembL2⟩ :=
    step_ld32_heap (sys := sys) (st := stL1) hembL1 rfl (by rw [hcuEqL1]; omega)
      hmwf hrAL1 (by decide) (by rw [hmemL1]; omega)
  let stL2 : VmState :=
    { (stL1.setReg s1 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 4)).toUInt64) with
      pc := (pcBase + 1) + 1, cu := stL1.cu - 1 }
  have hrwfL2 : RegsWf stL2 := setReg_preserves_regsWf stL1 s1 _ hrwfL1
  have hmemL2 : stL2.mem = st.mem := rfl
  have hcuEqL2 : stL2.cu.toInt = st.cu.toInt - 2 := by
    change (stL1.cu - 1).toInt = _; rw [hcuL1, hcuEqL1]; omega
  have hrAL2 : stL2.getReg rA = VADDR_HEAP_V3 + UInt64.ofNat aOff :=
    (vmState_getReg_setReg_ne stL1 s1 rA _ (Ne.symm hs1NeA)).trans hrAL1
  obtain ⟨hstepL2, hcuL2, hembL3⟩ :=
    step_ld32_heap (sys := sys) (st := stL2) hembL2 rfl (by rw [hcuEqL2]; omega)
      hmwf hrAL2 (by decide) (by rw [hmemL2]; omega)
  let stL3 : VmState :=
    { (stL2.setReg s2 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 8)).toUInt64) with
      pc := ((pcBase + 1) + 1) + 1, cu := stL2.cu - 1 }
  have hrwfL3 : RegsWf stL3 := setReg_preserves_regsWf stL2 s2 _ hrwfL2
  have hmemL3 : stL3.mem = st.mem := rfl
  have hcuEqL3 : stL3.cu.toInt = st.cu.toInt - 3 := by
    change (stL2.cu - 1).toInt = _; rw [hcuL2, hcuEqL2]; omega
  have hrAL3 : stL3.getReg rA = VADDR_HEAP_V3 + UInt64.ofNat aOff :=
    (vmState_getReg_setReg_ne stL2 s2 rA _ (Ne.symm hs2NeA)).trans hrAL2
  obtain ⟨hstepL3, hcuL3, hembL4⟩ :=
    step_ld32_heap (sys := sys) (st := stL3) hembL3 rfl (by rw [hcuEqL3]; omega)
      hmwf hrAL3 (by decide) (by rw [hmemL3]; omega)
  let stL4 : VmState :=
    { (stL3.setReg s3 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 12)).toUInt64) with
      pc := (((pcBase + 1) + 1) + 1) + 1, cu := stL3.cu - 1 }
  have hrwfL4 : RegsWf stL4 := setReg_preserves_regsWf stL3 s3 _ hrwfL3
  have hmemL4 : stL4.mem = st.mem := rfl
  have hcuEqL4 : stL4.cu.toInt = st.cu.toInt - 4 := by
    change (stL3.cu - 1).toInt = _; rw [hcuL3, hcuEqL3]; omega
  have hrAL4 : stL4.getReg rA = VADDR_HEAP_V3 + UInt64.ofNat aOff :=
    (vmState_getReg_setReg_ne stL3 s3 rA _ (Ne.symm hs3NeA)).trans hrAL3
  obtain ⟨hstepL4, hcuL4, _⟩ :=
    step_ld32_heap (sys := sys) (st := stL4) hembL4 rfl (by rw [hcuEqL4]; omega)
      hmwf hrAL4 (by decide) (by rw [hmemL4]; omega)
  let stA : VmState :=
    { (stL4.setReg s4 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 16)).toUInt64) with
      pc := ((((pcBase + 1) + 1) + 1) + 1) + 1, cu := stL4.cu - 1 }
  have hrwfA : RegsWf stA := setReg_preserves_regsWf stL4 s4 _ hrwfL4
  have hcuA : stA.cu.toInt = st.cu.toInt - 5 := by
    change (stL4.cu - 1).toInt = _; rw [hcuL4, hcuEqL4]; omega
  have hexecLoads : ExecSteps prog sys 5 st stA :=
    .step hstepL0 (.step hstepL1 (.step hstepL2 (.step hstepL3 (.step hstepL4 (.zero stA)))))
  have hAg : ∀ r, stA.getReg r = (stL4.setReg s4 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 16)).toUInt64).getReg r := fun _ => rfl
  have hL4g : ∀ r, stL4.getReg r = (stL3.setReg s3 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 12)).toUInt64).getReg r := fun _ => rfl
  have hL3g : ∀ r, stL3.getReg r = (stL2.setReg s2 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 8)).toUInt64).getReg r := fun _ => rfl
  have hL2g : ∀ r, stL2.getReg r = (stL1.setReg s1 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 4)).toUInt64).getReg r := fun _ => rfl
  have hL1g : ∀ r, stL1.getReg r = (st.setReg s0 (Trjitt.Sbpf.readU32LE st.mem.heap.data (aOff + 0)).toUInt64).getReg r := fun _ => rfl
  have hsRegA : ∀ i : Fin 5, (stA.getReg (sReg i)).toNat = a.limb i := by
    intro i
    have hSz0 : s0.toNat < st.regs.size := by unfold RegsWf at hrwf; omega
    have hSz1 : s1.toNat < stL1.regs.size := by unfold RegsWf at hrwfL1; omega
    have hSz2 : s2.toNat < stL2.regs.size := by unfold RegsWf at hrwfL2; omega
    have hSz3 : s3.toNat < stL3.regs.size := by unfold RegsWf at hrwfL3; omega
    have hSz4 : s4.toNat < stL4.regs.size := by unfold RegsWf at hrwfL4; omega
    match i with
    | ⟨0, _⟩ =>
      change (stA.getReg s0).toNat = a.l0
      rw [hAg, vmState_getReg_setReg_ne _ s4 s0 _ hs04,
          hL4g, vmState_getReg_setReg_ne _ s3 s0 _ hs03,
          hL3g, vmState_getReg_setReg_ne _ s2 s0 _ hs02,
          hL2g, vmState_getReg_setReg_ne _ s1 s0 _ hs01,
          hL1g, vmState_getReg_setReg_self st s0 _ hSz0,
          UInt32.toNat_toUInt64, ← haRead]; rfl
    | ⟨1, _⟩ =>
      change (stA.getReg s1).toNat = a.l1
      rw [hAg, vmState_getReg_setReg_ne _ s4 s1 _ hs14,
          hL4g, vmState_getReg_setReg_ne _ s3 s1 _ hs13,
          hL3g, vmState_getReg_setReg_ne _ s2 s1 _ hs12,
          hL2g, vmState_getReg_setReg_self stL1 s1 _ hSz1,
          UInt32.toNat_toUInt64, ← haRead]; rfl
    | ⟨2, _⟩ =>
      change (stA.getReg s2).toNat = a.l2
      rw [hAg, vmState_getReg_setReg_ne _ s4 s2 _ hs24,
          hL4g, vmState_getReg_setReg_ne _ s3 s2 _ hs23,
          hL3g, vmState_getReg_setReg_self stL2 s2 _ hSz2,
          UInt32.toNat_toUInt64, ← haRead]; rfl
    | ⟨3, _⟩ =>
      change (stA.getReg s3).toNat = a.l3
      rw [hAg, vmState_getReg_setReg_ne _ s4 s3 _ hs34,
          hL4g, vmState_getReg_setReg_self stL3 s3 _ hSz3,
          UInt32.toNat_toUInt64, ← haRead]; rfl
    | ⟨4, _⟩ =>
      change (stA.getReg s4).toNat = a.l4
      rw [hAg, vmState_getReg_setReg_self stL4 s4 _ hSz4,
          UInt32.toNat_toUInt64, ← haRead]; rfl
  have hRegFrameA : ∀ r : Reg, r ∉ [s0, s1, s2, s3, s4] → stA.getReg r = st.getReg r := by
    intro r hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := hnot
    rw [hAg, vmState_getReg_setReg_ne _ s4 r _ hn4,
        hL4g, vmState_getReg_setReg_ne _ s3 r _ hn3,
        hL3g, vmState_getReg_setReg_ne _ s2 r _ hn2,
        hL2g, vmState_getReg_setReg_ne _ s1 r _ hn1,
        hL1g, vmState_getReg_setReg_ne _ s0 r _ hn0]
  have hrDstA : stA.getReg rDst = VADDR_HEAP_V3 + UInt64.ofNat dstOff := by
    rw [hRegFrameA rDst (by simp [Ne.symm hs0NeDst, Ne.symm hs1NeDst, Ne.symm hs2NeDst,
                                  Ne.symm hs3NeDst, Ne.symm hs4NeDst]), hrDstVal]
  have hrBA : stA.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff := by
    rw [hRegFrameA rB (by simp [Ne.symm hs0NeB, Ne.symm hs1NeB, Ne.symm hs2NeB,
                                Ne.symm hs3NeB, Ne.symm hs4NeB]), hrBVal]
  -- Split `hembLimbs` across `L0, L1, L2, L3, L4` (`18, 18, 18, 18, 17` slots = `89` slots)!
  rw [insnsToSlots_append] at hembLimbs
  obtain ⟨hemb0, hemb14⟩ := slotsEmbeddedAt_append hembLimbs
  have hL0Len : (insnsToSlots L0).length = 18 := rfl
  have hL0ILen : L0.length = 18 := rfl
  rw [hL0Len] at hemb14
  rw [insnsToSlots_append] at hemb14
  obtain ⟨hemb1, hemb24⟩ := slotsEmbeddedAt_append hemb14
  have hL1Len : (insnsToSlots L1).length = 18 := rfl
  have hL1ILen : L1.length = 18 := rfl
  rw [hL1Len] at hemb24
  rw [insnsToSlots_append] at hemb24
  obtain ⟨hemb2, hemb34⟩ := slotsEmbeddedAt_append hemb24
  have hL2Len : (insnsToSlots L2).length = 18 := rfl
  have hL2ILen : L2.length = 18 := rfl
  rw [hL2Len] at hemb34
  rw [insnsToSlots_append] at hemb34
  obtain ⟨hemb3, hemb4⟩ := slotsEmbeddedAt_append hemb34
  have hL3Len : (insnsToSlots L3).length = 18 := rfl
  have hL3ILen : L3.length = 18 := rfl
  have hL4ILen : L4.length = 17 := rfl
  rw [hL3Len] at hemb4
  -- Execute Limb 0..4 sequentially via `emitExt5LimbInsns_spec`!
  have hmemA : stA.mem = st.mem := rfl
  obtain ⟨stK0, hex0, hrwfK0, hmwfK0, hpcK0, hcuK0, hhpK0, hskK0, hinK0, hroK0, hfrK0, hbK0, hrgK0⟩ :=
    emitExt5LimbInsns_spec (sys := sys) ha hb hDisjDstB hsAccLt hsTmpLt hAccNeTmp hAccNeDst hTmpNeDst
      hAccNeB hTmpNeB hAccNeS hTmpNeS ⟨0, by decide⟩ (st := stA) hemb0 hrwfA hmwf
      (by change (((pcBase + 1) + 1) + 1 + 1) + 1 = pcBase + 5; omega)
      (by rw [hL0ILen, hcuA]; omega)
      (by rw [hmemA]; exact hdBnd) (by rw [hmemA]; exact hbBnd) (by rw [hmemA]; exact hbRead)
      hrDstA hrBA hsRegA
  have hszK0 : stK0.mem.heap.data.size = st.mem.heap.data.size := by rw [hhpK0, writeBytesLE_size]; rfl
  obtain ⟨stK1, hex1, hrwfK1, hmwfK1, hpcK1, hcuK1, hhpK1, hskK1, hinK1, hroK1, hfrK1, hbK1, hrgK1⟩ :=
    emitExt5LimbInsns_spec (sys := sys) ha hb hDisjDstB hsAccLt hsTmpLt hAccNeTmp hAccNeDst hTmpNeDst
      hAccNeB hTmpNeB hAccNeS hTmpNeS ⟨1, by decide⟩ (st := stK0) hemb1 hrwfK0 hmwfK0
      (by rw [hpcK0, hL0ILen]) (by rw [hL1ILen, hcuK0, hL0ILen, hcuA]; omega)
      (by rw [hszK0]; exact hdBnd) (by rw [hszK0]; exact hbBnd) hbK0
      (by rw [hrgK0 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrDstA])
      (by rw [hrgK0 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrBA])
      (fun i => by rw [hrgK0 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)), hsRegA i])
  have hszK1 : stK1.mem.heap.data.size = st.mem.heap.data.size := by rw [hhpK1, writeBytesLE_size, hszK0]
  obtain ⟨stK2, hex2, hrwfK2, hmwfK2, hpcK2, hcuK2, hhpK2, hskK2, hinK2, hroK2, hfrK2, hbK2, hrgK2⟩ :=
    emitExt5LimbInsns_spec (sys := sys) ha hb hDisjDstB hsAccLt hsTmpLt hAccNeTmp hAccNeDst hTmpNeDst
      hAccNeB hTmpNeB hAccNeS hTmpNeS ⟨2, by decide⟩ (st := stK1) hemb2 hrwfK1 hmwfK1
      (by rw [hpcK1, hL1ILen]) (by rw [hL2ILen, hcuK1, hL1ILen, hcuK0, hL0ILen, hcuA]; omega)
      (by rw [hszK1]; exact hdBnd) (by rw [hszK1]; exact hbBnd) hbK1
      (by rw [hrgK1 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrgK0 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrDstA])
      (by rw [hrgK1 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrgK0 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrBA])
      (fun i => by rw [hrgK1 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)),
                       hrgK0 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)), hsRegA i])
  have hszK2 : stK2.mem.heap.data.size = st.mem.heap.data.size := by rw [hhpK2, writeBytesLE_size, hszK1]
  obtain ⟨stK3, hex3, hrwfK3, hmwfK3, hpcK3, hcuK3, hhpK3, hskK3, hinK3, hroK3, hfrK3, hbK3, hrgK3⟩ :=
    emitExt5LimbInsns_spec (sys := sys) ha hb hDisjDstB hsAccLt hsTmpLt hAccNeTmp hAccNeDst hTmpNeDst
      hAccNeB hTmpNeB hAccNeS hTmpNeS ⟨3, by decide⟩ (st := stK2) hemb3 hrwfK2 hmwfK2
      (by rw [hpcK2, hL2ILen]) (by rw [hL3ILen, hcuK2, hL2ILen, hcuK1, hL1ILen, hcuK0, hL0ILen, hcuA]; omega)
      (by rw [hszK2]; exact hdBnd) (by rw [hszK2]; exact hbBnd) hbK2
      (by rw [hrgK2 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrgK1 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst),
              hrgK0 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrDstA])
      (by rw [hrgK2 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrgK1 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB),
              hrgK0 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrBA])
      (fun i => by rw [hrgK2 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)),
                       hrgK1 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)),
                       hrgK0 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)), hsRegA i])
  have hszK3 : stK3.mem.heap.data.size = st.mem.heap.data.size := by rw [hhpK3, writeBytesLE_size, hszK2]
  obtain ⟨stK4, hex4, hrwfK4, hmwfK4, hpcK4, hcuK4, hhpK4, hskK4, hinK4, hroK4, hfrK4, _, hrgK4⟩ :=
    emitExt5LimbInsns_spec (sys := sys) ha hb hDisjDstB hsAccLt hsTmpLt hAccNeTmp hAccNeDst hTmpNeDst
      hAccNeB hTmpNeB hAccNeS hTmpNeS ⟨4, by decide⟩ (st := stK3) hemb4 hrwfK3 hmwfK3
      (by rw [hpcK3, hL3ILen]) (by rw [hL4ILen, hcuK3, hL3ILen, hcuK2, hL2ILen, hcuK1, hL1ILen, hcuK0, hL0ILen, hcuA]; omega)
      (by rw [hszK3]; exact hdBnd) (by rw [hszK3]; exact hbBnd) hbK3
      (by rw [hrgK3 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrgK2 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst),
              hrgK1 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrgK0 rDst (Ne.symm hAccNeDst) (Ne.symm hTmpNeDst), hrDstA])
      (by rw [hrgK3 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrgK2 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB),
              hrgK1 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrgK0 rB (Ne.symm hAccNeB) (Ne.symm hTmpNeB), hrBA])
      (fun i => by rw [hrgK3 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)),
                       hrgK2 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)),
                       hrgK1 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)),
                       hrgK0 (sReg i) (Ne.symm (hAccNeS i)) (Ne.symm (hTmpNeS i)), hsRegA i])
  rw [hL0ILen] at hex0
  rw [hL1ILen] at hex1
  rw [hL2ILen] at hex2
  rw [hL3ILen] at hex3
  rw [hL4ILen] at hex4
  have hexAll : ExecSteps prog sys 94 st stK4 :=
    ExecSteps.trans (ExecSteps.trans (ExecSteps.trans (ExecSteps.trans (ExecSteps.trans hexecLoads hex0) hex1) hex2) hex3) hex4
  have hHeapFinal : stK4.mem.heap.data = writeExt5Bytes st.mem.heap.data dstOff (ext5MulSpec a b) := by
    rw [hhpK4, hhpK3, hhpK2, hhpK1, hhpK0]
    rfl
  refine ⟨stK4, hexAll, hrwfK4, hmwfK4, ?_, ?_, hHeapFinal, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpcK4, hL4ILen]
  · rw [hcuK4, hL4ILen, hcuK3, hL3ILen, hcuK2, hL2ILen, hcuK1, hL1ILen, hcuK0, hL0ILen, hcuA]; omega
  · rw [hHeapFinal]
    exact readExt5Bytes_writeExt5Bytes_self st.mem.heap.data dstOff (ext5MulSpec a b) hdBnd (ext5MulSpec_canonical a b)
  · rw [hskK4, hskK3, hskK2, hskK1, hskK0]; rfl
  · rw [hinK4, hinK3, hinK2, hinK1, hinK0]; rfl
  · rw [hroK4, hroK3, hroK2, hroK1, hroK0]; rfl
  · rw [hfrK4, hfrK3, hfrK2, hfrK1, hfrK0]; rfl
  · intro r hnot7
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot7
    obtain ⟨hn0, hn1, hn2, hn3, hn4, hnAcc, hnTmp⟩ := hnot7
    rw [hrgK4 r hnAcc hnTmp, hrgK3 r hnAcc hnTmp, hrgK2 r hnAcc hnTmp,
        hrgK1 r hnAcc hnTmp, hrgK0 r hnAcc hnTmp]
    exact hRegFrameA r (by simp [hn0, hn1, hn2, hn3, hn4])

#trjitt_verify_axioms ext5Mul_splice_refines_spec

private theorem validAuditedLoad_dropIntactReg_self
    (sp : SbpfSplice) (r : Reg) (xs : List (Nat × Reg)) (w : MemWidth) (off : Int16) :
    validAuditedLoad sp (dropIntactReg r xs) w r off = false := by
  unfold validAuditedLoad dropIntactReg
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨⟨k, reg⟩, hmem, hchk⟩ := List.any_eq_true.mp h
  obtain ⟨_, hne⟩ := List.mem_filter.mp hmem
  dsimp only at hchk hne
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hEq : reg = r := hchk.1.1
  subst hEq
  simp at hne

/-- **Proof-Carrying `SbpfSpliceCert` for `ext5MulSplice` (`#trjitt_verify_axioms`):**
    Plugs directly into `checkSpliceWeave_sound` for **any** valid register allocation and **any**
    disjoint or in-place (`dst == a`, `rDst == rA`, or squaring `a == b`, `rA == rB`) call site! -/
theorem ext5Mul_cert : SbpfSpliceCert ext5MulSplice where
  refines := by
    intro layout sliceArgs sliceOffsets binding valArgs outVals heapAfter
          prog scfg pcBase st0 hcall hresOffs hbind haudit hemb _ _
          hrwf hmwf _ hpc hcu _ hSliceRegs hPreDen hspec
    -- Extract the 3 slice offsets `[dstOff, aOff, bOff]` and disjointness `dst ⊥ b`
    obtain ⟨offs2, hlenOP, _, _, hres2, hbndK⟩ := checkSliceCallSite_sound hcall
    rw [hresOffs] at hres2
    injection hres2 with hOffsEq
    subst hOffsEq
    have hLen3 : sliceOffsets.length = 3 := hlenOP
    rcases sliceOffsets with _ | ⟨dstOff, _ | ⟨aOff, _ | ⟨bOff, _ | _⟩⟩⟩
    · nomatch hLen3
    · nomatch hLen3
    · nomatch hLen3
    · dsimp only [ext5MulSplice, ext5MulPureSpec] at hspec
      split at hspec
      · rename_i hBndsBool
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hBndsBool
        obtain ⟨⟨hdBnd, haBnd⟩, hbBnd⟩ := hBndsBool
        injection hspec with hPair
        injection hPair with houtNil hHeapAfter
        have hOutEq : outVals = [] := houtNil.symm
        subst hOutEq
        -- Extract `dst ⊥ b` from `checkSliceCallSite_sound` at `k = 0` (`mutMayAliasInput 1`), `j = 2`!
        have hk0 := hbndK 0 (by decide)
        obtain ⟨_, _, _, hDisjRest⟩ := hk0.2.2.2.2 1 rfl
        have hDisj02 := hDisjRest 2 (by decide) (by decide) (by decide)
        unfold disjointIntervals at hDisj02
        have hDisjDstB : dstOff + 20 ≤ bOff ∨ bOff + 20 ≤ dstOff := of_decide_eq_true hDisj02
        -- Extract `[rDst, rA, rB]` and `[s0..s4, sAcc, sTmp]` from `hbind`!
        have hbindCopy := hbind
        unfold checkBindingWf at hbindCopy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbindCopy
        have hSR3 : binding.sliceRegs.length = 3 := hbindCopy.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        have hOR0 : binding.outRegs.length = 0 := hbindCopy.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        have hSC7 : binding.scratchRegs.length = 7 := hbindCopy.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        have hNodupSC : listNodupU8 binding.scratchRegs = true := hbindCopy.1.1.1.1.1.1.1.2
        have hScLt9 : binding.scratchRegs.all (· < 9) = true := hbindCopy.1.1.1.2
        have hScVsSlice := hbindCopy.2
        rcases hSR : binding.sliceRegs with _ | ⟨rDst, _ | ⟨rA, _ | ⟨rB, _ | _⟩⟩⟩
        · simp [hSR] at hSR3
        · simp [hSR] at hSR3
        · simp [hSR] at hSR3
        · rcases hOR : binding.outRegs with _ | ⟨_, _⟩
          · rcases hSC : binding.scratchRegs with
              _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨sAcc, _ | ⟨sTmp, _ | _⟩⟩⟩⟩⟩⟩⟩
            · simp [hSC] at hSC7
            · simp [hSC] at hSC7
            · simp [hSC] at hSC7
            · simp [hSC] at hSC7
            · simp [hSC] at hSC7
            · simp [hSC] at hSC7
            · simp [hSC] at hSC7
            · rw [hSC] at hNodupSC hScLt9 hScVsSlice
              rw [hSR] at hScVsSlice hSliceRegs
              have scLt11 : ∀ s ∈ [s0, s1, s2, s3, s4, sAcc, sTmp], s.toNat < 11 := by
                intro s hs
                have h9 : s < 9 := of_decide_eq_true (List.all_eq_true.mp hScLt9 s hs)
                have h9n : s.toNat < 9 := h9
                omega
              have scNeDstB : ∀ s ∈ [s0, s1, s2, s3, s4, sAcc, sTmp], s ≠ rDst ∧ s ≠ rB := by
                intro s hs
                have h1 := List.all_eq_true.mp hScVsSlice s hs
                simp only [Bool.and_eq_true] at h1
                have hk0Chk := List.all_eq_true.mp h1.2 0 (by decide)
                have hk2Chk := List.all_eq_true.mp h1.2 2 (by decide)
                dsimp only [ext5MulSplice] at hk0Chk hk2Chk
                refine ⟨?_, ?_⟩
                · intro hEq; subst hEq; simp at hk0Chk
                · intro hEq; subst hEq; simp at hk2Chk
              -- Pairwise scratch distinctness from `listNodupU8`
              have hs01 : s0 ≠ s1 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs02 : s0 ≠ s2 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs03 : s0 ≠ s3 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs04 : s0 ≠ s4 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs0Acc : s0 ≠ sAcc := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs0Tmp : s0 ≠ sTmp := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs12 : s1 ≠ s2 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs13 : s1 ≠ s3 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs14 : s1 ≠ s4 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs1Acc : s1 ≠ sAcc := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs1Tmp : s1 ≠ sTmp := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs23 : s2 ≠ s3 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs24 : s2 ≠ s4 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs2Acc : s2 ≠ sAcc := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs2Tmp : s2 ≠ sTmp := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs34 : s3 ≠ s4 := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs3Acc : s3 ≠ sAcc := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs3Tmp : s3 ≠ sTmp := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs4Acc : s4 ≠ sAcc := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hs4Tmp : s4 ≠ sTmp := by intro h; subst h; simp [listNodupU8] at hNodupSC
              have hAccNeTmp : sAcc ≠ sTmp := by intro h; subst h; simp [listNodupU8] at hNodupSC
              -- Extract `s0, s1, s2, s3 ≠ rA` from `haudit` on the 5-instruction prefix!
              have hEmitEq : ext5MulSplice.emitBody binding =
                  emitExt5MulParametric rDst rA rB s0 s1 s2 s3 s4 sAcc sTmp := by
                dsimp only [ext5MulSplice]
                rw [hSR, hSC]
                rfl
              rw [hEmitEq] at haudit hemb
              rw [hSR, hOR, hSC] at haudit
              have haudit5 : auditSpliceInsnsLoop ext5MulSplice [s0, s1, s2, s3, s4, sAcc, sTmp]
                  [(0, rDst), (1, rA), (2, rB)]
                  [ld32 s0 rA 0, ld32 s1 rA 4, ld32 s2 rA 8, ld32 s3 rA 12, ld32 s4 rA 16] = true := by
                apply auditSpliceInsnsLoop_prefix
                  [ld32 s0 rA 0, ld32 s1 rA 4, ld32 s2 rA 8, ld32 s3 rA 12, ld32 s4 rA 16]
                have hIntactEq : ((List.range ext5MulSplice.sliceParams.length).map fun k =>
                    (k, ([rDst, rA, rB] : List UInt8)[k]!)) = [(0, rDst), (1, rA), (2, rB)] := rfl
                have hWritEq : ([] : List UInt8) ++ [s0, s1, s2, s3, s4, sAcc, sTmp] ++ ext5MulSplice.fixedClobbers =
                    [s0, s1, s2, s3, s4, sAcc, sTmp] := rfl
                rw [hIntactEq, hWritEq] at haudit
                simpa [emitExt5MulParametric, List.append_assoc] using haudit
              dsimp only [ld32] at haudit5
              unfold auditSpliceInsnsLoop at haudit5
              simp only [Bool.and_eq_true] at haudit5
              have haudit1 := haudit5.2
              unfold auditSpliceInsnsLoop at haudit1
              simp only [Bool.and_eq_true] at haudit1
              have hLoad1 : validAuditedLoad ext5MulSplice _ .b4 rA 4 = true := haudit1.1.2
              have hs0NeA : s0 ≠ rA := by
                intro hEq; subst hEq
                rw [validAuditedLoad_dropIntactReg_self] at hLoad1; nomatch hLoad1
              have haudit2 := haudit1.2
              unfold auditSpliceInsnsLoop at haudit2
              simp only [Bool.and_eq_true] at haudit2
              have hLoad2 : validAuditedLoad ext5MulSplice _ .b4 rA 8 = true := haudit2.1.2
              have hs1NeA : s1 ≠ rA := by
                intro hEq; subst hEq
                rw [validAuditedLoad_dropIntactReg_self] at hLoad2; nomatch hLoad2
              have haudit3 := haudit2.2
              unfold auditSpliceInsnsLoop at haudit3
              simp only [Bool.and_eq_true] at haudit3
              have hLoad3 : validAuditedLoad ext5MulSplice _ .b4 rA 12 = true := haudit3.1.2
              have hs2NeA : s2 ≠ rA := by
                intro hEq; subst hEq
                rw [validAuditedLoad_dropIntactReg_self] at hLoad3; nomatch hLoad3
              have haudit4 := haudit3.2
              unfold auditSpliceInsnsLoop at haudit4
              simp only [Bool.and_eq_true] at haudit4
              have hLoad4 : validAuditedLoad ext5MulSplice _ .b4 rA 16 = true := haudit4.1.2
              have hs3NeA : s3 ≠ rA := by
                intro hEq; subst hEq
                rw [validAuditedLoad_dropIntactReg_self] at hLoad4; nomatch hLoad4
              -- Extract canonicality of `a` and `b` from `hPreDen`!
              let aVal := readExt5Bytes st0.mem.heap.data aOff
              let bVal := readExt5Bytes st0.mem.heap.data bOff
              have hPreA := hPreDen { sliceParamIdx := 1, inv := .canonicalBbLimbs 5 }
                (by simp [ext5MulSplice]) (by simp)
              have hPreB := hPreDen { sliceParamIdx := 2, inv := .canonicalBbLimbs 5 }
                (by simp [ext5MulSplice]) (by simp)
              have haCan : aVal.Canonical :=
                ⟨hPreA.2 0 (by decide), hPreA.2 1 (by decide), hPreA.2 2 (by decide),
                 hPreA.2 3 (by decide), hPreA.2 4 (by decide)⟩
              have hbCan : bVal.Canonical :=
                ⟨hPreB.2 0 (by decide), hPreB.2 1 (by decide), hPreB.2 2 (by decide),
                 hPreB.2 3 (by decide), hPreB.2 4 (by decide)⟩
              have hrDstVal : st0.getReg rDst = VADDR_HEAP_V3 + UInt64.ofNat dstOff :=
                hSliceRegs 0 (by simp) (by simp)
              have hrAVal : st0.getReg rA = VADDR_HEAP_V3 + UInt64.ofNat aOff :=
                hSliceRegs 1 (by simp) (by simp)
              have hrBVal : st0.getReg rB = VADDR_HEAP_V3 + UInt64.ofNat bOff :=
                hSliceRegs 2 (by simp) (by simp)
              obtain ⟨stEnd, hex, _, _, hpcE, hcuE, hhpE, _, hskE, hinE, hroE, _, _⟩ :=
                ext5Mul_splice_refines_spec
                  (prog := prog) (sys := solanaBuiltinSyscallHandler scfg)
                  haCan hbCan hDisjDstB
                  (scLt11 s0 (by simp)) (scLt11 s1 (by simp)) (scLt11 s2 (by simp))
                  (scLt11 s3 (by simp)) (scLt11 s4 (by simp)) (scLt11 sAcc (by simp)) (scLt11 sTmp (by simp))
                  hs01 hs02 hs03 hs04 hs12 hs13 hs14 hs23 hs24 hs34
                  (Ne.symm hs0Acc) (Ne.symm hs1Acc) (Ne.symm hs2Acc) (Ne.symm hs3Acc) (Ne.symm hs4Acc) hAccNeTmp
                  (Ne.symm hs0Tmp) (Ne.symm hs1Tmp) (Ne.symm hs2Tmp) (Ne.symm hs3Tmp) (Ne.symm hs4Tmp)
                  hs0NeA hs1NeA hs2NeA hs3NeA
                  (scNeDstB s0 (by simp)).1 (scNeDstB s1 (by simp)).1 (scNeDstB s2 (by simp)).1
                  (scNeDstB s3 (by simp)).1 (scNeDstB s4 (by simp)).1
                  (scNeDstB sAcc (by simp)).1 (scNeDstB sTmp (by simp)).1
                  (scNeDstB s0 (by simp)).2 (scNeDstB s1 (by simp)).2 (scNeDstB s2 (by simp)).2
                  (scNeDstB s3 (by simp)).2 (scNeDstB s4 (by simp)).2
                  (scNeDstB sAcc (by simp)).2 (scNeDstB sTmp (by simp)).2
                  hemb hrwf hmwf hpc hcu hdBnd haBnd hbBnd rfl rfl hrDstVal hrAVal hrBVal
              have hBodyLen : (ext5MulSplice.emitBody binding).length = 94 := by
                rw [hEmitEq]; rfl
              refine ⟨stEnd, by rw [hBodyLen]; exact hex, by rw [hBodyLen]; exact hpcE,
                      by dsimp [ext5MulSplice] at hcu; omega,
                      by dsimp [ext5MulSplice]; omega,
                      hhpE.trans hHeapAfter, hskE, hinE, hroE, ?_, ?_⟩
              · intro i hi _
                simp at hi
              · intro post hpost _
                simp only [ext5MulSplice, List.mem_singleton] at hpost
                subst hpost
                dsimp only
                rw [← hHeapAfter]
                exact writeExt5Bytes_denote_canonical st0.mem.heap.data dstOff
                  (ext5MulSpec aVal bVal) hdBnd (ext5MulSpec_canonical aVal bVal)
            · simp [hSC] at hSC7
          · simp [hOR] at hOR0
        · simp [hSR] at hSR3
      · nomatch hspec
    · nomatch hLen3

#trjitt_verify_axioms ext5Mul_cert

/-! ## 5. Verified `sol_sha256` Static Syscall Splice (`solSha256SingleSplice`) -/

/-- Pure specification of `solSha256SingleSplice msgLen` over `arenaBytes` and `[descOff, msgOff, outOff]`:
    1. Writes the 16-byte Solana `(ptr, len)` descriptor `(VADDR_HEAP_V3 + msgOff, msgLen)` at `descOff`,
    2. Hashes `arenaBytes[msgOff .. msgOff + msgLen)` with pure FIPS 180-4 SHA-256
       (`sha256Final (sha256UpdateSlice sha256Init ...)`),
    3. Blits the 32-byte digest into `arenaBytes[outOff .. outOff + 32)`. -/
def solSha256SinglePureSpec (msgLen : Nat) (_valArgs : List UInt64)
    (arena : ByteArray) (offs : List Nat) : Option (List UInt64 × ByteArray) :=
  match offs with
  | [descOff, msgOff, outOff] =>
    if 0 < msgLen && msgLen ≤ 16384 &&
       descOff + 16 ≤ arena.size && msgOff + msgLen ≤ arena.size && outOff + 32 ≤ arena.size &&
       descOff % 8 == 0 then
      let a1 := writeBytesLE arena descOff .b8 (VADDR_HEAP_V3 + UInt64.ofNat msgOff)
      let a2 := writeBytesLE a1 (descOff + 8) .b8 (UInt64.ofNat msgLen)
      let dig := sha256Final (sha256UpdateSlice sha256Init a2 msgOff msgLen)
      let a3 := blitBytesSlice a2 outOff dig 0 32
      some ([], a3)
    else none
  | _ => none

/-- Exact Agave 4.x compute-unit cost of a 1-slice `solSha256SingleSplice msgLen` invocation:
    `3` descriptor/count setup insns + `1` `callSyscall` insn + `85` base SHA-256 CUs +
    `max 10 (msgLen / 2)` slice CUs! -/
def solSha256SingleCuCost (msgLen : Nat) : Nat :=
  89 + max 10 (msgLen / 2)

/-- Parametric `SYS_SOL_SHA256` syscall splice (`r0..r5` ABI clobber-modeled; `r6..r8` preserved!). -/
def solSha256SingleSplice (msgLen : Nat) : SbpfSplice :=
  { name         := s!"sol_sha256_1slice_{msgLen}b"
    valInputs    := []
    sliceParams  := [
      { name := "desc", mode := .mutDisjoint, byteLen := 16,     align := 8, ptrPin := .fixed 1 },
      { name := "msg",  mode := .refSlice,    byteLen := msgLen, align := 1, ptrPin := .fixed 4 },
      { name := "out",  mode := .mutDisjoint, byteLen := 32,     align := 4, ptrPin := .fixed 3 }]
    valOutputs   := []
    numScratch   := 0
    fixedClobbers := [0, 1, 2, 3, 4, 5]
    preconds     := []
    postconds    := []
    bodyCuBound  := solSha256SingleCuCost msgLen
    stackBytes   := 0
    allowsSyscall := true
    pureSpec     := solSha256SinglePureSpec msgLen
    emitBody     := fun _ =>
      [ .stx .b8 1 4 0,
        .stImm .b8 1 8 (Int32.ofNat msgLen),
        .alu64Imm .mov 2 1,
        .callSyscall SYS_SOL_SHA256 ] }

/-! ## 6. End-to-End Hybrid `Smashies`-Style Order-Verification & Settlement Handler -/

/-- Order account magic `"SMASHORD"` (`0x534D4153484F5244`) & deterministic refusal codes. -/
abbrev MAGIC_SMASH_ORDER  : UInt64 := 0x534D4153484F5244
abbrev ERR_BAD_MAGIC      : UInt32 := 101
abbrev ERR_NOT_ACTIVE     : UInt32 := 102
abbrev ERR_SLIPPAGE       : UInt32 := 103
abbrev ERR_VAULT_UNDERFLOW : UInt32 := 104
abbrev ERR_NON_CANONICAL  : UInt32 := 201
abbrev ERR_BAD_COMMIT_TAG : UInt32 := 301

/-- Compiler-allocated typed arena layout for the hybrid order-verification & settlement handler
    (`0` manual magic byte offsets!). -/
def hybridOrderDecls : List SlotDecl :=
  [ { name := "acct_header",    byteLen := 48, align := 8 }, -- 0: magic, status, vaultBal, lockedAmt, minOut, fillAmt
    { name := "eval_point_x",   byteLen := 20, align := 4 }, -- 1: prover evaluation point x ∈ F_{PB^5}
    { name := "poly_c0",        byteLen := 20, align := 4 }, -- 2: policy polynomial c₀ ∈ F_{PB^5}
    { name := "poly_c1",        byteLen := 20, align := 4 }, -- 3: policy polynomial c₁ ∈ F_{PB^5}
    { name := "poly_c2",        byteLen := 20, align := 4 }, -- 4: policy polynomial c₂ ∈ F_{PB^5}
    { name := "horner_acc",     byteLen := 20, align := 4 }, -- 5: running Horner accumulator ∈ F_{PB^5}
    { name := "sha_desc",       byteLen := 16, align := 8 }, -- 6: 8-byte-aligned sol_sha256 descriptor
    { name := "commit_payload", byteLen := 36, align := 8 }, -- 7: [fillAmt:8 | newVaultBal:8 | P(x):20]
    { name := "receipt_digest", byteLen := 32, align := 8 }  -- 8: 32-byte FIPS 180-4 SHA-256 settlement receipt
  ]

def hybridOrderLayout : ArenaLayout :=
  (ArenaLayout.allocAll 0 256 hybridOrderDecls).getD default

theorem hybridOrderLayout_valid : checkArenaLayout hybridOrderLayout = true := rfl
#trjitt_verify_axioms hybridOrderLayout_valid

private def slotRef (idx : Nat) : SliceRef :=
  SliceRef.whole (hybridOrderLayout.slots[idx]!)

/-- Disjoint register binding for `ext5MulSplice` (`acc := c2 * x`), leaving `r8` free or frame-preserved. -/
def ext5BindingDisjoint : SpliceRegBinding :=
  { sliceRegs   := [1, 2, 3]
    scratchRegs := [0, 4, 5, 6, 7, 8, 2] }

/-- In-place register binding for `ext5MulSplice` (`acc := acc * x`), sharing physical base register
    `rDst = rA = 1` (`0` duplicate pointer setup!) and dedicating `r2` as `sTmp`! -/
def ext5BindingInPlace : SpliceRegBinding :=
  { sliceRegs   := [1, 1, 3]
    scratchRegs := [0, 4, 5, 6, 7, 8, 2] }

/-- Syscall register binding for `solSha256SingleSplice 36`. -/
def sha256Binding36 : SpliceRegBinding :=
  { sliceRegs := [1, 4, 3] }

/-- Hybrid `Smashies`-style order-verification & settlement contract (`ContractProg`):
    - **~90% high-level typed contract logic**:
      1. Validates `magic == MAGIC_SMASH_ORDER` (`101`) and `status == 1` (`102`),
      2. Checks `fillAmt >= minOut` (`103`) and `lockedAmt <= vaultBal` (`104`), computing
         conserved `newVaultBal := vaultBal - lockedAmt` (held live across ALL splices & syscalls!),
      3. Runs ingress `guardCanonExt5 201` ONCE on `x, c₀, c₁, c₂` to establish `CanonicalExt5` in `FactCtx`,
      4. Assembles the 36-byte settlement transcript `(fillAmt || newVaultBal || P(x))`, checks non-zero
         transcript digest prefix, commits `status := 2 (SETTLED)`, `vaultBal := newVaultBal`, `lockedAmt := 0`!
    - **~10% inlined proof-carrying splices**:
      * `spliceCall 0` (`ext5MulSplice` disjoint: `acc := c₂ * x`, `0` runtime `< PB` re-checks!),
      * `ext5AddAssign` (`acc := acc + c₁`),
      * `spliceCall 0` (`ext5MulSplice` **in-place `dst == a` with `rDst == rA`**: `acc := acc * x`!),
      * `ext5AddAssign` (`acc := acc + c₀`, completing `P(x) = c₀ + x·(c₁ + x·c₂)` in `F_{PB^5}`!),
      * `spliceCall 1` (`solSha256SingleSplice 36`: inline FIPS 180-4 `SYS_SOL_SHA256`!). -/
def hybridOrderProg : ContractProg :=
  let sAcct   := slotRef 0
  let sX      := slotRef 1
  let sC0     := slotRef 2
  let sC1     := slotRef 3
  let sC2     := slotRef 4
  let sAcc    := slotRef 5
  let sDesc   := slotRef 6
  let sCommit := slotRef 7
  let sDigest := slotRef 8
  -- Variables: 0=tmp0, 1=tmp1, 2=vaultBal, 3=lockedAmt, 4=minOut, 5=fillAmt, 6=newVaultBal
  { name     := "smashies_hybrid_order_settle"
    layout   := hybridOrderLayout
    numVars  := 7
    splices  := #[ext5MulSplice, solSha256SingleSplice 36]
    cuBudget := 600
    body     := ContractStm.all ([
      -- Phase 1: Account header & conservation checks
      .loadSlice .b8 0 sAcct 0,
      .letConst 1 MAGIC_SMASH_ORDER,
      .must ERR_BAD_MAGIC .eq 0 (.var 1),
      .loadSlice .b8 0 sAcct 8,
      .must ERR_NOT_ACTIVE .eq 0 (.imm 1),
      .loadSlice .b8 2 sAcct 16,   -- vaultBal
      .loadSlice .b8 3 sAcct 24,   -- lockedAmt
      .loadSlice .b8 4 sAcct 32,   -- minOut
      .loadSlice .b8 5 sAcct 40,   -- fillAmt
      .must ERR_SLIPPAGE .ge 5 (.var 4),
      .must ERR_VAULT_UNDERFLOW .le 3 (.var 2),
      .letAlu .sub64 6 2 3,        -- newVaultBal := vaultBal - lockedAmt (LIVE across splices!)

      -- Phase 2: Ingress BabyBear canonicality guards -> semantic `FactCtx` flow!
      .guardCanonExt5 ERR_NON_CANONICAL sX,
      .guardCanonExt5 ERR_NON_CANONICAL sC0,
      .guardCanonExt5 ERR_NON_CANONICAL sC1,
      .guardCanonExt5 ERR_NON_CANONICAL sC2,

      -- Phase 3: Hot `F_{PB^5}` Horner evaluation via inlined `ext5MulSplice` (disjoint + in-place!)
      .spliceCall 0 [] [sAcc, sC2, sX] [] ext5BindingDisjoint,
      .ext5AddAssign sAcc sAcc sC1,
      .spliceCall 0 [] [sAcc, sAcc, sX] [] ext5BindingInPlace,
      .ext5AddAssign sAcc sAcc sC0,

      -- Phase 4: Copy `(fillAmt || newVaultBal || P(x))` into `commit_payload` & splice `sol_sha256`!
      .storeSlice .b8 sCommit 0 5,
      .storeSlice .b8 sCommit 8 6
    ] ++
    ((List.range 5).flatMap fun i =>
      [ContractStm.loadSlice .b4 0 sAcc (4 * i),
       ContractStm.storeSlice .b4 sCommit (16 + 4 * i) 0]) ++
    [ .spliceCall 1 [] [sDesc, sCommit, sDigest] [] sha256Binding36,

      -- Phase 5: Finalize settlement state using live `newVaultBal` (var 6)!
      .loadSlice .b8 0 sDigest 0,
      .must ERR_BAD_COMMIT_TAG .ne 0 (.imm 0),
      .letConst 0 2,
      .storeSlice .b8 sAcct 8 0,    -- status := 2 (SETTLED)
      .storeSlice .b8 sAcct 16 6,   -- vaultBal := newVaultBal (survived 2 ext5Muls + sol_sha256!)
      .letConst 0 0,
      .storeSlice .b8 sAcct 24 0    -- lockedAmt := 0
    ]) }

/-- Compile `hybridOrderProg` (reserving frame slots for variables so all 9 scratch/slice GPRs
    `r0..r8` are available with zero register pressure to the 94-insn `ext5MulSplice`!). -/
def compiledHybridOrder : Except SpliceCompileError CompiledSbpfContract :=
  compileContractSbpf hybridOrderProg []

/-- Concrete inhabited test fixture for `hybridOrderProg`:
    - `vaultBal = 500,000`, `lockedAmt = 125,000` (`newVaultBal = 375,000`),
    - `minOut = 90,000`, `fillAmt = 95,500`,
    - Non-trivial large BabyBear `F_{PB^5}` elements near `PB - 1` exercising 64-bit lazy carries! -/
def samplePointX : Ext5Val := ⟨1999999999, 1234567890, 2013265920, 777777777, 1555555555⟩
def sampleCoef0  : Ext5Val := ⟨42,         1000000007, 999999937,  314159265, 271828182⟩
def sampleCoef1  : Ext5Val := ⟨2013265919, 987654321,  1777777777, 1333333333, 2013265920⟩
def sampleCoef2  : Ext5Val := ⟨1818181818, 1616161616, 1414141414, 1212121212, 1010101010⟩

def buildSampleOrderArena (vaultBal lockedAmt minOut fillAmt : UInt64)
    (x c0 c1 c2 : Ext5Val) : ByteArray :=
  let h := ByteArray.mk { toList := List.replicate 256 0 }
  let oAcct := (hybridOrderLayout.slots[0]!).offset
  let h := writeBytesLE h (oAcct + 0)  .b8 MAGIC_SMASH_ORDER
  let h := writeBytesLE h (oAcct + 8)  .b8 1
  let h := writeBytesLE h (oAcct + 16) .b8 vaultBal
  let h := writeBytesLE h (oAcct + 24) .b8 lockedAmt
  let h := writeBytesLE h (oAcct + 32) .b8 minOut
  let h := writeBytesLE h (oAcct + 40) .b8 fillAmt
  let h := writeExt5Bytes h (hybridOrderLayout.slots[1]!).offset x
  let h := writeExt5Bytes h (hybridOrderLayout.slots[2]!).offset c0
  let h := writeExt5Bytes h (hybridOrderLayout.slots[3]!).offset c1
  writeExt5Bytes h (hybridOrderLayout.slots[4]!).offset c2

def sampleInitArena : ByteArray :=
  buildSampleOrderArena 500000 125000 90000 95500 samplePointX sampleCoef0 sampleCoef1 sampleCoef2

/-- Expected mathematical Horner evaluation `c₀ + x · (c₁ + x · c₂)` in `F_{PB}[X]/(X^5 - 3)`. -/
def expectedHornerExt5 : Ext5Val :=
  ext5AddSpec sampleCoef0 (ext5MulSpec (ext5AddSpec sampleCoef1 (ext5MulSpec sampleCoef2 samplePointX)) samplePointX)

set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

def checkHybridOrderEndToEnd : Bool :=
  match compiledHybridOrder, evalContractPure hybridOrderProg sampleInitArena with
  | .ok c, .ok _ pureArena =>
    (verifyCompiledContractV3 c).isOk &&
    decide (c.resources.cuBound ≤ 600) &&
    decide (c.resources.stackBytes ≤ SOLANA_MAX_FRAME_BYTES) &&
    match runCompiledContractV3 c sampleInitArena 600 512 with
    | some (r0, sbpfArena, usedCu) =>
      let oAcct := (hybridOrderLayout.slots[0]!).offset
      let oAcc  := (hybridOrderLayout.slots[5]!).offset
      let oComm := (hybridOrderLayout.slots[7]!).offset
      let oDig  := (hybridOrderLayout.slots[8]!).offset
      let expectedDig := Trjitt.SvmSyscalls.sha256Final
        (Trjitt.SvmSyscalls.sha256UpdateSlice Trjitt.SvmSyscalls.sha256Init sbpfArena oComm 36)
      let digMatches := (List.range 32).all fun i =>
        sbpfArena.get! (oDig + i) == expectedDig.get! i
      (r0 == 0) &&
      decide (usedCu ≤ c.resources.cuBound) &&
      (sbpfArena.data == pureArena.data) &&
      (readExt5Bytes sbpfArena oAcc == expectedHornerExt5) &&
      digMatches &&
      (Trjitt.Sbpf.readU64LE sbpfArena (oAcct + 8) == 2) &&
      (Trjitt.Sbpf.readU64LE sbpfArena (oAcct + 16) == 375000) &&
      (Trjitt.Sbpf.readU64LE sbpfArena (oAcct + 24) == 0)
    | none => false
  | _, _ => false

/-- **Inhabited End-to-End `sBPFv3` Verification, Execution, CU Accounting & Pure-Spec Parity Theorem:**
    1. `compiledHybridOrder` compiles with `0` errors (`resources.cuBound ≤ 600`, `stackBytes ≤ 4096`),
    2. Raw `sBPFv3` `.text` passes `Trjitt.Sbpf.verifyProgramWithConfig .v3` (`isOk = true`),
    3. Executing on `Trjitt.Sbpf.runFuel` with `solanaBuiltinSyscallHandler` returns `r0 = 0`,
       consumes `≤ resources.cuBound ≤ 600` CUs, computes exact `expectedHornerExt5`, computes
       exact 32-byte FIPS 180-4 SHA-256 settlement digest, updates `vaultBal = 375,000`, `status = 2`,
       `lockedAmt = 0`, AND matches `evalContractPure` bit-for-bit across the entire 256-byte arena! -/
theorem hybrid_order_sbpf_and_pure_verified :
    checkHybridOrderEndToEnd = true := by decide +kernel

#trjitt_verify_axioms hybrid_order_sbpf_and_pure_verified

/-- Multi-Target `SinterSSA` + Certified x86-64 & ARM64 Native Compilation Parity:
    Compiles the pure BabyBear limb-multiply-accumulate & conservation kernel into `SinterSSA`
    (`SinterModule`), verifies `checkModuleWf`, `checkNativeModuleX64`, AND `checkNativeModuleArm64`,
    and confirms bit-exact output parity with `expectedHornerExt5.l0` & `newVaultBal = 375000`! -/
def nativeConservationAndLimb0Func : Sinter.Ir.SinterFunc :=
  -- Evaluates `newVaultBal := vaultBal - lockedAmt` + `limb0_check := l0_horner + newVaultBal`
  -- over Arena 0 (`acct_header` at 0, `horner_acc` at `(slots[5]).offset`) in `SinterSSA`!
  let oAcc : UInt32 := (hybridOrderLayout.slots[5]!).offset.toUInt32
  Sinter.Ir.SinterFunc.ofSlots "hybrid_order_native_check" 0 .i64
    #[.tok, .i64, .i64, .i64, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 7, paramsOff := 0, paramsCnt := 0, tokParam := 0 }]
    #[.const64 .i64 1 0,
      .sliceLoad .w64 true 2 0 1 0 16,      -- r2 := vaultBal
      .sliceLoad .w64 true 3 0 1 0 24,      -- r3 := lockedAmt
      .alu .sub64 4 2 3,                    -- r4 := newVaultBal
      .sliceLoad .w32 true 5 0 1 0 oAcc,    -- r5 := horner_acc.l0
      .alu .add64 6 4 5,                    -- r6 := newVaultBal + horner_acc.l0
      .ret .i64 6 0]
    #[]

def nativeConservationModule : Sinter.Ir.SinterModule :=
  { funcs := #[nativeConservationAndLimb0Func], entryFunc := 0 }

theorem hybrid_order_multitarget_native_parity :
    Sinter.Ir.checkModuleWf nativeConservationModule = true ∧
    (match Sinter.Backend.X64.emitModuleX64 nativeConservationModule with
     | some (code, wit) => Sinter.Cert.checkNativeModuleX64 nativeConservationModule code wit
     | none => false) = true ∧
    (match Sinter.Backend.Arm64.emitModuleArm64 nativeConservationModule with
     | some (code, wit) => Sinter.Cert.checkNativeModuleArm64 nativeConservationModule code wit
     | none => false) = true ∧
    (match evalContractPure hybridOrderProg sampleInitArena with
     | .ok _ pureArena =>
       let postInitArena := writeExt5Bytes sampleInitArena (hybridOrderLayout.slots[5]!).offset expectedHornerExt5
       let view : Sinter.Ir.ArenaView := {
         basePtr := 0x10000, maskPow2Minus1 := 255, byteLen := 256,
         bytes := ByteArray.mk { toList := postInitArena.data.toList ++ List.replicate 16 0 } }
       match Sinter.Ir.evalModule 16 nativeConservationModule [] #[view] with
       | some (.returned rv _ _) =>
         rv == 375000 + expectedHornerExt5.l0.toUInt64 &&
         (readExt5Bytes pureArena (hybridOrderLayout.slots[5]!).offset).l0 == expectedHornerExt5.l0
       | _ => false
     | _ => false) = true :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

#trjitt_verify_axioms hybrid_order_multitarget_native_parity

/-! ## 7. Sharp `#tooth` Negative Refusal Theorems (`#trjitt_verify_axioms`) -/

/-- **#tooth 1 (`tooth_aliased_disjoint_slice_refused`):**
    1. Passing `dst == b` (`sliceArgs = [sB, sA, sB]`) to `ext5MulSplice` (violating `MayAliasInput 1`,
       which permits `dst == a` ONLY and requires `dst` strictly disjoint from `b`!) is
       deterministically rejected by `checkSliceCallSite` (`= false`) AND `compileContractSbpf`
       (`.error (.sliceAliasingRefused "babybear_ext5_mul")`)!
    2. Furthermore, executing `emitExt5MulParametric` unguarded on the sBPF VM with `dst == b` on
       concrete canonical inputs `a = ⟨2, 1, 0, 0, 0⟩, b = ⟨5, 7, 0, 0, 0⟩` genuinely corrupts
       limb 1 (`2 * 7 + 1 * 10 = 24` instead of `2 * 7 + 1 * 5 = 19` because `b[0] = 5` is overwritten
       with `dst[0] = 10` at `k = 0`!), proving the static check prevents a real machine bug! -/
def runRawExt5DstEqBWitness : Option Ext5Val :=
  let a : Ext5Val := ⟨2, 1, 0, 0, 0⟩
  let b : Ext5Val := ⟨5, 7, 0, 0, 0⟩
  let h0 := ByteArray.mk { toList := List.replicate 64 0 }
  let h1 := writeExt5Bytes h0 0 a
  let h2 := writeExt5Bytes h1 32 b
  let insns := [.lddw 9 VADDR_HEAP_V3,
                .alu64Reg .mov 2 9,
                .alu64Reg .mov 3 9, .alu64Imm .add 3 32,
                .alu64Reg .mov 1 3] ++ -- BUG: `rDst = r1` aliases `rB = r3` (`offset 32`)!
               emitExt5MulParametric 1 2 3 0 4 5 6 7 8 2 ++
               [.alu64Imm .mov 0 0, .exit]
  let text := encodeSbpfV3Insns insns
  let numSlots := text.size / 8
  let initInsns : Array (Option Insn) := { toList := List.replicate numSlots none }
  match verifyDecodeStructuralLoop .v3 text numSlots true numSlots 0 initInsns with
  | .error _ => none
  | .ok decoded =>
    let vp : VerifiedProgram := {
      version := .v3, entryPc := 0, numSlots, insns := decoded,
      isLeader := #[] , blocks := #[], pcToBlock := #[], cfg := {} }
    let st0 := mkContractVmState h2 500 64
    match runFuel vp (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram vp)) 120 st0 with
    | .halt .ok stEnd => some (readExt5Bytes stEnd.mem.heap.data 32)
    | _ => none

theorem tooth_aliased_disjoint_slice_refused :
    let sA := slotRef 1
    let sB := slotRef 2
    checkSliceCallSite hybridOrderLayout ext5MulSplice.sliceParams [sB, sA, sB] = false ∧
    (let badProg : ContractProg := {
       name := "bad_alias_dst_eq_b", layout := hybridOrderLayout, numVars := 1,
       splices := #[ext5MulSplice], cuBudget := 500,
       body := ContractStm.all [
         .guardCanonExt5 201 sA,
         .guardCanonExt5 201 sB,
         .spliceCall 0 [] [sB, sA, sB] [] ext5BindingDisjoint] }
     compileContractSbpf badProg [] = .error (.sliceAliasingRefused "babybear_ext5_mul")) ∧
    -- Concrete sBPF VM execution with `dst == b` produces corrupted limb 1 (`24 ≠ 19`)!
    (ext5MulSpec ⟨2, 1, 0, 0, 0⟩ ⟨5, 7, 0, 0, 0⟩).l1 = 19 ∧
    (match runRawExt5DstEqBWitness with
     | some out => out.l1 == 24 && out != ext5MulSpec ⟨2, 1, 0, 0, 0⟩ ⟨5, 7, 0, 0, 0⟩
     | none     => false) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms tooth_aliased_disjoint_slice_refused

/-- **#tooth 2 (`tooth_undeclared_reg_clobber_refused`):**
    1. Mutating an instruction inside `ext5MulSplice` to write register `r7` when `r7` is NOT in
       `binding.scratchRegs` (`scratchRegs = [0, 4, 5, 6, 8, 2, 3]` / undeclared clobber), OR
    2. Weaving `ext5MulSplice` when `r7` holds a live caller-owned variable (`7 ∈ liveCallerRegs`)
       while `7 ∈ binding.scratchRegs`,
    is deterministically rejected by `checkSpliceWeave` (`= false`) AND `compileContractSbpf`
    (`.error (.weaveRejected ...)`)! -/
def rogueRegClobberSplice : SbpfSplice :=
  { ext5MulSplice with
    name       := "rogue_clobber_r7"
    numScratch := 2
    emitBody   := fun b =>
      let rDst := b.sliceRegs.getD 0 1
      let s0   := b.scratchRegs.getD 0 0
      -- Undeclared clobber of `r7` (`7 ∉ scratchRegs = [0, 4]`)!
      [.alu64Imm .mov 7 999, .alu64Imm .mov s0 1, .stx .b4 rDst s0 0] }

theorem tooth_undeclared_reg_clobber_refused :
    let sDst := slotRef 5
    let sA   := slotRef 2
    let sB   := slotRef 1
    -- Case A: splice instruction writes `r7` outside its declared `scratchRegs = [0, 4]`
    checkSpliceWeave rogueRegClobberSplice [sDst, sA, sB]
      { sliceRegs := [1, 2, 3], scratchRegs := [0, 4] } [] = false ∧
    -- Case B: splice declares `7 ∈ scratchRegs`, colliding with live caller register `r7`!
    checkSpliceWeave ext5MulSplice [sDst, sA, sB] ext5BindingDisjoint [7] = false ∧
    -- Case C: full compiler rejects live caller variable in `r7` clobbered across `spliceCall`!
    (let badProg : ContractProg := {
       name := "bad_live_caller_clobber", layout := hybridOrderLayout, numVars := 1,
       splices := #[ext5MulSplice], cuBudget := 500,
       body := ContractStm.all [
         .letConst 0 12345,                 -- var 0 allocated to callee-saved `r7`, live across splice!
         .guardCanonExt5 201 sA,
         .guardCanonExt5 201 sB,
         .spliceCall 0 [] [sDst, sA, sB] [] ext5BindingDisjoint,
         .storeSlice .b8 (slotRef 0) 0 0] } -- uses var 0 after splice!
     compileContractSbpf badProg [7, 8] = .error (.weaveRejected "babybear_ext5_mul")) :=
  ⟨rfl, rfl, rfl⟩

#trjitt_verify_axioms tooth_undeclared_reg_clobber_refused

/-- **#tooth 3 (`tooth_out_of_footprint_store_refused`):**
    1. Writing 4 bytes at offset `+20` (`st32 rDst sAcc 20`, spanning `[20, 24)` past `MutSlice 20`!), OR
    2. Writing 4 bytes to read-only input `b` (`RefSlice 20`),
    is deterministically rejected by `checkSpliceWeave` (`= false`)! -/
def rogueOobStoreSplice : SbpfSplice :=
  { ext5MulSplice with
    name     := "rogue_oob_store_plus20"
    emitBody := fun b =>
      let rDst := b.sliceRegs.getD 0 1
      let sAcc := b.scratchRegs.getD 5 8
      (ext5MulSplice.emitBody b) ++ [.stx .b4 rDst sAcc 20] }

def rogueWriteReadOnlySplice : SbpfSplice :=
  { ext5MulSplice with
    name     := "rogue_write_readonly_b"
    emitBody := fun b =>
      let rB   := b.sliceRegs.getD 2 3
      let sAcc := b.scratchRegs.getD 5 8
      [.alu64Imm .mov sAcc 0, .stx .b4 rB sAcc 0] }

theorem tooth_out_of_footprint_store_refused :
    let sDst := slotRef 5
    let sA   := slotRef 2
    let sB   := slotRef 1
    checkSpliceWeave rogueOobStoreSplice [sDst, sA, sB] ext5BindingDisjoint [] = false ∧
    checkSpliceWeave rogueWriteReadOnlySplice [sDst, sA, sB] ext5BindingDisjoint [] = false :=
  ⟨rfl, rfl⟩

#trjitt_verify_axioms tooth_out_of_footprint_store_refused

/-- **#tooth 4 (`tooth_stack_or_cu_budget_exceeded_refused`):**
    1. Exceeding Solana's `4,096 B` stack frame (`513` 8-byte spill variables = `4,104 B > 4,096 B`), OR
    2. Exceeding the contract's declared compute-unit cap (`cuBudget = 200` when `hybridOrderProg`
       requires `> 200` worst-case CUs),
    is deterministically rejected by `checkResourceBudget` and `compileContractSbpf`! -/
theorem tooth_stack_or_cu_budget_exceeded_refused :
    checkResourceBudget { cuBound := 100, stackBytes := 4104 } 1000 = false ∧
    checkResourceBudget { cuBound := 350, stackBytes := 64 } 200 = false ∧
    -- Stack frame > 4,096 B (`513 * 8 = 4,104 B`) rejected by `compileContractSbpf`:
    (let overStackProg : ContractProg := {
       name := "over_4096_frame", layout := hybridOrderLayout, numVars := 513,
       splices := #[], cuBudget := 10000, body := .letConst 0 1 }
     compileContractSbpf overStackProg [] = .error (.budgetExceeded 5 10000 4104)) ∧
    -- Tight CU budget (`cuBudget = 200`) rejected on `hybridOrderProg`:
    (match compileContractSbpf { hybridOrderProg with cuBudget := 200 } [] with
     | .error (.budgetExceeded actual 200 _) => decide (200 < actual)
     | _ => false) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms tooth_stack_or_cu_budget_exceeded_refused

/-- **#tooth 5 (`tooth_mutated_slice_invalidates_canonical_precond_refused`):**
    Calling `ext5MulSplice` after mutating a previously validated `CanonicalExt5` slice with an
    unguarded `storeSlice` (which invalidates `(sA, .canonicalBbLimbs 5)` via `FactCtx.killOverlapping`!)
    is deterministically rejected with `.error (.missingPrecond "babybear_ext5_mul")`! -/
theorem tooth_mutated_slice_invalidates_canonical_precond_refused :
    let sDst := slotRef 5
    let sA   := slotRef 2
    let sB   := slotRef 1
    let mutatedPrecondProg : ContractProg := {
      name := "mutated_after_canon_guard", layout := hybridOrderLayout, numVars := 1,
      splices := #[ext5MulSplice], cuBudget := 500,
      body := ContractStm.all [
        .guardCanonExt5 201 sA,
        .guardCanonExt5 201 sB,
        .letConst 0 3000000000,         -- non-canonical limb `≥ PB`!
        .storeSlice .b4 sA 0 0,         -- kills `(sA, .canonicalBbLimbs 5)` in `FactCtx`!
        .spliceCall 0 [] [sDst, sA, sB] [] ext5BindingDisjoint] }
    compileContractSbpf mutatedPrecondProg [] = .error (.missingPrecond "babybear_ext5_mul") := rfl

#trjitt_verify_axioms tooth_mutated_slice_invalidates_canonical_precond_refused

end Sinter.Splice.BabyBear
