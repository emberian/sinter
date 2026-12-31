-- SPDX-License-Identifier: AGPL-3.0-only

noncomputable def exactFactorial (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i acc => Nat.mul acc (Nat.succ i)) n

def fieldModulus : Nat := Nat.sub (Nat.shiftLeft 1 255) 19

def fieldTest (x : Nat) : Nat :=
  let p := fieldModulus
  Nat.mod (Nat.add (Nat.mul (Nat.sub p x) (Nat.sub p 11))
    340282366920938463463374607431768211456) p

def exactArithmetic (x y : Nat) : Nat × Nat :=
  (Nat.div x y, Nat.mod x y)

def exactFused (x y m : Nat) : Nat × Nat :=
  (Nat.mod (Nat.mul x y) m, Nat.mod (Nat.add x y) m)

/-- The sum of two immediates may itself require promotion. Exercise
    moduli on both sides of the signed immediate limit. -/
def exactLiteral (x y : Nat) : Nat × Nat :=
  (Nat.mod (Nat.add x y) 17, Nat.mod (Nat.add x y) 4611686018427387903)

def exactDigits (x : Nat) : Nat × Nat :=
  (Nat.div x 64, Nat.mod (Nat.div x 4) 16)

def exactPred (x : Nat) : Nat :=
  if Nat.blt 0 x then Nat.sub x 1 else 42

def exactPredReuse (x : Nat) : Nat × Nat :=
  if Nat.beq x 0 then (0, 42) else (Nat.sub x 1, x)

def exactResidue (x : Nat) : Nat :=
  if Nat.beq (Nat.mod x 128) 3 then 41 else 42

def exactBits (x i : Nat) : Nat × Nat :=
  (if Nat.testBit x i then Nat.land x (Nat.shiftLeft 1 i) else 0,
   Nat.lor x (Nat.shiftLeft 1 i))

def exactShift (x y : Nat) : Nat × Nat :=
  (Nat.shiftLeft x y, Nat.shiftRight x y)

def exactAlias (x : Nat) : Nat × Nat := (Nat.add x x, x)

def exactSigned (x y : Nat) : Nat × Nat :=
  let a := Int.negSucc x
  let b := Int.ofNat y
  (Int.natAbs (Int.ediv a b), Int.natAbs (Int.emod a b))

def exactIntProd (x y : Nat) : Nat :=
  let a := Int.negSucc x
  let b := Int.ofNat y
  Int.natAbs (Int.sub (Int.mul a b) (Int.add b a))

def exactEq (x y : Nat) : Nat := if Nat.beq x y then 1 else 0

def exactCompare (x y : Nat) : Nat × Nat :=
  (if Nat.blt x y then 1 else 0, if Nat.ble x y then 1 else 0)

def exactOps (x y : Nat) : Nat × Nat :=
  (Nat.add x y, Nat.sub x y)

def exactSignedOrd (x y : Nat) : Nat :=
  let a := Int.sub (Int.ofNat x) (Int.ofNat y)
  if @decide _ (Int.decLt a (Int.ofNat 0)) then 1 else 0

def exactWord (x : Nat) : Nat := UInt64.toNat (UInt64.ofNat x)

set_option maxRecDepth 8192 in
theorem factorial_kernel :
    exactFactorial 100 =
      93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 :=
  by decide +kernel

theorem field_kernel :
    fieldModulus = 57896044618658097711785492504343953926634992332820282019728792003956564819949 ∧
    fieldTest 7 = 340282366920938463463374607431768211533 := by decide +kernel

/-- #tooth. Both high products and division by zero must survive. -/
theorem tooth_numeric :
    fieldTest 7 ≠ 77 ∧ exactArithmetic (2^128) 0 = (0,2^128) ∧
    exactIntProd (2^80) (2^80) ≠ 1 ∧ exactSigned 6 3 = (3,2) := by decide +kernel

def exactFloat (x : Nat) : Nat := (Float.ofNat x).toBits.toNat

def exactFloatLiteral : Nat :=
  (18446744073709553665 : Float).toBits.toNat

def exactSignedWord (x y : Nat) : Nat :=
  (Int64.ofInt (Int.ofNat x - Int.ofNat y)).toUInt64.toNat
