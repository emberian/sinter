-- SPDX-License-Identifier: AGPL-3.0-only
@[extern "sin"] opaque cSin (x : Float) : Float
@[extern "cos"] opaque cCos (x : Float) : Float
@[extern "hypot"] opaque cHypot (x y : Float) : Float
@[extern "getpid"] opaque cPid : IO UInt32
@[extern "strlen"] opaque cLength (s : @& String) : USize
@[extern "my_add"] opaque myAdd (a b : UInt64) : UInt64
@[extern "my_count"] opaque countCalls : IO UInt64
@[extern "my_mix"] opaque myMix (a : UInt8) (x : Float32) (b : UInt16)
    (bytes : @& ByteArray) (y : Float) (s : @& String) : IO Float32
@[extern "my_flip"] opaque myFlip (a : Bool) : Bool
@[extern "my_many"] opaque myMany (a b c d e f g h : Float) : Float
@[extern "save_word"] opaque saveWord (a : UInt32) : IO Unit
@[extern "load_word"] opaque loadWord : IO UInt32
@[extern "narrow8"] opaque narrow8 (a : UInt64) : UInt8
@[extern "narrow16"] opaque narrow16 (a : UInt64) : UInt16
@[extern "stack_mod"] opaque stackMod : IO UInt64
@[extern "bad_type"] opaque badType (a : Nat) : UInt64

def unsupported (n : Nat) : Nat := (badType n).toNat
def pureEntry (n : Nat) : Nat := n + 1
def pureIO : IO Unit := IO.println (42 : Nat)
def numeric (n : Nat) : Nat := (myAdd n.toUInt64 2).toNat

def refillLoop : Nat → UInt64 → UInt64
  | 0, x => x
  | k+1, x => refillLoop k (myAdd x 1)

def refill : IO Unit := do
  IO.println (refillLoop 10000 0).toNat
  IO.println (← countCalls).toNat

def widths : IO Unit := do
  saveWord 0xf1234567
  IO.println (← loadWord).toNat
  IO.println (narrow8 0x1ff).toNat
  IO.println (narrow16 0x1ffff).toNat
  IO.println (if myFlip true then 1 else 0 : Nat)
  IO.println (← stackMod).toNat

def main : IO Unit := do
  IO.println (cSin 0).toBits.toNat
  IO.println (cCos 0).toUInt64.toNat
  IO.println (cHypot 3 4).toUInt64.toNat
  IO.println (← cPid).toNat
  IO.println (cLength "123456λ").toNat
  IO.println (myAdd 19 23).toNat
  IO.println (UInt64.shiftRight (myAdd 0x8000000000000000 1) 63).toNat
  let s := "abcλ"
  let mixed ← myMix 3 4 1000 s.toUTF8 6 s
  IO.println mixed.toFloat.toUInt64.toNat
  IO.println s
  IO.println (if myFlip false then 1 else 0 : Nat)
  IO.println (myMany 1 2 3 4 5 6 7 8).toUInt64.toNat
