-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace Sinter.Perceus.ReturnABI

/-- View 1 is private to the executing domain. Word zero holds its ID.
    The next five words fit the largest product (six including the primary
    register) or sum (tag in the primary register). The drop stack follows. -/
def width : Nat := 5
def offset (i : Nat) : UInt32 := ((i+1)*8).toUInt32
def dropBase : UInt32 := offset width

end Sinter.Perceus.ReturnABI

namespace Sinter.Perceus

/-- Physical representation of a binder. An unknown tagged value uses
    the conservative scanned convention. -/
inductive SlotRep where
  | tagged63
  | rawWord (bits : UInt16)
  | f64
  | v128
  | scannedPtr (rawWords : UInt8 := 0)
  | localScratchPtr
  deriving Repr, DecidableEq, Inhabited

def SlotRep.wide : SlotRep → Bool
  | .rawWord _ | .f64 | .v128 => true
  | _ => false

def SlotRep.rawCount : SlotRep → Nat
  | .scannedPtr n => n.toNat
  | _ => 0

structure ResultArm where
  tag : UInt16
  fields : List SlotRep
  deriving Repr, DecidableEq, Inhabited

def ResultArm.size (a : ResultArm) := a.fields.length
def ResultArm.raw (a : ResultArm) := a.fields.countP SlotRep.wide

structure ResultShape where
  arms : List ResultArm
  tagged : Bool
  words : Nat
  /-- When present, generate this public entry as a boxing adapter. -/
  boxedEntry : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

def ResultShape.primary (s : ResultShape) : SlotRep :=
  if s.tagged then .tagged63 else s.arms.head!.fields.head!

end Sinter.Perceus
