-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace Sinter.Perceus.ReturnABI

/-- View 1 is private to the executing domain. Word zero holds its ID.
    The next five words fit the largest product (six including the primary
    register) or sum (tag in the primary register). The drop stack follows. -/
def width : Nat := 5
def offset (i : Nat) : UInt32 := ((i+1)*8).toUInt32
def dropBase : UInt32 := offset width

/-- Private ANF call intrinsics. No function index in a linkable module
    can collide with these. The ordinary unknown-callee ownership rule
    transfers every operand. No intrinsic is encoded as an SSA call. -/
def publish : Nat := 65536
def takeField : Nat := 65537
def takeRaw : Nat := 65538

end Sinter.Perceus.ReturnABI
