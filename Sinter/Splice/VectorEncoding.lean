/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Splice.VectorOps

set_option autoImplicit false

namespace Sinter.Splice
variable {α : Type}

namespace X86
abbrev V := Fin 16

def rex (d s : V) : BitVec 8 := .ofNat 8 (64 + 4*(d.val / 8) + s.val / 8)
def modrm (d s : V) : BitVec 8 := .ofNat 8 (192 + 8*(d.val % 8) + s.val % 8)
def encode (op : Op) (d s : V) : List (BitVec 8) :=
  let r := rex d s
  let m := modrm d s
  match op with
  | .copy => [0x66, r, 0x0f, 0x6f, m]
  | .swap => [0x66, r, 0x0f, 0x70, m, 0x4e]
  | .xor => [0x66, r, 0x0f, 0xef, m]
  | .pmul => [0x66, r, 0x0f, 0x3a, 0x44, m, 0]

def bytes (ρ : α → V) (p : List (Instr α)) :=
  p.flatMap fun i => encode i.op (ρ i.dst) (ρ i.src)

end X86

namespace A64
abbrev V := BitVec 5
abbrev Word := BitVec 32
def rr (base : Word) (d n m : V) : Word :=
  base ||| (m.setWidth 32 <<< 16) ||| (n.setWidth 32 <<< 5) ||| d.setWidth 32

def encode (op : Op) (d s : V) : Word :=
  match op with
  | .pmul => rr 0x0ee0e000 d d s
  | .copy => rr 0x4ea01c00 d s s
  | .swap => rr 0x6e004000 d s s
  | .xor => rr 0x6e201c00 d d s

def le (w : Word) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

def bytes (ρ : α → V) (p : List (Instr α)) :=
  p.flatMap fun i => le (encode i.op (ρ i.dst) (ρ i.src))

end A64
end Sinter.Splice
