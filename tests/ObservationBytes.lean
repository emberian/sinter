-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationBytes

set_option autoImplicit false
namespace ByteTest
open Lean Meta Elab Command Sinter.Elab

-- Unknown payloads and a variable number of bytes. The accumulator
-- recurrence makes a reversal or duplicated byte observable.
def digits (n : Nat) : Nat → List UInt8
  | 0 => []
  | k+1 => n.toUInt8 :: digits (n/256) k

def serialize (n : Nat) :=
  if n < 256 then [n.toUInt8]
  else if n < 65536 then digits n 2
  else (255 : UInt8) :: digits n 5

def framed (n : Nat) :=
  (serialize n).foldl (fun z b => z * 7 + b.toNat) 13

-- The full fold can cross an append of a mostly static packet and a
-- two-byte payload. The same law is invalid on an arbitrary subrange.
def bytes (x : Nat) : ByteArray :=
  ⟨(List.replicate 48 (1 : UInt8)).toArray⟩ ++ ⟨#[x.toUInt8,(x/256).toUInt8]⟩
def full (x : Nat) := (bytes x).foldl (fun z b => z+b.toNat) 2
def skip (x : Nat) := (bytes x).foldl (fun z b => z+b.toNat) 2 1
def stop (x : Nat) := (bytes x).foldl (fun z b => z+b.toNat) 2 0 48

-- All six values, including an exceptional final code point, must
-- survive the generic finite map optimization.
def code (i : Fin 6) :=
  if i.val < 5 then Char.ofNat (65+i.val) else 'λ'
def spelled (n : Nat) : Nat :=
  ([code (Fin.ofNat 6 n), code (Fin.ofNat 6 (n/6)), code (Fin.ofNat 6 (n/36))] : List Char).foldl
    (fun z c => z*3+c.toNat) 0

def dynamic (n : Nat) := (digits n n).foldl (fun z b => z+b.toNat) 0
def unresolved (f : Nat → UInt8 → Nat) := ([1,2] : List UInt8).foldl f 0
def long (n : Nat) := (List.replicate 33 n.toUInt8).foldl (fun z b => z+b.toNat) 0
def huge := (List.replicate 257 (3 : UInt8)).foldl (fun z b => z+b.toNat) 0

private def specialize (name dst : Name) : MetaM Unit := do
  let .defnInfo d ← getConstInfo name | throwError "missing definition"
  let (v,h) ← ObservationBytes.plan d
  if v.getUsedConstants.any [``List.foldl,``ByteArray.foldl,``serialize,``digits,``bytes,``code].contains then
    throwError "uneliminated producer or fold in {v}"
  addAndCompile (.defnDecl {name := dst, type := d.type, levelParams := [], value := v, hints := .abbrev, safety := .safe})
  let ty ← mkEq (mkConst name) (mkConst dst)
  addDecl (.thmDecl {name := dst.appendAfter "_link", levelParams := [],type := ty,value := h})
  unless (← collectAxioms dst).isEmpty do throwError "unexpected dependencies in {dst}"

run_cmd liftTermElabM do
  specialize ``framed `ByteTest.framedFast
  specialize ``full `ByteTest.fullFast
  specialize ``spelled `ByteTest.spelledFast
  for name in [``skip,``stop,``dynamic,``unresolved,``long,``huge] do
    let .defnInfo d ← getConstInfo name | throwError "missing definition"
    if (← observing? (ObservationBytes.plan d)).isSome then throwError "unexpected success on {name}"

example : framed = framedFast := framedFast_link
example : full = fullFast := fullFast_link
example : spelled = spelledFast := spelledFast_link
#guard (List.range 230).all fun n => spelled n == spelledFast n
#guard [0,1,255,256,257,65535,65536,2^70+37].all fun x =>
  framed x == framedFast x && fullFast x == 50 + x%256 + (x/256)%256
#guard full 0 != skip 0 && full 1 != stop 1

end ByteTest

namespace ByteRoundTrip
open Lean Meta Elab Command Sinter.Elab

def encode (width n : Nat) := ObservationBytes.bigEndian width n
def decode (b : ByteArray) := b.foldl (fun w v => w*256 + v.toNat) 0
def changing (i n : Nat) := decode (encode (1+i%5) n)
def fixed (n : Nat) := decode (encode 3 n)
def reversed (n : Nat) := (encode 3 n).foldl (fun w v => w+v.toNat) 0
def different (n : Nat) := decode (encode 3 (n+1)) + 2
def unbounded (n : Nat) := decode (encode n n)

run_cmd liftTermElabM do
  for src in [``fixed,``changing] do
    let .defnInfo d ← getConstInfo src | throwError "missing example"
    let (v,h) ← ObservationBytes.roundTripStrategy.plan d
    if v.getUsedConstants.any [``encode,``decode,``ByteArray.foldl].contains then
      throwError "byte round trip survived"
    let dst := src.appendAfter "Fast"
    addAndCompile (.defnDecl {name := dst, type := d.type, levelParams := [], value := v, hints := .abbrev, safety := .safe})
    let type ← mkEq (mkConst src) (mkConst dst)
    addDecl (.thmDecl {name := dst.appendAfter "_link",levelParams := [],type,value := h})
  for src in [``reversed,``different,``unbounded] do
    let .defnInfo d ← getConstInfo src | throwError "missing example"
    if (← observing? (ObservationBytes.roundTripStrategy.plan d)).isSome then
      throwError "unsound or unbounded round trip"

example : fixed = fixedFast := fixedFast_link
example : changing = changingFast := changingFast_link
#guard (List.range 10).all fun i =>
  changingFast i (2^128 + 511) == (2^128+511) % 256^(1+i%5)
end ByteRoundTrip
