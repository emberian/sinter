-- SPDX-License-Identifier: AGPL-3.0-only
import Fusion

/-!
# Two raw byte reads for a UTF-8 parser

Only the three expected tokens are restricted to ASCII. The input can
contain any Unicode characters. Reaching the second comparison witnesses
that the first character matched and therefore occupied exactly one byte.
The rewrite is proved here without registering a compiler rule.
-/
set_option autoImplicit false
namespace ParseAscii
open ParseLaws ParseIt Std Sinter.Core.Observation.Parser

theorem readByte_spec (s : String) (i : s.toSlice.Pos) :
    readByte s i.offset.byteIdx = if h : i = s.toSlice.endPos then none else some (i.byte h) := by
  unfold readByte
  by_cases h : i = s.toSlice.endPos
  · subst i
    simp [String.Slice.endPos]
  · have hi : i.offset < s.toSlice.rawEndPos := String.Slice.Pos.offset_lt_rawEndPos_iff.mpr h
    have hl : i.offset.byteIdx < s.utf8ByteSize := by simpa [String.Pos.Raw.lt_iff] using hi
    rw [dite_eq_left hl, dite_eq_right h, String.getUTF8Byte_eq_getUTF8Byte_toSlice]
    exact congrArg some String.Slice.Pos.getUTF8Byte_offset

private def lead (c : Char) := (String.utf8EncodeChar c)[0]'(by simp [Char.utf8Size_pos])

private theorem byte_lead {s : String.Slice} (p : s.Pos) (h : p ≠ s.endPos) :
    p.byte h = lead (p.get h) := by
  simp only [lead, String.Slice.Pos.byte, String.Slice.getUTF8Byte, String.getUTF8Byte,
    String.Slice.Pos.get_eq_utf8DecodeChar, List.getElem_eq_getElem_toByteArray,
    ByteArray.utf8EncodeChar_utf8DecodeChar, ByteArray.getElem_extract, Nat.add_zero]
  rfl

private theorem ascii {c : Char} (hc : c.utf8Size = 1) : c.val.toNat < 2^7 := by
  change c.val.toNat < 127 + 1
  rw [Nat.lt_succ_iff]
  simpa [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le] using hc

private theorem ascii_high {c : Char} (hc : c.utf8Size = 1) :
    c.val.toUInt8 &&& 0x80 = 0 := by
  have h := ascii hc
  have h8 : c.val.toNat < 2^8 := Nat.lt_trans h (by decide)
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt h8]
  have e := Nat.and_two_pow_sub_one_of_lt_two_pow h
  conv => lhs; lhs; rw [← e]
  rw [Nat.and_assoc]
  exact Nat.and_zero _

private theorem lead_one {c : Char} (hc : c.utf8Size = 1) : lead c = c.val.toUInt8 := by
  simp [lead, String.utf8EncodeChar_eq_singleton hc]

/-- A single byte is sufficient to decide equality at a known character boundary. -/
theorem matchByte {c : Char} (hc : c.utf8Size = 1) {s : String.Slice} (p : s.Pos) (h : p ≠ s.endPos) :
    ((p.byte h).toNat == c.toNat) = (p.get h == c) := by
  have raw : c.toNat = c.val.toUInt8.toNat := by
    rw [UInt32.toNat_toUInt8, Nat.mod_eq_of_lt (Nat.lt_trans (ascii hc) (by decide))]
    rfl
  rw [raw]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, UInt8.toNat_inj]
  constructor
  · intro eq
    have sz : (p.get h).utf8Size = 1 := by
      rw [← String.Slice.Pos.utf8ByteSize_byte]
      simp only [UInt8.utf8ByteSize, eq, ascii_high hc, ite_true]
    apply String.utf8EncodeChar_inj
    rw [String.utf8EncodeChar_eq_singleton hc, String.utf8EncodeChar_eq_singleton sz]
    rw [byte_lead p h, lead_one sz] at eq
    rw [eq]
  · intro eq
    rw [byte_lead p h, eq, lead_one hc]

private theorem second {R : Type} {b c : Char} (hb : b.utf8Size = 1) (hc : c.utf8Size = 1)
    (yes : Char → R) (no : R) (s : String) (p : s.toSlice.Pos) :
    (match readByte s p.offset.byteIdx with
     | some y => if y.toNat == b.toNat then yes b else if y.toNat == c.toNat then yes c else no
     | none => no) =
    (match move ⟨⟨s.toSlice, p⟩⟩ with
     | some (_, v) => if (v == b || v == c) then yes v else no
     | none => no) := by
  rw [readByte_spec]
  by_cases h : p = s.toSlice.endPos
  · simp only [move, dite_eq_left h]
  · simp only [move, dite_eq_right h, matchByte hb, matchByte hc, Bool.or_eq_true, beq_iff_eq]
    by_cases e : p.get h = b
    · simp [e]
    · by_cases f : p.get h = c
      · rw [ite_eq_right e]; simp [f]
      · simp [e, f]

theorem same {R : Type} {a b c : Char} (ha : a.utf8Size = 1) (hb : b.utf8Size = 1) (hc : c.utf8Size = 1)
    (yes : Char → R) (no : R) (s : String) :
    (match ParseIt.Parser.parseString (ε := Error.Trivial)
      ((token a *> token b) <|> (token a *> token c)) s with
     | .ok v => yes v | .error _ => no) = twoBytes a b c yes no s := by
  unfold token
  refine Eq.trans (three_filter (· == a) (· == b) (· == c) yes no s) ?_
  symm
  unfold twoBytes emit CharIterator.ofSlice
  have hb0 := readByte_spec s s.toSlice.startPos
  rw [show s.toSlice.startPos.offset.byteIdx = 0 from rfl] at hb0
  rw [hb0]
  simp only [move]
  by_cases h : s.toSlice.startPos = s.toSlice.endPos
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h, matchByte ha]
    by_cases g : (s.toSlice.startPos.get h == a) = true
    · rw [ite_eq_left g, ite_eq_left g]
      have hl := second hb hc yes no s (s.toSlice.startPos.next h)
      rw [String.Slice.Pos.byteIdx_offset_next, (beq_iff_eq.mp g), ha] at hl
      by_cases u : s.toSlice.startPos.next h = s.toSlice.endPos
      · simp only [move, dite_eq_left u] at hl ⊢; exact hl
      · simp only [move, dite_eq_right u] at hl ⊢; exact hl
    · simp only [ite_eq_right g]

def original (s : String) : Nat :=
  match ParseIt.Parser.parseString (ε := Error.Trivial)
      ((token 'a' *> token 'b') <|> (token 'a' *> token 'c')) s with
  | .ok v => v.toNat
  | .error _ => 1

def reduced (s : String) : Nat := twoBytes 'a' 'b' 'c' Char.toNat 1 s

theorem correct : original = reduced := by
  funext s
  exact same (a := 'a') (b := 'b') (c := 'c') rfl rfl rfl Char.toNat 1 s

-- Multi-byte literals can share a leading byte. Without the restriction
-- a valid second token such as 'β' would no longer be recognized.
example : ParseIt.Parser.parseString (ε := Error.Trivial)
    ((token 'a' *> token 'β') <|> (token 'a' *> token 'γ')) "aβ" = .ok 'β' ∧
    twoBytes 'a' 'β' 'γ' Char.toNat 1 "aβ" = 1 := by
  constructor
  · simp only [parse_after, token_view]
    rfl
  · rfl

-- Dynamic inputs with zero, one and two tokens, Unicode in either
-- position, and a varying irrelevant suffix.
def text (i : Nat) : String :=
  let tail := Char.ofNat (0x1f600 + i % 64)
  match i % 12 with
  | 0 => ""
  | 1 => "a"
  | 2 => "ac"
  | 3 => "ab"
  | 4 => "ad"
  | 5 => "βb"
  | 6 => "aβ"
  | 7 => "ab".push tail
  | 8 => "ac".push tail
  | 9 => "b".push tail
  | 10 => "a".push tail
  | _ => "abβγ".push tail

def run (f : String → Nat) : Nat → Nat → Nat
  | 0, h => h
  | n+1, h => run f n ((31*h + f (text n) + 13) % 1000003)

def raw (n : Nat) := run original n 17
def fast (n : Nat) := run reduced n 17

theorem whole : raw = fast := by
  unfold raw fast
  rw [correct]

example : (List.range 12).map (fun i => reduced (text i)) =
    [1, 1, 99, 98, 1, 1, 1, 98, 99, 1, 1, 98] := rfl
example : raw 13 = 991043 := by rw [whole]; rfl

#print axioms twoBytes
#print axioms reduced
#print axioms whole
end ParseAscii
