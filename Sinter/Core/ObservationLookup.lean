-- SPDX-License-Identifier: AGPL-3.0-only
/-!
# Checked byte lookup for a fixed alphabet

Verify the byte/character correspondence once. A dynamic raw offset
still needs a bounds check. Keep the original operation off the proven
domain, including the operational panic behavior of `get!`.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Lookup

def byte (s : String) (i : Nat) (h : i < s.utf8ByteSize) : Char :=
  Char.ofNat (s.getUTF8Byte ⟨i⟩ h).toNat

/-- Check the *input* of `String.ofList`. Re-decoding a literal via
    `s.toList` in the kernel is considerably more expensive. -/
def check (cs : List Char) := cs.all (fun c => c.utf8Size == 1)

private theorem read (i k : Nat) (cs : List Char) (ok : check cs = true)
    (hi : k < cs.utf8Encode.size) :
    let c := Char.ofNat cs.utf8Encode[k].toNat
    String.Pos.Raw.utf8GetAux cs ⟨i⟩ ⟨i+k⟩ = c ∧
    String.Pos.Raw.utf8GetAux? cs ⟨i⟩ ⟨i+k⟩ = some c := by
  induction cs generalizing i k with
  | nil => simp at hi
  | cons c cs ih =>
    have ⟨width,rest⟩ : c.utf8Size = 1 ∧ check cs = true := by simpa [check] using ok
    have head : [c].utf8Encode.size = 1 := by
      simp [List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton width]
    simp only [List.utf8Encode_cons (l := cs), ByteArray.size_append, head] at hi
    simp only [List.utf8Encode_cons (l := cs), String.Pos.Raw.utf8GetAux, String.Pos.Raw.utf8GetAux?]
    cases k with
    | zero =>
      have lim := Char.utf8Size_eq_one_iff.mp width
      have bound : c.val.toNat ≤ 127 := UInt32.le_iff_toNat_le.mp lim
      have same : c.toUInt8.toNat = c.toNat := by
        change c.val.toNat % 256 = c.val.toNat
        exact Nat.mod_eq_of_lt (by omega)
      simp only [ByteArray.getElem_append_left (by omega : 0 < [c].utf8Encode.size)]
      simp [List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton width, same]
    | succ k =>
      have ne : (⟨i⟩ : String.Pos.Raw) ≠ ⟨i + k.succ⟩ := by
        intro eq
        have : i = i + k.succ := congrArg String.Pos.Raw.byteIdx eq
        omega
      have step : (⟨i⟩ : String.Pos.Raw) + c = ⟨i+1⟩ := by
        apply String.Pos.Raw.ext
        rw [String.Pos.Raw.byteIdx_add_char, width]
      rw [ite_eq_right ne, ite_eq_right ne]
      simp only [step, ByteArray.getElem_append_right
        (by omega : [c].utf8Encode.size ≤ k.succ), head, Nat.succ_sub_one,
        show i + k.succ = i + 1 + k by omega]
      exact ih (i+1) k rest (by omega)

private theorem lookup (cs : List Char) (ok : check cs = true) (p : String.Pos.Raw)
    (hi : p.byteIdx < (String.ofList cs).utf8ByteSize) :
    let s := String.ofList cs
    let c := byte s p.byteIdx hi
    String.Pos.Raw.utf8GetAux s.toList ⟨0⟩ p = c ∧
    String.Pos.Raw.utf8GetAux? s.toList ⟨0⟩ p = some c := by
  have h := read 0 p.byteIdx cs ok hi
  simp only [String.toList_ofList]
  simp only [Nat.zero_add] at h
  exact h

def get (s : String) (p : String.Pos.Raw) : Char :=
  if h : p.byteIdx < s.utf8ByteSize then byte s p.byteIdx h else p.get s

def bang (s : String) (p : String.Pos.Raw) : Char :=
  if h : p.byteIdx < s.utf8ByteSize then byte s p.byteIdx h else p.get! s

def optional (s : String) (p : String.Pos.Raw) : Option Char :=
  -- Use the reference body on a miss. This backend has no
  -- `lean_string_utf8_get_opt` extern, even on a cold path.
  if h : p.byteIdx < s.utf8ByteSize then some (byte s p.byteIdx h)
  else String.Pos.Raw.utf8GetAux? s.toList 0 p

theorem get_eq (s : String) (cs : List Char) (eq : s = String.ofList cs)
    (ok : check cs = true) : String.Pos.Raw.get s = get s := by
  subst s
  funext p
  unfold get
  split
  next hi => exact (lookup cs ok p hi).1
  · rfl

theorem bang_eq (s : String) (cs : List Char) (eq : s = String.ofList cs)
    (ok : check cs = true) : String.Pos.Raw.get! s = bang s := by
  subst s
  funext p
  unfold bang
  split
  next hi => exact (lookup cs ok p hi).1
  · rfl

theorem optional_eq (s : String) (cs : List Char) (eq : s = String.ofList cs)
    (ok : check cs = true) : String.Pos.Raw.get? s = optional s := by
  subst s
  funext p
  unfold optional
  split
  next hi => exact (lookup cs ok p hi).2
  · rfl

end Sinter.Core.Observation.Lookup
