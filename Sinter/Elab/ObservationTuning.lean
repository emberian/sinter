-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Data.Json

/-! Native selection on one batch of programs with a common entry contract.
    Only the first representative of each exact instruction stream competes.
    An unchanged baseline can win unless a different image was requested.
    The decision is pure and independent of how the samples were collected. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationTuning
open Lean

private def word (a : ByteArray) (off n : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:n] do x := x + (a[off+i]?.getD 0).toNat * 256^i
  return x

/-- Read the .text section of a standalone Sinter ELF64 image. Check
    every range before extracting. Native certificate checking happens
    in the compiler independently of this timing and comparison tool. -/
def text? (a : ByteArray) : Option ByteArray := do
  guard (a.size ≥ 64 && a.extract 0 7 == ByteArray.mk #[127,69,76,70,2,1,1])
  let sh := word a 40 8
  let n := word a 60 2
  let index := word a 62 2
  guard (word a 58 2 == 64 && index < n && sh + 64*n ≤ a.size)
  let strings := sh + index*64
  let start := word a (strings+24) 8
  let size := word a (strings+32) 8
  guard (word a (strings+4) 4 == 3 && start+size ≤ a.size)
  let mut code := none
  for i in [:n] do
    let row := sh + i*64
    let name := word a row 4
    if name + 6 > size then continue
    let off := start+name
    if a.extract off (off+6) != ".text\x00".toUTF8 then continue
    let pc := word a (row+24) 8
    let bytes := word a (row+32) 8
    guard (code.isNone && word a (row+4) 4 == 1 && word a (row+8) 8 &&& 4 == 4 &&
      bytes > 0 && pc+bytes ≤ a.size)
    code := some (a.extract pc (pc+bytes))
  code

structure Row where
  index : Nat
  entry : String
  bytes : Nat
  same : Option String
  samples : Array Nat
  twiceMedian : Nat
  deriving Inhabited, Repr

/-- Samples are integer microseconds. Compare the sum of the two middle
    samples directly, including half-microsecond differences. -/
def summarize (names : Array String) (code : Array ByteArray)
    (samples : Array (Array Nat)) : Except String (Array Row) := do
  unless !names.isEmpty && code.size == names.size && samples.size == names.size do
    throw "incomplete image comparison"
  let mut rows := #[]
  for h : i in [:names.size] do
    let times := samples[i]!
    unless times.size == 6 && !code[i]!.isEmpty do throw "expected six samples and nonempty text"
    let sorted := times.qsort (· < ·)
    let earlier := (code.findIdx? (· == code[i]!)).filter (· < i)
    rows := rows.push ⟨i,names[i],code[i]!.size,earlier.bind (names[·]?),times,
      sorted[2]! + sorted[3]!⟩
  return rows

def Row.eligible (r : Row) (change : Bool) := r.same.isNone && (!change || r.index != 0)

def best : List Row → Option Row
  | [] => none
  | x :: xs => match best xs with
    | none => some x
    | some y => if x.twiceMedian ≤ y.twiceMedian then some x else some y

def choose (rs : Array Row) (change := false) := best (rs.toList.filter (·.eligible change))

private theorem best_spec {xs : List Row} {r : Row} (h : best xs = some r) :
    r ∈ xs ∧ ∀ s ∈ xs, r.twiceMedian ≤ s.twiceMedian := by
  induction xs generalizing r with
  | nil => simp [best] at h
  | cons x xs ih =>
    simp only [best] at h
    cases he : best xs with
    | none =>
      rw [he] at h
      cases h
      cases xs with
      | nil => simp
      | cons y ys => simp only [best] at he; split at he <;> first | contradiction | (split at he <;> contradiction)
    | some y =>
      have hs := ih he
      rw [he] at h
      simp only at h
      split at h
      · next le =>
        cases h
        exact ⟨List.mem_cons_self,fun z hz => (List.mem_cons.mp hz).elim
          (fun e => e ▸ Nat.le_refl _) (fun m => Nat.le_trans le (hs.2 _ m))⟩
      · next gt =>
        cases h
        exact ⟨List.mem_cons_of_mem _ hs.1,fun z hz => (List.mem_cons.mp hz).elim
          (fun e => e.symm ▸ Nat.le_of_not_ge gt) (hs.2 _)⟩

theorem choose_spec {rs : Array Row} {change : Bool} {r : Row} (h : choose rs change = some r) :
    r ∈ rs.toList ∧ r.eligible change ∧
    ∀ s ∈ rs.toList, s.eligible change → r.twiceMedian ≤ s.twiceMedian := by
  have hs := best_spec h
  exact ⟨(List.mem_filter.mp hs.1).1,(List.mem_filter.mp hs.1).2,
    fun s mem ok => hs.2 s (List.mem_filter.mpr ⟨mem,ok⟩)⟩

def Row.json (r : Row) : Json :=
  Json.mkObj [("entry",toJson r.entry),("textBytes",toJson r.bytes),("sameTextAs",toJson r.same),
    ("cpuMs",toJson (r.samples.map (fun t => t.toFloat / 1000))),
    ("medianMs",toJson (r.twiceMedian.toFloat / 2000))]

end Sinter.Elab.ObservationTuning
