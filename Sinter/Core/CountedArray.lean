-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Foundry.ExoNative

/-!
# A raw word slice as an observation of an ordinary Lean array

An in-place counted operation requires a writable view with sufficient
logical space. Physical guard bytes and spare capacity do not count.
A caller must separately establish exclusive write access or provide a
copy. The source operation remains a pure `Array.map`.
-/
set_option autoImplicit false
namespace Sinter.Core.CountedArray
open Sinter.Ir Slab Counted Sinter.Foundry.ExoSchedule

abbrev Source := Array UInt64 → UInt64 → Array UInt64
def source (op : Op) : Source := fun xs k => xs.map (fun x => op.scalar x k)

structure Represents (offset : UInt32) (xs : Array UInt64) (v : ArenaView) : Prop where
  valid : v.wf
  fits : offset.toNat + 8 * xs.size ≤ v.byteLen.toNat
  read : ∀ i (h : i < xs.size), baReadU64LE v.bytes (offset.toNat + 8*i) = xs[i]

structure Frame (offset : UInt32) (n : Nat) (v w : ArenaView) : Prop where
  base : w.basePtr = v.basePtr
  mask : w.maskPow2Minus1 = v.maskPow2Minus1
  length : w.byteLen = v.byteLen
  extent : w.bytes.size = v.bytes.size
  kept : ∀ j, j < offset.toNat ∨ offset.toNat + 8*n ≤ j →
    w.bytes.get! j = v.bytes.get! j

private theorem snoc {α : Type} (f : α → α) (n : Nat) (x : α) :
    times f (n+1) x = f (times f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private theorem words (op : Op) (keys : Slice) (src : ByteArray) (off n : Nat)
    (h : off + 8*n ≤ src.size) :
    let dst := times (one op src keys) n (off,src)
    dst.1 = off + 8*n ∧ dst.2.size = src.size ∧
    (∀ i, i < n → baReadU64LE dst.2 (off+8*i) =
      Counted.scalar op keys (baReadU64LE src (off+8*i))) ∧
    (∀ j, j < off ∨ off+8*n ≤ j → dst.2.get! j = src.get! j) := by
  induction n with
  | zero => simp [times]
  | succ n ih =>
    obtain ⟨cursor,sz,read,frame⟩ := ih (by omega)
    rw [snoc]
    simp only [one, cursor, baWriteU64LE_size, sz]
    refine ⟨by omega, trivial, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
      · rw [baReadU64LE_write_disjoint _ _ _ _ (Or.inr (by omega)), read i lt]
      · subst i
        exact baReadU64LE_write_self _ _ _ (by rw [sz]; omega)
    · intro j hj
      rw [baWriteU64LE_get!_out _ _ _ _ (by omega), frame j (by omega)]

def schedule (op : Op) (offset : UInt32) : Loop :=
  {view := 0,count := 0,op,operands := #[1],offset,width := 2,packed := true}

theorem selected (op : Op) (off : UInt32) :
    autoVectorizeRegion (scalarKernel op 0 off) = .counted (schedule op off) := by
  rw [autoVectorizeRegion,scalarKernel,RegionPass.visit]
  simp [RegionPass.applyAt,Packed.schedule,simd,Morphism.thenDo,splitTileLoop,packSimdV128,schedule,Bind.kleisliRight]

def result (op : Op) (off : UInt32) (n : Nat) (key : UInt64) (v : ArenaView) :=
  mapView (schedule op off) #[n.toUInt64,key] v

/-- Every initialized word agrees with the Lean source. Header, spare
    capacity, physical guard bytes and backing extent are preserved. -/
theorem map (op : Op) (off : UInt32) (xs : Array UInt64) (k : UInt64)
    (v : ArenaView) (hx : Represents off xs v) :
    let w := result op off xs.size k v
    Represents off (source op xs k) w ∧ Frame off xs.size v w := by
  have hv := hx.valid
  have hl := hx.fits
  simp only [ArenaView.wf, Bool.and_eq_true, decide_eq_true_eq] at hv
  have space : off.toNat + 8*xs.size ≤ v.bytes.size := by omega
  have lengthBound := v.byteLen.toNat_lt
  have count : xs.size.toUInt64.toNat = xs.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have rd : rdReg #[xs.size.toUInt64,k] 0 = xs.size.toUInt64 := rfl
  have ks : (schedule op off).operands.map (rdReg #[xs.size.toUInt64,k]) = #[k] := by
    apply Array.ext (by simp [schedule])
    intro i hi _
    simp [schedule] at hi
    subst i
    rw [Array.getElem_map]
    rfl
  have small : xs.size ≤ (v.bytes.size-off.toNat)/8 := by omega
  unfold result
  rw [map_ok _ (by simp [legal,schedule]),ks]
  simp only [schedule,rd,count,Nat.min_eq_left small]
  obtain ⟨_,sz,read,fr⟩ := words op #[k] v.bytes off.toNat xs.size space
  refine ⟨⟨?_,?_,?_⟩,⟨rfl,rfl,rfl,sz,fr⟩⟩
  · simpa only [ArenaView.wf,sz] using hx.valid
  · simpa only [source, Array.size_map] using hl
  · intro i hi
    have hi' : i < xs.size := by simpa only [source, Array.size_map] using hi
    simp only [read i hi',hx.read i hi',source,Array.getElem_map]
    rfl


/-- The native map consumes a count, not a capacity. Requiring a
    well-formed view and logical space prevents the packed loop from
    crossing the mask, or silently clamping against guard bytes. -/
def admits (v : ArenaView) (off : UInt32) (n : Nat) : Bool :=
  v.wf && decide (off.toNat + 8*n ≤ v.byteLen.toNat)

theorem represents_admits {off xs v} (h : Represents off xs v) :
    admits v off xs.size = true := by
  simp [admits,h.valid,h.fits]

/-- The array identity is checked when the adapter is built, not
    inferred from the operation name or the layout of its arguments. -/
structure Adapter (f : Source) where
  op : Op
  exactMap : f = source op

def Adapter.lower {f} (a : Adapter f) (name : String) (off : UInt32 := 0) : Option SinterFunc :=
  Sinter.Foundry.ExoSchedule.lower name (autoVectorizeRegion (scalarKernel a.op 0 off))

/-- Link the actual lowering call to the schedule whose payload and
    frame are established below. This does not assume an arbitrary
    managed array can be passed to a raw slice kernel. -/
theorem Adapter.planned {f} (a : Adapter f) (name : String) (off : UInt32) :
    a.lower name off = Sinter.Foundry.ExoSchedule.lower name (.counted (schedule a.op off)) := by
  rw [Adapter.lower,selected]

theorem Adapter.agrees {f} (a : Adapter f) (off : UInt32) (xs : Array UInt64) (k : UInt64)
    (v : ArenaView) (hx : Represents off xs v) :
    let w := result a.op off xs.size k v
    Represents off (f xs k) w ∧ Frame off xs.size v w := by
  rcases a with ⟨op,rfl⟩
  exact map op off xs k v hx


/-- Runtime adapter for an already private, unsigned word slice.
    Refuse overlong ranges before calling the unguarded SSA kernel.
    The owner supplies exclusive access and a truthful initialized count. -/
def Adapter.invoke? {f} (a : Adapter f) (off : UInt32) (v : ArenaView)
    (n : Nat) (key : UInt64) (fuel : Nat) : Option StepOutcome := do
  guard (admits v off n)
  let fn ← a.lower "counted" off
  evalModule fuel {funcs := #[fn],entryFunc := 0} [n.toUInt64,key] #[v]

theorem Adapter.refuses {f} (a : Adapter f) (off : UInt32) (v : ArenaView)
    (n : Nat) (key : UInt64) (fuel : Nat) (bad : off.toNat + 8*n > v.byteLen.toNat) :
    a.invoke? off v n key fuel = none := by
  simp [invoke?,admits,guard,Nat.not_le_of_gt bad]

end Sinter.Core.CountedArray
