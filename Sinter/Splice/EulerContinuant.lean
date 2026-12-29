-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.Field

/-! Ordered trace digests. These algebraic laws alone make no security
claim. The splice operations expect cached summaries at the edit boundaries. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Sinter.Splice

structure Mat where
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq, Repr

def I : Mat := ⟨1,0,0,1⟩
def M (k : F) : Mat := ⟨k,1,1,0⟩
def M₀ := M
def M₁ := M
def M_b (x y : F) (bit : Bool) := if bit then M₁ y else M₀ x

def dot (a b c d : F) := gf128Add (gf128Mul a c) (gf128Mul b d)

def mm (x y : Mat) : Mat :=
  ⟨dot x.a x.b y.a y.c, dot x.a x.b y.b y.d,
   dot x.c x.d y.a y.c, dot x.c x.d y.b y.d⟩

instance : Mul Mat := ⟨mm⟩
def det (x : Mat) : F := dot x.a x.b x.d x.c
def inv (x : Mat) : Mat := ⟨x.d,x.b,x.c,x.a⟩

open Poly

theorem mul_zero (x : F) : mul x 0 = 0#128 := eval_zero x 128
theorem zero_mul (x : F) : mul 0 x = 0#128 := by rw [comm, mul_zero]
theorem one_mul (x : F) : mul 1 x = x := by rw [comm, mul_one]
theorem left_comm (x y z : F) : mul x (mul y z) = mul y (mul x z) :=
  exchange x y z 128 128
theorem xor_left (x y z : F) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by ac_rfl
theorem xor2 (x y : F) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem mm_eq (x y : Mat) : x * y = mm x y := rfl

local macro "matrix_nf" : tactic => `(tactic|
  simp only [det, inv, I, M, mm_eq, mm, dot, gf128Add, gf128Mul_eq,
    add_left, add_right, mul_zero, zero_mul, one_mul, mul_one, assoc, comm,
    left_comm, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero, xor2,
    BitVec.xor_assoc, BitVec.xor_comm, xor_left])

theorem det_M (x : F) : det (M x) = 1 := by matrix_nf
theorem det_M_b (x y : F) (b : Bool) : det (M_b x y b) = 1 := by
  cases b <;> apply det_M
theorem det_I : det I = 1 := by matrix_nf
theorem det_mul (x y : Mat) : det (x * y) = gf128Mul (det x) (det y) := by
  matrix_nf

theorem mm_assoc (x y z : Mat) : x * y * z = x * (y * z) := by matrix_nf
theorem mm_I (x : Mat) : x * I = x := by matrix_nf
theorem I_mm (x : Mat) : I * x = x := by matrix_nf

theorem mm_inv (x : Mat) (h : det x = 1) : x * inv x = I := by
  have e : x * inv x = ⟨det x,0#128,0#128,det x⟩ := by matrix_nf
  rw [e,h]; rfl
theorem inv_mm (x : Mat) (h : det x = 1) : inv x * x = I := by
  have e : inv x * x = ⟨det x,0#128,0#128,det x⟩ := by matrix_nf
  rw [e,h]; rfl

/-- The two rows update independently. Only two field products per symbol. -/
def advance (x : Mat) (k : F) : Mat :=
  ⟨gf128Mul x.a k ^^^ x.b, x.a, gf128Mul x.c k ^^^ x.d, x.c⟩

theorem advance_eq (x : Mat) (k : F) : advance x k = x * M k := by
  unfold advance
  matrix_nf

def auth (xs : List F) := xs.foldl advance I

theorem fold_auth (xs : List F) (x : Mat) : xs.foldl advance x = x * auth xs := by
  induction xs generalizing x with
  | nil => exact (mm_I x).symm
  | cons k ks ih =>
    change ks.foldl advance (advance x k) = x * ks.foldl advance (advance I k)
    rw [ih, ih (advance I k), advance_eq, advance_eq, I_mm, mm_assoc]

theorem auth_nil : auth [] = I := rfl
theorem auth_one (k : F) : auth [k] = M k := by
  change advance I k = _
  rw [advance_eq, I_mm]

theorem auth_append (u v : List F) : auth (u ++ v) = auth u * auth v := by
  unfold auth
  rw [List.foldl_append, fold_auth v]; rfl

theorem det_auth (xs : List F) : det (auth xs) = 1 := by
  induction xs with
  | nil => exact det_I
  | cons k ks ih =>
    change det (auth ([k] ++ ks)) = _
    rw [auth_append, auth_one, det_mul, ih, det_M, gf128Mul_eq, mul_one]

def authBits (x y : F) (bits : List Bool) :=
  auth (bits.map fun b => if b then y else x)

theorem authBits_append (x y : F) (u v : List Bool) :
    authBits x y (u ++ v) = authBits x y u * authBits x y v := by
  rw [authBits, List.map_append, auth_append]; rfl

/-- The last argument includes the old middle, which the inverse cancels. -/
def replaceTail (pre oldMid newMid oldTail : Mat) := pre * newMid * inv oldMid * oldTail

theorem hot_splice (pre oldMid newMid suf : List F) :
    auth (pre ++ newMid ++ suf) =
      replaceTail (auth pre) (auth oldMid) (auth newMid) (auth (oldMid ++ suf)) := by
  simp only [replaceTail, auth_append]
  rw [mm_assoc _ (inv _), ← mm_assoc (inv _), inv_mm _ (det_auth _), I_mm]

/-- Alternatively reuse the whole buffer and a prefix. -/
def replaceWhole (pre oldMid newMid whole : Mat) :=
  replaceTail pre oldMid newMid (inv pre * whole)

theorem hot_splice_whole (pre oldMid newMid suf : List F) :
    auth (pre ++ newMid ++ suf) =
      replaceWhole (auth pre) (auth oldMid) (auth newMid) (auth (pre ++ oldMid ++ suf)) := by
  rw [hot_splice pre oldMid, replaceWhole, List.append_assoc pre oldMid,
      auth_append pre, ← mm_assoc (inv _), inv_mm _ (det_auth _), I_mm]

theorem cancel_context (p s : List F) {x y : Mat}
    (h : auth p * x * auth s = auth p * y * auth s) : x = y := by
  have e := congrArg (fun t => inv (auth p) * (t * inv (auth s))) h
  simpa only [mm_assoc, mm_inv _ (det_auth _), mm_I, ← mm_assoc (inv _),
    inv_mm _ (det_auth _), I_mm] using e

/-- #tooth A replacement at any fixed position changes the digest. -/
theorem bit_flip {x y : F} (h : x ≠ y) (p s : List F) :
    auth (p ++ [x] ++ s) ≠ auth (p ++ [y] ++ s) := by
  simp only [auth_append, auth_one]
  intro e
  exact h (congrArg Mat.a (cancel_context p s e))

/-- #tooth Transposing distinct generators is observable in entry (0,1). -/
theorem transpose_ne {x y : F} (h : x ≠ y) : M₀ x * M₁ y ≠ M₁ y * M₀ x := by
  intro e
  have t := congrArg Mat.b e
  simp only [M₀,M₁,M,mm_eq,mm,dot,gf128Add,gf128Mul_eq,mul_one,mul_zero,BitVec.xor_zero] at t
  exact h t

/-- #tooth The suffix-only inverse formula fails even on deletion of one symbol. -/
theorem suffix_only_false (x : F) :
    auth ([] ++ [] ++ []) ≠ auth [] * auth [] * inv (auth [x]) * auth [] := by
  rw [auth_one, auth_nil, I_mm, I_mm, mm_I]
  intro e
  have bad : (0 : F) = 1 := congrArg Mat.b e
  exact (by decide : (0 : F) ≠ 1) bad

theorem transpose_context {x y : F} (h : x ≠ y) (p s : List F) :
    auth (p ++ [x,y] ++ s) ≠ auth (p ++ [y,x] ++ s) := by
  change auth (p ++ ([x] ++ [y]) ++ s) ≠ auth (p ++ ([y] ++ [x]) ++ s)
  simp only [auth_append, auth_one]
  exact fun e => transpose_ne h (cancel_context p s e)
#trjitt_verify_axioms transpose_context

theorem bit_flip_bits {x y : F} (h : x ≠ y) (p s : List Bool) :
    authBits x y (p ++ [false] ++ s) ≠ authBits x y (p ++ [true] ++ s) := by
  simp only [authBits, List.map_append, List.map_cons, List.map_nil]
  exact bit_flip h _ _
#trjitt_verify_axioms bit_flip_bits

/-- An actual bit-packed trace can be streamed bytewise in low-bit-first order. -/
def byteBits (b : UInt8) := (List.range 8).map b.toBitVec.getLsbD
def authBytes (x y : F) (bs : List UInt8) := authBits x y (bs.flatMap byteBits)
theorem authBytes_append (x y : F) (u v : List UInt8) :
    authBytes x y (u ++ v) = authBytes x y u * authBytes x y v := by
  simp only [authBytes, List.flatMap_append, authBits_append]
#trjitt_verify_axioms authBytes_append

inductive Node where
  | symbol (k : F)
  | cat (left right : Nat)

/-- Straight-line programs use absolute, backwards-only references. Both
edges may reference the same node. Each cat reads twice and pushes once. -/
def runDag {α : Type} (leaf : F → α) (join : α → α → α) :
    List Node → Array α → Option (Array α)
  | [], a => some a
  | .symbol k :: rest, a => runDag leaf join rest (a.push (leaf k))
  | .cat l r :: rest, a => do
    let x ← a[l]?
    let y ← a[r]?
    runDag leaf join rest (a.push (join x y))

def dagAuth (ns : List Node) := runDag M (· * ·) ns #[]
def expand (ns : List Node) := runDag (fun k => [k]) (· ++ ·) ns #[]

theorem runDag_map (ns : List Node) (a : Array (List F)) :
    runDag M (· * ·) ns (a.map auth) =
      (runDag (fun k => [k]) (· ++ ·) ns a).map (Array.map auth) := by
  induction ns generalizing a with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | symbol k => simpa [runDag, auth_one] using ih (a.push [k])
    | cat l r =>
      simp only [runDag, Array.getElem?_map]
      cases e : a[l]? <;> cases f : a[r]? <;> simp [e,f]
      rename_i x y
      simpa [auth_append] using ih (a.push (x ++ y))

theorem dagAuth_eq (ns : List Node) : dagAuth ns = (expand ns).map (Array.map auth) :=
  by simpa [dagAuth, expand] using runDag_map ns #[]

theorem shared_node (x : F) :
    dagAuth [.symbol x, .cat 0 0] = some #[M x, M x * M x] := rfl

/-- #tooth Forward edges and cycles have no value. -/
theorem bad_edge (x : F) : dagAuth [.symbol x, .cat 0 1] = none := rfl

#trjitt_verify_axioms mul_zero
#trjitt_verify_axioms zero_mul
#trjitt_verify_axioms one_mul
#trjitt_verify_axioms left_comm
#trjitt_verify_axioms xor_left
#trjitt_verify_axioms xor2
#trjitt_verify_axioms mm_eq
#trjitt_verify_axioms det_M
#trjitt_verify_axioms det_M_b
#trjitt_verify_axioms det_I
#trjitt_verify_axioms det_mul
#trjitt_verify_axioms mm_assoc
#trjitt_verify_axioms mm_I
#trjitt_verify_axioms I_mm
#trjitt_verify_axioms mm_inv
#trjitt_verify_axioms inv_mm
#trjitt_verify_axioms advance_eq
#trjitt_verify_axioms fold_auth
#trjitt_verify_axioms auth_nil
#trjitt_verify_axioms auth_one
#trjitt_verify_axioms auth_append
#trjitt_verify_axioms det_auth
#trjitt_verify_axioms authBits_append
#trjitt_verify_axioms hot_splice
#trjitt_verify_axioms hot_splice_whole
#trjitt_verify_axioms cancel_context
#trjitt_verify_axioms bit_flip
#trjitt_verify_axioms transpose_ne
#trjitt_verify_axioms suffix_only_false
#trjitt_verify_axioms runDag_map
#trjitt_verify_axioms dagAuth_eq
#trjitt_verify_axioms shared_node
#trjitt_verify_axioms bad_edge
end Sinter.Splice
