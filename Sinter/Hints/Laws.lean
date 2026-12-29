/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! The carrier restricts the laws to values of the library's actual type.
The implementation obligations below connect the operation and both helpers
to the ANF interpreter in each table. No commutativity is required. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Sinter.Hints
open Sinter.Perceus

structure UserMonoidHint (α : Type) where
  opFnIdx : Nat
  encode : α → PureVal
  op : α → α → α
  unit : α
  idVal : PureVal
  id_eq : encode unit = idVal
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  left_id : ∀ a, op unit a = a
  right_id : ∀ a, op a unit = a

/-- Canonical list eliminator. The local table reserves entries 0 and 1
for the public entry and a private worker. Helpers start at index 2. -/
structure FoldSite (α β : Type) where
  hint : UserMonoidHint α
  mapIdx : Nat
  unitIdx : Nat
  input : β → PureVal
  g : β → α
  library : List AnfFunDecl
  name : String
  budget : Nat

namespace FoldSite
variable {α β : Type} (s : FoldSite α β)

def spine (s : FoldSite α β) : List β → PureVal
  | [] => .scalar 0
  | x :: xs => .ctor 1 [s.input x, s.spine xs]

def right : AnfFunDecl :=
  { name := s.name, params := [(0,.owned)]
    body := .cases 0 [
      .mk 0 true [] (.tailCall s.unitIdx []),
      .mk 1 false [1,2] (
        .letVal 3 (.directCall s.mapIdx [.var 1]) (
        .letVal 4 (.directCall 0 [.var 2]) (
        .tailCall s.hint.opFnIdx [.var 3,.var 4])))] none }

def worker : AnfFunDecl :=
  { name := s.name ++ ".acc", params := [(0,.owned),(5,.owned)]
    body := .cases 0 [
      .mk 0 true [] (.ret (.var 5)),
      .mk 1 false [1,2] (
        .letVal 3 (.directCall s.mapIdx [.var 1]) (
        .letVal 4 (.directCall s.hint.opFnIdx [.var 5,.var 3]) (
        .tailCall 1 [.var 2,.var 4])))] none }

def entry : AnfFunDecl :=
  { name := s.name, params := [(0,.owned)]
    body := .letVal 5 (.directCall s.unitIdx []) (.tailCall 1 [.var 0,.var 5]) }

def source : List AnfFunDecl :=
  s.right :: { name := "", params := [], body := .ret (.scalar 0) } :: s.library

def target : List AnfFunDecl := s.entry :: s.worker :: s.library

/-- Match the entire call spine, including argument order and binders.
The returned equality ties the matched expression to the simulated code. -/
def recognize (e : AnfExp) : Option (PLift (e = s.right.body)) :=
  match e with
  | .cases 0 [
      .mk 0 true [] (.tailCall z []),
      .mk 1 false [1,2] (
        .letVal 3 (.directCall g [.var 1]) (
        .letVal 4 (.directCall 0 [.var 2]) (
        .tailCall op [.var 3,.var 4])))] none =>
    if h : z = s.unitIdx ∧ g = s.mapIdx ∧ op = s.hint.opFnIdx then
      some ⟨by obtain ⟨rfl,rfl,rfl⟩ := h; rfl⟩
    else none
  | _ => none

def invoke (ds : List AnfFunDecl) (fuel f : Nat) (args : List PureVal) :=
  evalPureModule fuel ⟨ds,f⟩ args

/-- Library functions can be arbitrary ANF bodies. Their specifications
exclude table-extension effects and require termination on encoded inputs. -/
structure Implements (ds : List AnfFunDecl) : Prop where
  unit : ∀ k, s.budget ≤ k → invoke ds k s.unitIdx [] = some s.hint.idVal
  map : ∀ k, s.budget ≤ k → ∀ x,
    invoke ds k s.mapIdx [s.input x] = some (s.hint.encode (s.g x))
  op : ∀ k, s.budget ≤ k → ∀ a b,
    invoke ds k s.hint.opFnIdx [s.hint.encode a, s.hint.encode b] =
      some (s.hint.encode (s.hint.op a b))

structure Certified : Prop where
  before : s.Implements s.source
  after : s.Implements s.target

inductive Refusal where
  | foldShape (fn : String) (selfIdx mapIdx opIdx unitIdx : Nat)
  deriving DecidableEq, Repr

def rewrite (_ : s.Certified) (e : AnfExp) : Except Refusal AnfModule :=
  match s.recognize e with
  | some _ => .ok ⟨s.target,0⟩
  | none => .error (.foldShape s.name 0 s.mapIdx s.hint.opFnIdx s.unitIdx)

private theorem direct (ds : List AnfFunDecl) (k f : Nat) (ρ : PureEnv)
    (args : List AnfAtom) (vs : List PureVal) (h : evalPureAtoms ρ args = some vs) :
    evalPureRhs (k+1) ds ρ (.directCall f args) = invoke ds k f vs := by
  rw [evalPureRhs, h]
  unfold invoke evalPureModule
  cases ds[f]? <;> rfl

private theorem tail (ds : List AnfFunDecl) (k f : Nat) (ρ : PureEnv)
    (args : List AnfAtom) (vs : List PureVal) (h : evalPureAtoms ρ args = some vs) :
    evalPureExp (k+1) ds ρ [] (.tailCall f args) = invoke ds k f vs := by
  rw [evalPureExp, h]
  unfold invoke evalPureModule
  cases ds[f]? <;> rfl

def cost (s : FoldSite α β) : List β → Nat
  | [] => s.budget + 2
  | _ :: xs => s.cost xs + 4

theorem enough (xs : List β) : s.budget ≤ s.cost xs := by
  induction xs <;> rw [cost] <;> omega

def reduce (s : FoldSite α β) : List β → α
  | [] => s.hint.unit
  | x :: xs => s.hint.op (s.g x) (s.reduce xs)

private theorem source_eval (lib : s.Implements s.source) (xs : List β) :
    invoke s.source (s.cost xs) 0 [s.spine xs] = some (s.hint.encode (s.reduce xs)) := by
  induction xs with
  | nil =>
    change evalPureExp (s.budget+1) s.source _ [] (.tailCall s.unitIdx []) = _
    rw [tail _ _ _ _ _ [] rfl, lib.unit _ (by omega), reduce, s.hint.id_eq]
  | cons x xs ih =>
    let n := s.cost xs
    have hn : s.budget ≤ n := s.enough xs
    let ρ : PureEnv := [(2,s.spine xs),(1,s.input x),(0,s.spine (x :: xs))]
    change evalPureExp (n+3) s.source ρ [] (.letVal 3 (.directCall s.mapIdx [.var 1])
      (.letVal 4 (.directCall 0 [.var 2]) (.tailCall s.hint.opFnIdx [.var 3,.var 4]))) = _
    rw [evalPureExp, direct _ _ _ _ _ [s.input x] rfl, lib.map _ (by omega)]
    change evalPureExp (n+2) s.source _ [] (.letVal 4 (.directCall 0 [.var 2])
      (.tailCall s.hint.opFnIdx [.var 3,.var 4])) = _
    rw [evalPureExp, direct _ _ _ _ _ [s.spine xs] rfl, ih]
    change evalPureExp (n+1) s.source _ [] (.tailCall s.hint.opFnIdx [.var 3,.var 4]) = _
    rw [tail _ _ _ _ _ [s.hint.encode (s.g x), s.hint.encode (s.reduce xs)] rfl,
      lib.op _ hn, reduce]

private theorem worker_eval (lib : s.Implements s.target) (xs : List β) (a : α) :
    invoke s.target (s.cost xs) 1 [s.spine xs, s.hint.encode a] =
      some (s.hint.encode (s.hint.op a (s.reduce xs))) := by
  induction xs generalizing a with
  | nil => rw [reduce, s.hint.right_id]; rfl
  | cons x xs ih =>
    let n := s.cost xs
    have hn : s.budget ≤ n := s.enough xs
    let ρ : PureEnv := [(2,s.spine xs),(1,s.input x),(5,s.hint.encode a),(0,s.spine (x :: xs))]
    change evalPureExp (n+3) s.target ρ [] (.letVal 3 (.directCall s.mapIdx [.var 1])
      (.letVal 4 (.directCall s.hint.opFnIdx [.var 5,.var 3]) (.tailCall 1 [.var 2,.var 4]))) = _
    rw [evalPureExp, direct _ _ _ _ _ [s.input x] rfl, lib.map _ (by omega)]
    change evalPureExp (n+2) s.target _ [] (.letVal 4 (.directCall s.hint.opFnIdx [.var 5,.var 3])
      (.tailCall 1 [.var 2,.var 4])) = _
    rw [evalPureExp, direct _ _ _ _ _ [s.hint.encode a, s.hint.encode (s.g x)] rfl,
      lib.op _ hn]
    change evalPureExp (n+1) s.target _ [] (.tailCall 1 [.var 2,.var 4]) = _
    rw [tail _ _ _ _ _ [s.spine xs, s.hint.encode (s.hint.op a (s.g x))] rfl, ih,
      s.hint.assoc, reduce]

theorem target_eval (lib : s.Implements s.target) (xs : List β) :
    invoke s.target (s.cost xs + 2) 0 [s.spine xs] = some (s.hint.encode (s.reduce xs)) := by
  change evalPureExp (s.cost xs + 2) s.target [(0,s.spine xs)] []
    (.letVal 5 (.directCall s.unitIdx []) (.tailCall 1 [.var 0,.var 5])) = _
  rw [evalPureExp, direct _ _ _ _ _ [] rfl, lib.unit _ (s.enough xs), ← s.hint.id_eq]
  change evalPureExp (s.cost xs + 1) s.target _ [] (.tailCall 1 [.var 0,.var 5]) = _
  rw [tail _ _ _ _ _ [s.spine xs, s.hint.encode s.hint.unit] rfl,
    worker_eval s lib, s.hint.left_id]

theorem reduce_append (xs ys : List β) :
    s.reduce (xs ++ ys) = s.hint.op (s.reduce xs) (s.reduce ys) := by
  induction xs with
  | nil => simp [reduce, s.hint.left_id]
  | cons x xs ih => rw [List.cons_append, reduce, reduce, ih, s.hint.assoc]

/-- The two leaves are independent interpreter jobs. Only the final
application depends on both results. -/
def chunked (left right : List β) : Option PureVal :=
  match invoke s.target (s.cost left + 2) 0 [s.spine left],
        invoke s.target (s.cost right + 2) 0 [s.spine right] with
  | some a, some b => invoke s.target s.budget s.hint.opFnIdx [a,b]
  | _, _ => none

end FoldSite

open FoldSite
variable {α β : Type}

theorem userMonoid_tail_rewrite_sound (s : FoldSite α β) (cert : s.Certified) (xs : List β) :
    invoke s.target (s.cost xs + 2) 0 [s.spine xs] =
      invoke s.source (s.cost xs) 0 [s.spine xs] := by
  rw [s.target_eval cert.after, s.source_eval cert.before]

theorem userMonoid_chunked_reduce_sound (s : FoldSite α β) (cert : s.Certified)
    (xs ys : List β) :
    s.chunked xs ys = invoke s.source (s.cost (xs ++ ys)) 0 [s.spine (xs ++ ys)] := by
  rw [chunked, s.target_eval cert.after, s.target_eval cert.after, s.source_eval cert.before,
    s.reduce_append]
  exact cert.after.op _ (Nat.le_refl _) _ _

#trjitt_verify_axioms userMonoid_tail_rewrite_sound
#trjitt_verify_axioms userMonoid_chunked_reduce_sound

/-- Correctness for the expression actually matched and the table
actually returned by the executable recognizer. -/
theorem FoldSite.rewrite_eval (s : FoldSite α β) (cert : s.Certified)
    (e : AnfExp) (out : AnfModule) (ok : s.rewrite cert e = .ok out) (xs : List β) :
    evalPureModule (s.cost xs + 2) out [s.spine xs] =
      evalPureExp (s.cost xs) s.source [(0,s.spine xs)] [] e := by
  unfold FoldSite.rewrite at ok
  cases found : s.recognize e with
  | none => simp [found] at ok
  | some proof =>
    rw [found] at ok
    cases ok
    rw [proof.down]
    exact userMonoid_tail_rewrite_sound s cert xs

def FoldSite.bisect (s : FoldSite α β) (_ : s.Certified) (xs : List β) : Option PureVal :=
  let mid := xs.length / 2
  s.chunked (xs.take mid) (xs.drop mid)

theorem FoldSite.bisect_eval (s : FoldSite α β) (cert : s.Certified) (xs : List β) :
    s.bisect cert xs = invoke s.source (s.cost xs) 0 [s.spine xs] := by
  simp only [FoldSite.bisect, userMonoid_chunked_reduce_sound _ cert, List.take_append_drop]

#trjitt_verify_axioms FoldSite.rewrite_eval
#trjitt_verify_axioms FoldSite.bisect_eval

namespace Affine
abbrev Coeff := UInt64 × UInt64

def encode (x : Coeff) : PureVal := .ctor 7 [.scalar x.1, .scalar x.2]

def compose (x y : Coeff) : Coeff :=
  (x.1 * y.1, x.1 * y.2 + x.2)

def hint : UserMonoidHint Coeff where
  opFnIdx := 2
  encode := encode
  op := compose
  unit := (1,0)
  idVal := encode (1,0)
  id_eq := rfl
  assoc := by
    intro a b c
    simp [compose, UInt64.mul_assoc, UInt64.mul_add, UInt64.add_assoc]
  left_id := by intro a; simp [compose]
  right_id := by intro a; simp [compose]

def mulAdd : AnfFunDecl :=
  { name := "compose", params := [(0,.owned),(1,.owned)]
    body :=
      .letVal 2 (.projField 0 0) (
      .letVal 3 (.projField 0 1) (
      .letVal 4 (.projField 1 0) (
      .letVal 5 (.projField 1 1) (
      .letVal 6 (.prim .mul (.var 2) (.var 4)) (
      .letVal 7 (.prim .mul (.var 2) (.var 5)) (
      .letVal 8 (.prim .add (.var 7) (.var 3)) (
      .letVal 9 (.ctorBox 7 [.var 6,.var 8]) (.ret (.var 9))))))))) }

def site : FoldSite Coeff Coeff where
  hint := hint
  mapIdx := 3
  unitIdx := 4
  input := encode
  g := id
  name := "composeAll"
  library := [mulAdd, {name := "id", params := [(0,.owned)], body := .ret (.var 0)},
    {name := "unit", params := [], body :=
      .letVal 0 (.ctorBox 7 [.scalar 1,.scalar 0]) (.ret (.var 0))}]
  budget := 10

private theorem library_ok (a b : AnfFunDecl) :
    site.Implements (a :: b :: site.library) := by
  constructor <;> intro k hk <;> change 10 ≤ k at hk <;>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk <;> rw [Nat.add_comm] <;> intros <;> rfl

theorem certified : site.Certified := ⟨library_ok _ _, library_ok _ _⟩

/-- The two compositions are ordered. Reversing the leaves would give
a different intercept. -/
theorem ordered :
    site.rewrite certified site.right.body = .ok ⟨site.target,0⟩ ∧
    site.chunked [(2,3)] [(5,7)] = some (encode (10,17)) ∧
    compose (5,7) (2,3) = (10,22) := by
  refine ⟨rfl, ?_, rfl⟩
  rw [userMonoid_chunked_reduce_sound _ certified, site.source_eval certified.before]
  rfl

/-- #tooth Flipping the operands destroys the recognized fold shape. -/
theorem tooth_wrong_order :
    site.rewrite certified (.cases 0 [
      .mk 0 true [] (.tailCall 4 []),
      .mk 1 false [1,2] (
        .letVal 3 (.directCall 3 [.var 1]) (
        .letVal 4 (.directCall 0 [.var 2]) (
        .tailCall 2 [.var 4,.var 3])))] none) = .error (.foldShape "composeAll" 0 3 2 4) := rfl

/-- Check the generated worker after RC elaboration and SSA lowering.
The helper calls are allowed to return. The recursive edge cannot push. -/
def tailEdge : Bool :=
  let m := lowerAnfToSinterModule (perceusCompileModule ⟨site.target,0⟩)
  match m.funcs[1]!.decodeAllSlots with
  | none => false
  | some slots =>
    -- The two-argument header has an entry edge and a recursive edge.
    slots.countP (fun | .br 1 _ 2 _ => true | _ => false) == 2 &&
    Sinter.Ir.checkObserveBounded m.funcs[1]! &&
    slots.all (fun | .call _ _ _ 1 .. | .tailCall 1 .. => false | _ => true)

set_option maxRecDepth 65536 in
theorem worker_tail_edge : tailEdge = true := by decide +kernel

#trjitt_verify_axioms worker_tail_edge
#trjitt_verify_axioms certified
#trjitt_verify_axioms ordered
#trjitt_verify_axioms tooth_wrong_order
end Affine

def twicePlus (a b : UInt64) := 2 * a + b

/-- #tooth At (1,0,0) the proposed rewrite would change 2 to 4. -/
theorem tooth_nonassociative :
    ¬ ∃ h : UserMonoidHint UInt64, h.op = twicePlus := by
  rintro ⟨h,eq⟩
  have bad := h.assoc 1 0 0
  rw [eq] at bad
  exact (by decide : twicePlus (twicePlus 1 0) 0 ≠ twicePlus 1 (twicePlus 0 0)) bad

#trjitt_verify_axioms tooth_nonassociative
end Sinter.Hints
