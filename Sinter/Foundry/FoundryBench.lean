/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.Lower
import Sinter.Foundry.TowerCollapse

/-! Two closed guests. The CRC kernel advances a CRC-64/XZ register
by a runtime number of zero bits. The tensor kernel differentiates a
polynomial, then evaluates it in four independent lanes modulo 2^32. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Sinter.Foundry
open Ir Core

namespace Crc

/-- Bytecode has three read capabilities. Only registers 0 (count)
and 1 (CRC) admit writes. Register 2 holds the reflected polynomial. -/
def program : List UInt8 := [1,3,4,5,2,6,7,8,9,10,0,11,12]

def polynomial : UInt64 := 0xc96c5795d7870f42

structure Frame where
  count : VReg := 4
  crc : VReg := 5
  stack : List VReg := []
  next : VReg := 8

def Frame.push (s : Frame) (x : VReg) := {s with stack := x::s.stack}

def Frame.calc (s : Frame) (xs : List VReg) (e : Expr) : Frame × Option Op :=
  (⟨s.count,s.crc,s.next::xs,s.next+1⟩,some (.set s.next e))

def step (s : Frame) (byte : UInt8) : Option (Frame × Option Op) :=
  match byte, s.stack with
  | 0, _ => some (s.push s.count,none)
  | 1, _ => some (s.push s.crc,none)
  | 2, _ => some (s.push 3,none)
  | 3, x::_ => some (s.push x,none)
  | 4, x::xs => some (s.calc xs (.imm .shl64 x 63))
  | 5, x::xs => some (s.calc xs (.imm .ashr64 x 63))
  | 6, x::y::xs => some (s.calc xs (.bin .and64 y x))
  | 7, x::y::xs => some ({s with stack := y::x::xs},none)
  | 8, x::xs => some (s.calc xs (.imm .lshr64 x 1))
  | 9, x::y::xs => some (s.calc xs (.bin .xor64 y x))
  | 10, x::xs => some ({s with crc := x, stack := xs},none)
  | 11, x::xs => some (s.calc xs (.imm .sub64 x 1))
  | 12, x::xs => some ({s with count := x, stack := xs},none)
  | _, _ => none

/-- #tooth Reject underflow and a purported write to the key. -/
theorem tooth_capability :
    step {} 6 = none ∧ step { stack := [4] } 13 = none := ⟨rfl,rfl⟩

def back (s : Frame) : Meta :=
  .quote (.edge ⟨1,2,#[4,5],#[s.count,s.crc]⟩)

/-- An ill-formed instruction or leftover stack rejects the whole
static program. Stack manipulation and capability lookup emit no slots. -/
def decode : List UInt8 → Frame → Option Meta
  | [], s => if s.stack.isEmpty then some (back s) else none
  | byte::rest, s => do
    let (s',op) ← step s byte
    let k ← decode rest s'
    return match op with
    | none => k
    | some a => .seq (.quote a) k

/-- The unspecialized operational semantics fetches and dispatches the
next byte after each dynamic operation, every time around the loop. -/
def dispatch (m : SinterModule) : List UInt8 → Frame → Run
  | [], s => if s.stack.isEmpty then
      Op.run m (.edge ⟨1,2,#[4,5],#[s.count,s.crc]⟩) else fun _ _ => none
  | byte::rest, s => fun n st =>
    match step s byte with
    | none => none
    | some (s',none) => dispatch m rest s' n st
    | some (s',some op) => thenRun (Op.run m op n st) (dispatch m rest s')

theorem decode_sound (m : SinterModule) {bs : List UInt8} {s : Frame} {b : Meta}
    (ok : decode bs s = some b) : b.run (Op.run m) = dispatch m bs s := by
  induction bs generalizing b s with
  | nil =>
    rw [decode] at ok
    split at ok <;> try contradiction
    rename_i hempty
    cases ok
    rw [dispatch,ite_eq_left hempty]
    rfl
  | cons x xs ih =>
    rw [decode] at ok
    cases hs : step s x with
    | none => rw [hs] at ok; contradiction
    | some next =>
      obtain ⟨t,op⟩ := next
      rw [hs] at ok
      cases hx : decode xs t with
      | none => simp [hx] at ok
      | some k =>
        cases op <;> simp [hx] at ok <;> subst b <;>
          simp only [dispatch,hs,Staged.run,ih hx]

def entry : Meta := .seq (.quote (.set 3 (.lit .i64 polynomial)))
  (.quote (.edge ⟨1,2,#[4,5],#[0,1]⟩))

def test : Meta := .seq (.quote (.observe 0 6))
  (.branch 4 (.quote (.edge ⟨2,4,#[],#[]⟩)) (.quote (.edge ⟨3,11,#[],#[]⟩)))

abbrev Program := {bs : List UInt8 // (decode bs {}).isSome}

def interp (p : Program) : Meta :=
  let body := (decode p.val {}).get p.property
  .join 3 [] (.join 1 [polynomial] entry
    (.loop 1 #[4,5] (.join 2 [] test body))) (.quote (.ret 5 14))

def evalVm (bs : List UInt8) (i : Input) : Result :=
  let run := Op.run i.mod
  let body : Run := fun n s => thenRun (test.run run n s) (goTo 2 (dispatch i.mod bs {}))
  let loop : Run := fun k => iterate 1 body k k
  thenRun (thenRun (entry.run run i.fuel i.state) (goTo 1 loop)) (goTo 3 (run (.ret 5 14)))

theorem vm_sound (p : Program) (i : Input) : evalInterp interp p i = evalVm p.val i := by
  have h := decode_sound i.mod (Option.some_get p.property).symm
  simp only [evalInterp,interp,Staged.run,h]
  rfl

def guest : Program := ⟨program,rfl⟩
def region := futamuraSpecialize interp guest

def packed := lower "crc64"
  #[.i64,.i64,.tok,.i64,.i64,.i64,.tok,.tok,.i64,.i64,.i64,.i64,.i64,.i64,.tok]
  [⟨[0,1],2⟩,⟨[4,5],6⟩,⟨[],7⟩,⟨[],14⟩] region

def fn : SinterFunc := packed.get (by rfl)

theorem starts : Starts fn 0 region := by
  exact Starts.join (seq_starts (block_ok fn 0)
    (Starts.loop (Starts.join (block_ok fn 1) (block_ok fn 2)) #[4,5] #[4,5] #[]) rfl)
    (block_ok fn 3)

theorem layout : LayoutProof fn (evalVm program) := by
  rw [show evalVm program = evalInterp interp guest from (funext (vm_sound guest)).symm]
  exact layout_of_starts starts

end Crc

namespace Tensor
open Isa.FloatSimd

/-- A vector micro-VM. Its homogeneous vector registers are mapped into
SSA names. The two word arguments pack lanes (0,1) and (2,3). -/
inductive Micro where
  | input
  | coeff (d : VReg) (c : UInt32)
  | splat (d x : VReg)
  | mul (d x y : VReg)
  | add (d x y : VReg)
  | extract (d x : VReg) (lane : UInt32)
  | reduce (d x y : VReg)
  | ret (r : VReg)

def vec (op : FpSimdOp) (d x : VReg) (y := noReg) (imm := (0 : UInt32)) : Meta :=
  .quote (.simd op.code d x y noReg imm)

def vm : Interpreter Micro
  | .input => vec .v128FromPair64 4 0 1
  | .coeff d c => .quote (.set d (.imm .mul64 2 c))
  | .splat d x => vec .i32x4Splat d x
  | .mul d x y => vec .i32x4Mul d x y
  | .add d x y => vec .i32x4Add d x y
  | .extract d x i => vec .v128Extract64 d x noReg i
  | .reduce d x y => .quote (.set d (.bin .xor64 x y))
  | .ret r => .quote (.ret r 3)

inductive Poly where
  | coeffs (ascending : List UInt32)
  | diff (p : Poly)

def coefficients : Poly → List UInt32
  | .coeffs xs => xs
  | .diff p => ((coefficients p).drop 1).zipIdx.map fun (c,i) => c * (i+1).toUInt32

def emit (a : Micro) (k : Staged Micro) := Staged.seq (.quote a) k

def horner : List UInt32 → VReg → VReg → Staged Micro
  | [], acc, d =>
    emit (.extract d acc 0) <| emit (.extract (d+1) acc 1) <|
    emit (.reduce (d+2) d (d+1)) (.quote (.ret (d+2)))
  | c::cs, acc, d =>
    .metaLet c.toUInt64 fun n =>
      emit (.coeff d n.toUInt32) <| emit (.splat (d+1) d) <|
      emit (.mul (d+2) acc 4) <| emit (.add (d+3) (d+2) (d+1)) <|
      horner cs (d+3) (d+4)

/-- Runtime scale is register 2. Differentiate statically, and multiply
each remaining coefficient by the scale before splatting. -/
def high (p : Poly) : Staged Micro :=
  let cs := (coefficients p).reverse
  emit .input <| emit (.coeff 5 (cs.headD 0)) <| emit (.splat 6 5) <|
    horner (cs.drop 1) 6 7

def guest := Poly.diff (.coeffs [3,5,4,7,1])
def region := towerCollapse high vm guest

theorem derivative : coefficients guest = [5,8,21,4] := rfl

def packed := lower "horner4"
  #[.i64,.i64,.i64,.tok,.v128,.i64,.v128,
    .i64,.v128,.v128,.v128,.i64,.v128,.v128,.v128,.i64,.v128,.v128,.v128,
    .i64,.i64,.i64] [⟨[0,1,2],3⟩] region

def fn : SinterFunc := packed.get (by rfl)

/-- Actual packed scalar coefficients 4 and 8 were strength-reduced. -/
theorem rewrites_fired :
    fn.getSlot? 1 = some (.aluImm .shl64 5 2 2) ∧
    fn.getSlot? 7 = some (.aluImm .shl64 11 2 3) := ⟨rfl,rfl⟩

theorem starts : Starts fn 0 region := block_ok fn 0

def evalTower (i : Input) :=
  (high guest).run (fun a => (vm a).run (Op.run i.mod)) i.fuel i.state

theorem layout : LayoutProof fn evalTower := by
  constructor
  intro s cur en id n
  unfold evalTower
  rw [← (towerCollapse_sound high vm guest).2]
  exact starts cur en id n emptyCache

end Tensor

end Sinter.Foundry
