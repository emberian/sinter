/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.FutamuraSpecialize

/-! Layout for the fall-through fragment. The frontend supplies the
register types and the parameters/token of each block. The region
determines all instructions, branch operands and block boundaries.
A LayoutProof ties the result to the source without executing either. -/
set_option autoImplicit false
namespace Sinter.Foundry
open Ir Core

structure Header where
  params : List VReg
  token : VReg

inductive Row where
  | op (slot : SinterSlot)
  | jump (e : Edge)
  | cond (x : VReg) (y n : Edge)

def edgeFits (e : Edge) : Bool := e.args.size == e.params.size && e.args.size < 256

def flatten : SRegion → Option (List Row)
  | .seq a b | .join _ a b => do return (← flatten a) ++ (← flatten b)
  | .loop _ _ _ b _ => flatten b
  | .step (.set ⟨d,e,.compute⟩) => some [.op (e.slot d)]
  | .step (.edge e) => if edgeFits e then some [.jump e] else none
  | .branch r (.step (.edge y)) (.step (.edge n)) _ =>
    if edgeFits y && edgeFits n then some [.cond r y n] else none
  | .effect op@(.fpSimd ..) | .effect op@(.observePt ..) | .effect op@(.ret ..) =>
    some [.op op]
  | _ => none

def Row.encode (tok : VReg) (off : Nat) : Row → SinterSlot × List VReg
  | .op slot => (slot,[])
  | .jump e => (.br e.target off.toUInt16 e.args.size.toUInt8 tok,e.args.toList)
  | .cond x y n => (.brCond x y.target off.toUInt16 y.args.size.toUInt8
      n.target (off + y.args.size).toUInt16 n.args.size.toUInt8 tok,y.args.toList ++ n.args.toList)

structure Packed where
  blocks : List SinterBlock := []
  slots : List SinterSlot := []
  args : List VReg := []

def pack : List Row → List Header → Nat → Nat → Nat → Option Packed
  | [], [], start, pc, _ => if start == pc then some {} else none
  | row :: rest, h :: hs, start, pc, off => do
    let (op,xs) := row.encode h.token off
    if op.isTerminator then
      let b : SinterBlock := ⟨start.toUInt32,(pc+1).toUInt32,
        (off+xs.length).toUInt16,h.params.length.toUInt8,h.token⟩
      let p ← pack rest hs (pc+1) (pc+1) (off+xs.length+h.params.length)
      return ⟨b::p.blocks,op::p.slots,xs ++ h.params ++ p.args⟩
    else
      let p ← pack rest (h::hs) start (pc+1) off
      return {p with slots := op :: p.slots}
  | _, _, _, _, _ => none

def lower (name : String) (types : Array ValTy) (hs : List Header) (r : SRegion) :
    Option SinterFunc := do
  let h ← hs.head?
  let p ← pack (← flatten r) hs 0 0 0
  guard (types.size < 65536 && p.args.length < 65536 && p.blocks.length < 65536 &&
    p.slots.length < 2^32 && hs.all (·.params.length < 256))
  return SinterFunc.ofSlots name h.params.length.toUInt8 .i64 types
    p.blocks.toArray p.slots.toArray p.args.toArray

/-- Inlining a unique continuation preserves the stronger open-block
simulation used by the SSA correctness proof. -/
theorem seq_starts {f : SinterFunc} {i j : UInt16} {a b : SRegion}
    (ha : Starts f i a) (hb : Starts f j b) (p : port a = some j) :
    Starts f i (.seq a b) := by
  intro m s cur en id n ρ
  have h := (ha.join hb) cur en id n ρ
  simp only [evalRegion] at h ⊢
  have eq := through p m ρ n s j (evalRegion m ρ b)
  simp only [beq_self_eq_true,↓reduceIte] at eq
  rw [← eq]
  exact h

def single (f : SinterFunc) : SinterModule := { funcs := #[f], entryFunc := 0 }

/-- Entry semantics for an interpreted program, using the same argument
convention as evalModule, including invalid arity and timeouts. -/
def invoke (f : SinterFunc) (sem : Input → Result) (fuel : Nat)
    (args : List UInt64) (arenas : Array ArenaView) : Option StepOutcome :=
  if hb : 0 < f.blocks.size then
    let b := f.blocks[0]
    match f.getArgs b.paramsOff b.paramsCnt with
    | some xs =>
      if xs.length == args.length then
        let regs := bindParams (Array.replicate f.numRegs.toNat 0) xs args
        finish (single f) (sem ⟨single f,fuel,
          {funcId := 0, blkId := 0, pc := b.startOp,regs,frames := [],arenas,snaps := []}⟩)
      else none
    | none => none
  else none

/-- The code generator must supply this proof for its emitted layout. -/
structure LayoutProof (f : SinterFunc) (sem : Input → Result) : Prop where
  sim : ∀ {s}, Current f (single f) s → Entry f s → s.blkId = 0 →
    ∀ n, Sim f (single f) n s (sem ⟨single f,n,s⟩)

theorem layout_of_starts {f : SinterFunc} {P : Type} {interp : Interpreter P} {p : P}
    (h : Starts f 0 (futamuraSpecialize interp p)) : LayoutProof f (evalInterp interp p) := by
  constructor
  intro s cur en id n
  rw [← futamura1_sound]
  exact h cur en id n emptyCache

theorem LayoutProof.sound {f : SinterFunc} {sem : Input → Result}
    (h : LayoutProof f sem) (fuel : Nat) (args : List UInt64) (arenas : Array ArenaView) :
    evalModule fuel (single f) args arenas = invoke f sem fuel args arenas := by
  unfold evalModule invoke
  rw [dite_eq_left (show (single f).entryFunc.toNat < (single f).funcs.size from Nat.zero_lt_succ 0)]
  dsimp only
  simp only [show ∀ h, (single f).funcs[(single f).entryFunc.toNat]'h = f from fun _ => rfl]
  split <;> try rfl
  rename_i hb
  cases f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt <;> try rfl
  dsimp only
  split <;> try rfl
  symm
  apply Sim.done (f := f)
  apply h.sim
  · exact ⟨rfl,hb⟩
  · exact ⟨_,Array.getElem?_eq_getElem hb,rfl⟩
  · rfl

end Sinter.Foundry
