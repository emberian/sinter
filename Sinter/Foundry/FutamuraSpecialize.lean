/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.Staged2Ltt
import Sinter.Core.SlottedEgglog
import Sinter.Core.ScopedAeGraph

/-! First projection for staged operational interpreters. Interpreter
branches, opcode fetch and immutable dictionaries live at the meta level.
Guest control is represented by lexical joins and back edges. Budget and
embedding only govern inlining. A stopped drive retains a native join,
never a call back to an interpreter. -/
set_option autoImplicit false
namespace Sinter.Foundry
open Core Ir

structure Rules where
  edit : Expr → Expr
  sound : ∀ s e, (edit e).eval s = e.eval s

/-- Transport the slotted ANF power-of-two rule through the machine
immediate encoding. The sign-extension check matters for bit 31. -/
def strength : Expr → Expr
  | .imm .mul64 x c =>
    let d := ScopedAeGraph.sx c
    let k := d.toNat.log2
    if k < 64 ∧ d.toNat = 2^k ∧ ScopedAeGraph.sx k.toUInt32 = k.toUInt64 then .imm .shl64 x k.toUInt32 else .imm .mul64 x c
  | e => e

theorem strength_sound (s : ExecState) (e : Expr) : (strength e).eval s = e.eval s := by
  unfold strength
  split <;> try rfl
  rename_i x c
  dsimp only
  split <;> try rfl
  rename_i h
  let d := ScopedAeGraph.sx c
  let k := d.toNat.log2
  have small : k < 64 := h.1
  have cast : ScopedAeGraph.sx k.toUInt32 = k.toUInt64 := h.2.2
  change some (rdReg s.regs x <<< (ScopedAeGraph.sx k.toUInt32 &&& 63), (none : Option UInt64)) =
    some (rdReg s.regs x * d, none)
  rw [cast]
  exact congrArg (fun v => some (v,none)) (SlottedEgglog.powers (rdReg s.regs x) d k small h.2.1).1.symm

/-- Keep the full high-bank and fuel semantics of every scalar assignment. -/
def domain : Rules where
  edit e := ScopedAeGraph.simplify (ScopedAeGraph.canonical (strength e))
  sound s e := by rw [ScopedAeGraph.simplify_ok,ScopedAeGraph.canonical_ok,strength_sound]

def fault : Expr → UInt32
  | .len .. => 2
  | _ => 1

def Op.optimize (r : Rules) : Op → Op
  | .set d e => if fault (r.edit e) = fault e then .set d (r.edit e) else .set d e
  | op => op

theorem Op.optimize_sound (r : Rules) (m : SinterModule) (op : Op) :
    Op.run m (op.optimize r) = Op.run m op := by
  cases op <;> try rfl
  rename_i d e
  rw [Op.optimize]
  split <;> try rfl
  rename_i eq
  funext n s
  cases n <;> simp only [Op.run,atomRun,Assign.value,r.sound]
  split <;> try rfl
  exact congrArg (fun code => some (_,StepOutcome.trapped code s.arenas s.snaps)) eq

/-- Configurations share the supercompiler's CAM prefilter and Kruskal
relation. PC labels are exact, while environment words are bucketed. -/
def configuration (pc : UInt16) (env : List UInt64) : Supercompile.Config :=
  let t := Whistle.Tree.node (pc.toUInt64 + 256)
    (Supercompile.spine (Supercompile.atomShape {}) (env.map Perceus.AnfAtom.scalar)) .tip
  ⟨t,Whistle.summary t,rfl,[]⟩

abbrev Path := List Supercompile.Config
def whistles (p : Path) (c : Supercompile.Config) := p.any (Supercompile.embeds · c)

theorem eventual_whistle (f : Nat → Supercompile.Config) :
    ∃ j, whistles ((List.range j).map f) (f j) = true := by
  obtain ⟨i,j,lt,emb⟩ := Supercompile.embeds_wqo f
  exact ⟨j,List.any_eq_true.mpr ⟨f i,List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩,emb⟩⟩

/-- Remove the label test only when every normal exit is statically known. -/
def inlineJoin (h : UInt16) (a b : Object) : Object :=
  if port a.val = some h then ⟨.seq a.val b.val,.seq a.property b.property⟩
  else ⟨.join h a.val b.val,.join h a.property b.property⟩

theorem inlineJoin_sound (m : SinterModule) (h : UInt16) (a b : Object) :
    evalRegion m emptyCache (inlineJoin h a b).val =
    evalRegion m emptyCache (.join h a.val b.val) := by
  unfold inlineJoin
  split <;> try rfl
  rename_i hp
  funext k s
  simp only [evalRegion]
  exact (by simpa only [beq_self_eq_true,↓reduceIte] using
    (through hp m emptyCache k s h (evalRegion m emptyCache b.val)).symm)

/-- On a whistle or budget stop the continuation is quoted directly.
Unconditional meta reduction is independent of the optimization budget. -/
def drive (rules : Rules) (fuel : Nat) (path : Path) : Meta → Object
  | .quote op => ⟨(op.optimize rules).code,.primitive _⟩
  | .metaLet v f => drive rules fuel path (f v)
  | .metaIf b y n => if b then drive rules fuel path y else drive rules fuel path n
  | .seq a b =>
    let x := drive rules fuel path a
    let y := drive rules fuel path b
    ⟨.seq x.val y.val,.seq x.property y.property⟩
  | .branch r a b =>
    let x := drive rules fuel path a
    let y := drive rules fuel path b
    ⟨.branch r x.val y.val #[],.branch r x.property y.property⟩
  | .loop h ps b =>
    let x := drive rules fuel (configuration h [] :: path) b
    ⟨.loop h ps ps x.val #[],.loop h ps x.property⟩
  | .join h env a b =>
    let c := configuration h env
    let x := drive rules fuel path a
    if fuel == 0 || whistles path c then
      ⟨.join h x.val (erase b).val,.join h x.property (erase b).property⟩
    else inlineJoin h x (drive rules (fuel-1) (c :: path) b)

theorem drive_sound (rules : Rules) (m : SinterModule) (t : Meta) (fuel : Nat) (path : Path) :
    evalRegion m emptyCache (drive rules fuel path t).val = t.run (Op.run m) := by
  induction t generalizing fuel path with
  | metaIf b y n iy ino => cases b <;> simp [drive,Staged.run,iy,ino]
  | join h env a b ia ib =>
    rw [drive]
    dsimp only
    split
    · simp only [evalRegion,Staged.run,ia,(strongConservativity b).2]
    · rw [inlineJoin_sound]
      simp only [evalRegion,Staged.run,ia,ib]
  | _ => simp only [drive,Staged.run,evalRegion,Op.code_sound,Op.optimize_sound, *]

structure Input where
  mod : SinterModule
  fuel : Nat
  state : ExecState

def evalObject (r : SRegion) (i : Input) := evalRegion i.mod emptyCache r i.fuel i.state

variable {P : Type}
abbrev Interpreter (P : Type) := P → Meta

def evalInterp (interp : Interpreter P) (prog₀ : P) (i : Input) :=
  (interp prog₀).run (Op.run i.mod) i.fuel i.state

def futamuraSpecialize (interp : Interpreter P) (prog₀ : P)
    (rules := domain) (fuel := 64) : SRegion :=
  (drive rules fuel [] (interp prog₀)).val

theorem futamura1_sound (interp : Interpreter P) (prog₀ : P)
    (rules := domain) (fuel := 64) :
    ∀ input, evalObject (futamuraSpecialize interp prog₀ rules fuel) input =
      evalInterp interp prog₀ input := by
  intro i
  unfold evalObject futamuraSpecialize evalInterp
  rw [drive_sound]

theorem zeroResidue (interp : Interpreter P) (prog₀ : P) (rules := domain) (fuel := 64) :
    Pure (futamuraSpecialize interp prog₀ rules fuel) :=
  (drive rules fuel [] (interp prog₀)).property

/-- #tooth The same static PC with an extended environment whistles.
An unrelated PC does not. -/
theorem tooth_embedding :
    whistles [configuration 7 [1]] (configuration 7 [1,2]) = true ∧
    whistles [configuration 7 [1]] (configuration 8 [1,2]) = false := ⟨rfl,rfl⟩

end Sinter.Foundry
