/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.StructuredRegion

/-! Closed function windows. Source PCs are byte offsets on native targets and
slot indices on sBPF. Only the linker assigns dense block numbers. -/
set_option autoImplicit false
namespace Sinter.MegaGhidra
open Core Ir

inductive ISA where
  | x64 | arm64 | sbpf
  deriving BEq, Repr, Inhabited

inductive Flow where
  | next
  | jump (target : Nat)
  | test (cond : VReg) (yes no : Nat)
  | exit
  deriving Repr, Inhabited

structure Row where
  pc : Nat
  ops : List SinterSlot
  flow : Flow := .next
  deriving Inhabited

structure Graph where
  isa : ISA
  func : SinterFunc
  /-- One source PC for every lowered slot, including synthetic edges. -/
  origins : Array Nat
  deriving Inhabited

def Graph.program (g : Graph) : SinterModule := {funcs := #[g.func], entryFunc := 0}

def Graph.initial (g : Graph) (regs : Array UInt64) (arenas : Array ArenaView) : ExecState :=
  {funcId := 0, blkId := 0, pc := 0, regs := (Array.range g.func.numRegs.toNat).map
    (fun i => regs[i]?.getD 0), frames := [], arenas, snaps := []}

private def targets : Flow → List Nat
  | .jump t => [t]
  | .test _ y n => [y,n]
  | _ => []

private def resolve (ids : Std.HashMap Nat UInt16) (pc : Nat) : Except String UInt16 :=
  match ids[pc]? with
  | some id => .ok id
  | none => .error s!"target {pc} is outside the function or inside an instruction"

/-- Physical registers stay mutable, with disjoint temporary names from
32 up. No SSA dominance or register-allocation assumption enters the proof. -/
def link (isa : ISA) (rows : Array Row) : Except String Graph := do
  unless rows[0]?.map (·.pc) == some 0 do throw "missing entry"
  let mut leaders : Std.HashSet Nat := {0}
  let mut last := none
  for row in rows do
    if last.any (· ≥ row.pc) then throw "unordered source PCs"
    last := some row.pc
    for t in targets row.flow do leaders := leaders.insert t
  let mut ids : Std.HashMap Nat UInt16 := {}
  let mut fresh := true
  for r in rows do
    if fresh || leaders.contains r.pc then
      if ids.size ≥ 4096 then throw "function exceeds the 4096-block region limit"
      ids := ids.insert r.pc ids.size.toUInt16
    fresh := match r.flow with | .next => false | _ => true
  let mut slots := #[]
  let mut blocks := #[]
  let mut pcs := #[]
  let mut start := 0
  for i in [:rows.size] do
    let row := rows[i]!
    if row.ops.any (·.isTerminator) then throw "terminator inside block"
    for op in row.ops do
      slots := slots.push op
      pcs := pcs.push row.pc
    let term ← match row.flow with
      | .next => do
        let some r := rows[i+1]? | throw s!"fallthrough past end at {row.pc}"
        pure (ids[r.pc]?.map fun b => SinterSlot.br b 0 0 0)
      | .jump t => do pure (some (.br (← resolve ids t) 0 0 0))
      | .test c y n => do pure (some (.brCond c (← resolve ids y) 0 0 (← resolve ids n) 0 0 0))
      | .exit => pure (some (.ret .i64 0 0))
    if let some op := term then
      slots := slots.push op
      pcs := pcs.push row.pc
      if slots.size ≥ 2^32 then throw "slot address overflow"
      blocks := blocks.push (SinterBlock.mk start slots.size.toUInt32 0 0 0)
      start := slots.size.toUInt32
  let f := SinterFunc.ofSlots "recovered" 0 .i64 (Array.replicate 48 .i64) blocks slots #[]
  return ⟨isa, f, pcs⟩

/-- Normal block exits which still need binding. In a seq the first
edge has already been consumed. A join binds just its own label. -/
def escapes : SRegion → List UInt16
  | .step (.edge e) => [e.target]
  | .branch _ y n _ => escapes y ++ escapes n
  | .seq _ b | .letVal _ b => escapes b
  | .loop h _ _ b _ => (escapes b).filter (· != h)
  | .join h a b => (escapes a).filter (· != h) ++ escapes b
  | .switch .. | .cfg => [0]
  | _ => []

/-- A residual transfer can re-enter *any* block. The dispatcher carries
the actual block state and remaining slot fuel. It never restarts at 0. -/
def dispatch (f : SinterFunc) (m : SinterModule) : Nat → Nat → ExecState → Option StepOutcome
  | 0, _, _ => none
  | k+1, n, s =>
    match evalRegion m emptyCache (block f s.blkId) n s with
    | some (j,.next t) => dispatch f m k j t
    | other => finish m other

theorem dispatch_eq {f : SinterFunc} {m : SinterModule} {s : ExecState}
    (cur : Current f m s) (en : Entry f s) (k n : Nat) (le : n ≤ k) :
    dispatch f m k n s = runSteps n m s := by
  induction k generalizing n s with
  | zero => have : n = 0 := by omega
            subst n
            rfl
  | succ k ih =>
    have p := block_ok f s.blkId cur en rfl n emptyCache
    rw [dispatch, ← p.done]
    cases e : evalRegion m emptyCache (block f s.blkId) n s with
    | none => rfl
    | some pair =>
      rcases pair with ⟨j,o⟩
      cases o with
      | next t =>
        obtain ⟨lt,ct,et⟩ := p.exit e
        exact ih ct et j (by omega)
      | _ => rfl

def Graph.region (g : Graph) := elaborateRegion g.func.numRegs.toNat (liftFunc g.func)

def Graph.run (g : Graph) (n : Nat) (s : ExecState) : Option StepOutcome :=
  match evalRegion g.program emptyCache g.region n s with
  | some (j,.next t) => dispatch g.func g.program j j t
  | other => finish g.program other

/-- Exact at every fuel, including traps, observations, and memory. No
assumption on reducibility and no fallback to a guessed loop bound. -/
theorem liftedRegion_simulates_cfg (g : Graph) (n : Nat) (s : ExecState)
    (cur : Current g.func g.program s) (en : Entry g.func s)
    (id : s.blkId = 0) (sz : s.regs.size = g.func.numRegs.toNat) :
    g.run n s = runSteps n g.program s := by
  have p := lift_ok g.func cur en id n emptyCache
  unfold Graph.run Graph.region
  rw [← sz, elaborateRegion_ok, ← p.done]
  cases e : evalRegion g.program emptyCache (liftFunc g.func) n s with
  | none => rfl
  | some pair =>
    rcases pair with ⟨j,o⟩
    cases o with
    | next t =>
      obtain ⟨_,ct,et⟩ := p.exit e
      exact dispatch_eq ct et j j (Nat.le_refl _)
    | _ => rfl

end Sinter.MegaGhidra
