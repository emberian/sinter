/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.Counted
import Sinter.Core.Packed

/-! Structured machine regions. Every edge carries a resolved parallel
assignment. Loop parameters are bound by the incoming edge, including on
re-entry. Block numbers on edges are lexical exit names. The interpreter
never fetches an instruction for a structured step. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Sinter.Core
open Sinter.Ir

def suppliedStep (op : SinterSlot) := stepWith fun _ _ => some op

def totalAlu : AluOp → Bool
  | .udiv64 | .sdiv64 | .urem64 | .srem64
  | .udiv32 | .sdiv32 | .urem32 | .srem32 => false
  | _ => true

/-- The high half is absent for operations preserving the old high bank. -/
abbrev Value := UInt64 × Option UInt64

inductive Expr where
  | lit (ty : ValTy) (n : UInt64)
  | mov (ty : ValTy) (x : VReg)
  | bin (op : AluOp) (x y : VReg)
  | imm (op : AluOp) (x : VReg) (k : UInt32)
  | cmp (cc : CmpCond) (small : Bool) (x y : VReg)
  | mux (ty : ValTy) (c x y : VReg)
  | len (v tok : UInt16)
  deriving DecidableEq, Inhabited

def Expr.slot (d : VReg) : Expr → SinterSlot
  | .lit t n => .const64 t d n
  | .mov t x => .mov t d x
  | .bin op x y => .alu op d x y
  | .imm op x k => .aluImm op d x k
  | .cmp cc w x y => .cmp cc w d x y
  | .mux t c x y => .select t d c x y
  | .len v tok => .viewLen d v tok

def Expr.reads : Expr → List VReg
  | .mov _ x | .imm _ x _ => [x]
  | .bin _ x y | .cmp _ _ x y => [x,y]
  | .mux _ c x y => [c,x,y]
  | _ => []

def Expr.safe : Expr → Bool
  | .bin op .. | .imm op .. => totalAlu op
  | .len .. => false -- a missing arena traps in Sem
  | _ => true

def Expr.eval (s : ExecState) : Expr → Option Value
  | .lit _ n => some (n,some 0)
  | .mov _ x => some (rdReg s.regs x,some (rdReg s.regsHi x))
  | .bin op x y => (evalAlu op (rdReg s.regs x) (rdReg s.regs y)).map (·,none)
  | .imm op x k =>
    (evalAlu op (rdReg s.regs x) (UInt64.ofBitVec (k.toBitVec.signExtend 64))).map (·,none)
  | .cmp cc w x y => some (evalCmp cc w (rdReg s.regs x) (rdReg s.regs y),none)
  | .mux _ c x y =>
    let r := if rdReg s.regs c != 0 then x else y
    some (rdReg s.regs r,some (rdReg s.regsHi r))
  | .len v _ => s.arenas[v.toNat]?.map (fun a => (a.byteLen,none))

def put (s : ExecState) (d : VReg) (v : Value) : ExecState :=
  {s with
    pc := s.pc+1, regs := wrReg s.regs d v.1,
    regsHi := match v.2 with
      | some x => wrRegHi s.regs.size s.regsHi d x
      | none => s.regsHi}

structure Edge where
  target : UInt16
  start : UInt32
  params : Array VReg
  args : Array VReg
  deriving Inhabited

def Edge.bind (e : Edge) (s : ExecState) : ExecState :=
  {s with
    blkId := e.target, pc := e.start,
    regs := bindParams s.regs e.params.toList (e.args.toList.map (rdReg s.regs)),
    regsHi := bindParamsHi s.regs.size s.regsHi e.params.toList (e.args.toList.map (rdReg s.regsHi))}

/-- Lexically scoped preheader temporaries. Failed view queries are latent
until the original instruction executes. No speculative trap is observable. -/
abbrev Cache := Expr → Option Value
def emptyCache : Cache := fun _ => none

inductive Source where
  | compute
  | saved
  | low (reg : VReg)
  deriving Inhabited

structure Assign where
  dst : VReg
  expr : Expr
  src : Source := .compute
  deriving Inhabited

def Assign.value (a : Assign) (ρ : Cache) (s : ExecState) : Option Value :=
  match a.src with
  | .compute => a.expr.eval s
  | .saved => ρ a.expr
  | .low r => some (rdReg s.regs r,none)

/-- Straight-line predicated instructions. Tests are captured before
either arm runs. A disabled write selects the old register value. -/
inductive Atom where
  | set (a : Assign)
  | edge (e : Edge)
  deriving Inhabited

inductive Linear where
  | atom (a : Atom)
  | append (l r : Linear)
  | select (cond : VReg) (yes no : Linear)
  deriving Inhabited

inductive SRegion where
  | step (a : Atom)
  | seq (first rest : SRegion)
  | branch (cond : VReg) (yes no : SRegion) (outs : Array VReg)
  | switch (idx : VReg) (arms : Array SRegion) (defaultR : SRegion) (outs : Array VReg)
  | loop (header : UInt16) (params inits : Array VReg) (body : SRegion) (outs : Array VReg)
  | join (label : UInt16) (first rest : SRegion)
  | letVal (e : Expr) (body : SRegion)
  | linear (code : Linear)
  | effect (op : SinterSlot)
  | cfg
  | counted (kernel : Counted.Loop)
  | packed (p : Packed.Pair)
  deriving Inhabited

/-- Normal exits carry remaining source fuel. Final outcomes include
traps, observations and arena contents exactly as in the flat interpreter. -/
abbrev Result := Option (Nat × StepOutcome)
abbrev Run := Nat → ExecState → Result

namespace Packed

/-- Floating slots use suppliedStep, which also checks the enclosing
function and block. Integer assignments need no such lookup. -/
def current (m : SinterModule) (s : ExecState) : Bool :=
  if h : s.funcId.toNat < m.funcs.size then decide (s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size)
  else false

def Op.value (op : Op) (v : UInt64) : Value :=
  (v,if op.floating then some 0 else none)

def Pair.run (p : Pair) (m : SinterModule) : Run
  | n+2, s =>
    if p.op.floating && !current m s then none else
    match p.op.eval (rdReg s.regs p.lo.x) (rdReg s.regs p.hi.x)
        (rdReg s.regs p.lo.y) (rdReg s.regs p.hi.y) with
    | none => none
    | some (x,y) =>
      some (n,.next (put (put s p.lo.dst (p.op.value x)) p.hi.dst (p.op.value y)))
  | _, _ => none

end Packed

def thenRun (x : Result) (k : Run) : Result :=
  match x with
  | some (n,.next s) => k n s
  | _ => x

def finish (m : SinterModule) : Result → Option StepOutcome
  | none => none
  | some (n,.next s) => runSteps n m s
  | some (_,o) => some o

def atomRun (ρ : Cache) (a : Atom) : Run
  | 0, _ => none
  | n+1, s => match a with
    | .edge e => some (n,.next (e.bind s))
    | .set a => match a.value ρ s with
      | some v => some (n,.next (put s a.dst v))
      | none => some (n,.trapped (match a.expr with | .len .. => 2 | _ => 1) s.arenas s.snaps)

/-- Predicate each individual write. The second stream starts in the
resulting state of the first. Both masks use the original condition,
including when an arm overwrites the condition register. -/
def Linear.masked (ρ : Cache) (enabled : Bool) : Linear → Run
  | .atom a => fun n s =>
    let next := atomRun ρ a n s
    if enabled then next else some (n,.next s)
  | .append l r => fun n s => thenRun (l.masked ρ enabled n s) (r.masked ρ enabled)
  | .select c y z => fun n s =>
    let p := rdReg s.regs c != 0
    thenRun (y.masked ρ (enabled && p) n s) (z.masked ρ (enabled && !p))

def Linear.run (ρ : Cache) (code : Linear) : Run := code.masked ρ true

theorem Linear.disabled (ρ : Cache) (code : Linear) (n : Nat) (s : ExecState) :
    code.masked ρ false n s = some (n,.next s) := by
  induction code generalizing n s <;> simp [masked, *, thenRun]

theorem Linear.run_atom (ρ : Cache) (a : Atom) :
    (Linear.atom a).run ρ = atomRun ρ a := rfl

theorem Linear.run_append (ρ : Cache) (a b : Linear) (n : Nat) (s : ExecState) :
    (a.append b).run ρ n s = thenRun (a.run ρ n s) (b.run ρ) := rfl

theorem Linear.run_select (ρ : Cache) (c : VReg) (a b : Linear) (n : Nat) (s : ExecState) :
    (Linear.select c a b).run ρ n s =
      if rdReg s.regs c != 0 then a.run ρ n s else b.run ρ n s := by
  simp only [run,masked,Bool.true_and]
  cases (rdReg s.regs c != 0) with
  | false => simp [disabled,thenRun]
  | true =>
    simp only [Bool.not_true,↓reduceIte]
    cases a.masked ρ true n s with
    | none => rfl
    | some p =>
      rcases p with ⟨k,o⟩
      cases o <;> first | rfl | exact disabled ..

def iterate (h : UInt16) (body : Run) : Nat → Run
  | 0 => fun _ _ => none
  | k+1 => fun n s =>
    thenRun (body n s) fun j t =>
      if t.blkId == h then iterate h body k j t else some (j,.next t)

def Cache.push (ρ : Cache) (e : Expr) (s : ExecState) : Cache :=
  fun x => if x = e then e.eval s else ρ x

/-- Run just the foreign call. At the first return to the incoming
frame depth the structured continuation resumes on the restored banks. -/
def callUntil (m : SinterModule) (depth : Nat) : Run
  | 0,_ => none
  | n+1,s =>
    match stepState m s with
    | none => none
    | some (.next t) =>
      if t.frames.length == depth then some (n,.next t) else callUntil m depth n t
    | some o => some (n,o)

/-- Terminal transfers leave the current function. -/
def transfer : SinterSlot → Bool
  | .call .. | .tailCall .. | .ret .. | .br .. | .brCond .. | .brTable .. => true
  | _ => false

def continueStep (m : SinterModule) (op : SinterSlot) (n : Nat) (s t : ExecState) : Result :=
  match op with
  | .call .. => callUntil m s.frames.length n t
  | _ => if transfer op then (runSteps n m t).map (0,·) else some (n,.next t)

def effectRun (m : SinterModule) (op : SinterSlot) : Run
  | 0, _ => none
  | n+1, s =>
    match suppliedStep op m s with
    | none => none
    | some (.next t) => continueStep m op n s t
    | some o => some (n,o)

def evalRegion (m : SinterModule) (ρ : Cache) : SRegion → Run
  | .step a => atomRun ρ a
  | .effect op => effectRun m op
  | .linear code => code.run ρ
  | .seq a b => fun n s => thenRun (evalRegion m ρ a n s) (evalRegion m ρ b)
  | .branch c y z _ => fun n s =>
    if rdReg s.regs c != 0 then evalRegion m ρ y n s else evalRegion m ρ z n s
  | .switch i arms d _ => fun n s =>
    let rs := arms.map fun arm => evalRegion m ρ arm
    (rs[(rdReg s.regs i).toNat]?.getD (evalRegion m ρ d)) n s
  | .join h a b => fun n s =>
    thenRun (evalRegion m ρ a n s) fun j t =>
      if t.blkId == h then evalRegion m ρ b j t else some (j,.next t)
  | .loop h _ _ b _ => fun n s => iterate h (evalRegion m ρ b) n n s
  | .letVal e b => fun n s => evalRegion m (ρ.push e s) b n s
  | .cfg => fun n s => (runSteps n m s).map (0,·)
  | .counted l => Counted.run l
  | .packed p => p.run m
termination_by r => sizeOf r

end Sinter.Core
