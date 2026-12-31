/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.DecisionGraph
import Sinter.Jit.LazyStubJit
import Sinter.Runtime.ProcBuilder

/-!
Compact kernel quotations have already lost their telescopes. Preserve their
argument slots, reduce structural redexes by need and compile the remaining
Boolean control flow. Each branch is a separate lazy SSA procedure. Only a
native call into its slot can request lowering of the continuation.
-/
set_option autoImplicit false
namespace Sinter.Jit.Decision
open Sinter.Frontend Sinter.Frontend.DecisionGraph Sinter.Ir LazyStubJit

structure Library where
  symbols : InternTable := {}
  rows : Array Row := #[]
  widths : Bool := false

private def arity? : String → Option Nat
  | "Nat.succ" | "System.Platform.getNumBits" => some 1
  | "List.length" | "Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.div" | "Nat.mod"
  | "Nat.pow" | "Nat.gcd" | "Nat.beq" | "Nat.ble" | "Nat.land" | "Nat.lor"
  | "Nat.xor" | "Nat.shiftLeft" | "Nat.shiftRight" => some 2
  | "List.get" | "List.drop" | "Quot.mk" => some 3
  | "Quot.lift" => some 6
  | _ => none

def extend (old : Library) (delta : List KDecl) (body : KExpr) :
    Except String (Library × Term) := do
  let (symbols,more,root) ← prepare old.symbols delta body
  let mut rows := old.rows
  for r in more do
    unless r.id == rows.size && r.params ≤ r.arity && r.arity ≤ 1024 do
      throw "invalid decision row"
    if r.kind == 2 && r.arity == r.params then throw "missing major premise"
    let row := match arity? r.name with
      | some arity => {r with arity, kind := 3}
      | none => r
    rows := rows.push row
  unless rows.size == symbols.names.size do throw "incomplete decision table"
  let bits := KName.mkStr3 "System" "Platform" "getNumBits"
  let widths := old.widths || (Cert.ConePure.refs body).contains bits || delta.any fun d =>
    match d with
    | .defn _ _ _ e _ => (Cert.ConePure.refs e).contains bits
    | .auxRec r => (Cert.ConePure.recRefs r).contains bits
    | .indBlock _ _ rs => rs.any fun r => (Cert.ConePure.recRefs r).contains bits
    | _ => false
  return (⟨symbols,rows,widths⟩,root)

private structure Test where
  le : Bool
  x : Nat
  y : Nat

private def Test.eval (t : Test) := if t.le then Nat.ble t.x t.y else Nat.beq t.x t.y

private inductive Value where
  | refused
  | erased
  | nat (n : Nat)
  | head (row : Row) (args : Array (Thunk Value))
  | lam (arity : Nat) (body : Term) (env : Array (Thunk Value))
  | test (t : Test)
  | branch (t : Test) (no yes : Thunk Value)
  deriving Inhabited

private abbrev Cells := Array (Thunk Value)
private abbrev Cell := Thunk Value

-- A constructor, function or projection in an operand position must be
-- known to specialize its consumer. In result position leave branches lazy.
private def expose : Nat → Value → Value
  | 0, _ => .refused
  | k+1, .branch t no yes => expose k (if t.eval then yes else no).get
  | _+1, v => v

private def read (x : Cell) := expose 65536 x.get
private def num? (x : Cell) : Option Nat := do
  let .nat n := read x | none
  return n

private def field? (x : Value) (i : Nat) : Option Cell := do
  let .head r args := x | none
  guard (r.kind == 1 && args.size == r.arity)
  args[r.params+i]?

private def listPrim (name : String) (args : Cells) : Option Value := do
  let get := name == "List.get"
  let len := name == "List.length"
  let mut xs := args[if get then 1 else args.size-1]!
  let n ← if len then pure 0 else
    if get then num? (← field? (read args[2]!) 0) else num? args[1]!
  for i in [:16777216] do
    if !len && i == n then
      if get then return (← field? (read xs) 0).get
      return xs.get
    let .head r vs := read xs | none
    if r.name == "List.nil" then
      if get then none
      return if len then .nat i else xs.get
    guard (r.name == "List.cons" && vs.size == 3)
    xs := vs[2]!
  none

private def binary (op : String) (x y : Nat) : Value :=
  match op with
  | "Nat.beq" => .test ⟨false,x,y⟩
  | "Nat.ble" => .test ⟨true,x,y⟩
  | "Nat.add" => .nat (x + y)
  | "Nat.sub" => .nat (x - y)
  | "Nat.mul" => .nat (x * y)
  | "Nat.div" => .nat (x / y)
  | "Nat.mod" => .nat (x % y)
  | "Nat.pow" => if y ≤ 2^20 then .nat (x ^ y) else .refused
  | "Nat.gcd" => .nat (x.gcd y)
  | "Nat.land" => .nat (x &&& y)
  | "Nat.lor" => .nat (x ||| y)
  | "Nat.xor" => .nat (x ^^^ y)
  | "Nat.shiftLeft" => if y ≤ 2^24 then .nat (x <<< y) else .refused
  | "Nat.shiftRight" => .nat (x >>> y)
  | _ => .refused

private structure Context where
  lib : Library
  width : Nat
  globals : Cells := #[]

private def Context.find (c : Context) (n : KName) : Option Row := do
  c.lib.rows[(← c.lib.symbols.find? n).toNat]?

private abbrev Apply := Value → Cells → Value
private abbrev Eval := Term → Cells → Value

private def prim (c : Context) (apply : Apply) (op : String) (xs : Cells) : Option Value := do
  match op with
  | "Nat.succ" => return .nat ((← num? xs[0]!) + 1)
  | "Quot.mk" => return xs[2]!.get
  | "Quot.lift" => return apply xs[3]!.get #[xs[5]!]
  | "List.get" | "List.drop" | "List.length" => listPrim op xs
  | "System.Platform.getNumBits" =>
    let r ← c.find (.mkStr2 "Subtype" "mk")
    guard (r.kind == 1 && r.params == 2 && r.arity == 4)
    let z := Thunk.mk fun _ => Value.erased
    return .head r #[z,z,Thunk.mk fun _ => .nat c.width,z]
  | _ => return binary op (← num? xs[0]!) (← num? xs[1]!)

private def iota (c : Context) (eval : Eval) (apply : Apply) (r : Row) (xs : Cells) :
    Option Value := do
  let major := read xs.back!
  let run := fun (rule : Term) (fields : Cells) =>
    apply (eval rule #[]) (xs.extract 0 r.params ++ fields)
  let ruleFor := fun (name : KName) => do
    let ctor ← c.find name
    let (_,rhs) ← r.rules.find? (·.1 == ctor.id)
    return rhs
  match major with
  | .test t =>
    let f ← ruleFor (.mkStr2 "Bool" "false")
    let y ← ruleFor (.mkStr2 "Bool" "true")
    return .branch t (Thunk.mk fun _ => run f #[]) (Thunk.mk fun _ => run y #[])
  | .nat 0 => return run (← ruleFor (.mkStr2 "Nat" "zero")) #[]
  | .nat (n+1) =>
    return run (← ruleFor (.mkStr2 "Nat" "succ")) #[Thunk.mk fun _ => .nat n]
  | .head ctor args =>
    guard (ctor.kind == 1 && ctor.arity == args.size)
    if ctor.name == "Bool.true" || ctor.name == "Bool.false" then
      let truth ← c.find (.mkStr2 "Bool" "true")
      let f ← ruleFor (.mkStr2 "Bool" "false")
      let y ← ruleFor (.mkStr2 "Bool" "true")
      return .branch ⟨false,ctor.id,truth.id⟩ (Thunk.mk fun _ => run f #[]) (Thunk.mk fun _ => run y #[])
    let (_,rhs) ← r.rules.find? (·.1 == ctor.id)
    return run rhs (args.extract ctor.params args.size)
  | .erased =>
    -- Singleton elimination of a proof supplies only erased fields.
    guard (r.rules.size == 1)
    let (id,rhs) ← r.rules[0]?
    let ctor ← c.lib.rows[id]?
    guard (ctor.kind == 1 && (← c.lib.rows[ctor.induct]?).kind == 4)
    return run rhs (Array.replicate (ctor.arity-ctor.params) (Thunk.mk fun _ => .erased))
  | _ => none

private def enter (c : Context) (eval : Eval) (apply : Apply) (v : Value) (xs : Cells) :
    Value := Id.run do
  if xs.isEmpty then return v
  match expose 65536 v with
  | .lam ar body env =>
    if xs.size < ar then return .lam (ar-xs.size) body (env ++ xs)
    return apply (eval body (env ++ xs.extract 0 ar)) (xs.extract ar xs.size)
  | .head r saved =>
    if saved.size ≥ r.arity then return .refused
    let all := saved ++ xs
    if all.size < r.arity then return .head r all
    let args := all.extract 0 r.arity
    let result := match r.kind with
      | 1 => some (Value.head r args)
      | 2 => iota c eval apply r args
      | 3 => prim c apply r.name args
      | _ => none
    return apply (result.getD .refused) (all.extract r.arity all.size)
  | _ => return .refused

private def global (eval : Eval) (r : Row) : Value :=
  if r.name == "Nat.zero" then .nat 0
  else if r.kind == 0 || r.kind == 4 then eval r.body #[]
  else if r.kind == 3 && r.arity == 0 then .refused
  else .head r #[]

private def reduce (c : Context) (eval : Eval) (apply : Apply) (e : Term) (env : Cells) :
    Value := Id.run do
  match e with
  | .erased => return .erased
  | .trap => return .refused
  | .bound i => return if i < env.size then env[env.size-1-i]!.get else .refused
  | .lit n => return .nat n
  | .global i =>
    if let some cell := c.globals[i]? then return cell.get
    let some row := c.lib.rows[i]? | return .refused
    return global eval row
  | .proj i x =>
    let some slot := field? (expose 65536 (eval x env)) i | return .refused
    return slot.get
  | .lam ar body => return .lam ar body env
  | .bind x b => return eval b (env.push (Thunk.mk fun _ => eval x env))
  | .app fn args =>
    let delayed := args.map fun x => Thunk.mk fun _ => eval x env
    return apply (eval fn env) delayed

mutual
private def evalAt (c : Context) : Nat → Eval
  | 0 => fun _ _ => .refused
  | k+1 => fun e env => reduce c (evalAt c k) (applyAt c k) e env

private def applyAt (c : Context) : Nat → Apply
  | 0 => fun _ _ => .refused
  | k+1 => fun v xs => enter c (evalAt c k) (applyAt c k) v xs
end

private def residual (lib : Library) (root : Term) (width : Nat) : Value :=
  let c : Context := {lib,width}
  let globals := lib.rows.map fun r => Thunk.mk fun _ => global (evalAt c 65536) r
  evalAt {c with globals} 65536 root #[]

open Sinter.Runtime.AllocBuildM

/-- Compare the most significant unequal limb. Bits above that word are
identical. Check the reduction against the full-precision operation before
lowering, including when both operands are equal. -/
private def Test.words (t : Test) : Option (UInt64 × UInt64) := do
  let shift := ((t.x ^^^ t.y).log2 / 64) * 64
  let x := (t.x >>> shift).toUInt64
  let y := (t.y >>> shift).toUInt64
  guard ((if t.le then decide (x ≤ y) else x == y) == t.eval)
  return (x,y)

private def emitTest (t : Test) (branch : Option (Nat × Nat)) : SinterFunc :=
  buildProc "decision" 0 do
    let entry ← reserveBlock
    enterBlock entry
    let some (x,y) := t.words | endTrap 1
    let v ← cmp (if t.le then .ule else .eq) (← constI64 x) (← constI64 y)
    match branch with
    | none => endRet (← sel v (← constI64 3) (← constI64 1))
    | some (l,r) =>
      let yes ← reserveBlock
      let no ← reserveBlock
      endBrCond v yes [] no []
      enterBlock yes
      endTailCall r.toUInt16 []
      enterBlock no
      endTailCall l.toUInt16 []

private def result (tag : Nat) : SinterFunc :=
  buildProc "decision" 0 do
    enterBlock (← reserveBlock)
    endRet (← constI64 tag.toUInt64)

-- Heap numbering fixes every call destination before any arm is forced.
-- A frontier node returns its continuation index in a disjoint tag range.
private def frontier := 255

private def procedure (i : Nat) (v : Value) : SinterFunc :=
  match v with
  | .test t => emitTest t none
  | .branch t _ _ =>
    if i < frontier then emitTest t (some (2*i+1,2*i+2)) else result (i+4)
  | .head r #[] =>
    if r.kind != 1 || r.arity != 0 then default
    else if r.name == "Bool.true" then result 3
    else if r.name == "Bool.false" then result 1
    else default
  | _ => default

private def window (root : Cell) : Cells := Id.run do
  let mut cells := #[root]
  for i in [:frontier] do
    let parent := cells[i]!
    for side in [false,true] do
      cells := cells.push (Thunk.mk fun _ =>
        match parent.get with
        | .branch _ no yes => (if side then yes else no).get
        | _ => .refused)
  return cells

private def program (cells : Cells) : Program :=
  let abi := Array.replicate cells.size (result 0)
  let bodies := cells.mapIdx fun i cell => Thunk.mk fun _ => procedure i cell.get
  ⟨{funcs := abi, entryFunc := 0},bodies,by simp [abi,bodies]⟩

/-- Each window is an acyclic, memory-free program with at most eight
branches on a path. Check the native result before using it as an index. -/
def replayWindow (p : Program) (tag : UInt64) : Bool :=
  match (lazyJit 128 p [] #[]).outcome with
  | some (.returned x ..) => x == tag
  | _ => false

theorem replayWindow_sound {p : Program} {tag : UInt64} (ok : replayWindow p tag = true) :
    ∃ a obs, evalModule 128 p.eager [] #[] = some (.returned tag a obs) := by
  unfold replayWindow at ok
  rw [(lazyJit_eq_eagerEval 128 p [] #[]).1] at ok
  split at ok
  · rename_i x a obs h
    exact ⟨a,obs,eq_of_beq ok ▸ h⟩
  · contradiction

/-- No unchecked continuation token is treated as a Boolean. A missing
arm, refused operation or invalid tag closes the decision session. -/
private def execute (lib : Library) (root : Term) (width : Nat) : IO (Bool × Nat) := do
  let mut next := Thunk.mk fun _ => residual lib root width
  let mut count := 0
  for _ in [:8192] do
    let cells := window next
    let p := program cells
    let (tag,n) ← Native.withSession p false fun s => do
      let tag ← s.invoke []
      return (tag,(← s.compiled).length)
    unless replayWindow p tag do throw (IO.userError "decision replay mismatch")
    count := count + n
    if tag == 1 || tag == 3 then return (tag == 3,count)
    unless tag.toNat ≥ frontier + 4 do throw (IO.userError "invalid continuation")
    let some cont := cells[tag.toNat-4]? | throw (IO.userError "missing continuation")
    next := cont
  throw (IO.userError "decision depth")

def run (lib : Library) (root : Term) (trace : Bool) : IO Bool := do
  let start ← IO.monoNanosNow
  let (answer,n) ← try execute lib root 64 catch ex =>
    if trace then IO.eprintln s!"sinter: graph trap {ex}"
    throw ex
  let mut count := n
  if lib.widths then
    let (other,k) ← execute lib root 32
    unless answer == other do
      if trace then IO.eprintln "sinter: width-dependent result"
      throw (IO.userError "word size disagreement")
    count := count + k
  if trace then
    IO.eprintln s!"sinter: graph compiled={count} rows={lib.rows.size} bits={lib.widths.toNat} jit_us={((← IO.monoNanosNow)-start)/1000}"
  return answer

end Sinter.Jit.Decision
