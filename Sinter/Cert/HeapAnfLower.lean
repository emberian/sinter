/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.HeapInjection

set_option autoImplicit false
namespace Sinter.Cert.UpfrontGeneralAnfSim
open Sinter.Perceus Sinter.Perceus.CheckPerceusSim Sinter.Ir Sinter.Ir.Slab

/-!
Structural lowering for the scanned constructor ABI. User functions retain
their indices. A private last function performs the recursive part of drop.
No allocator, native symbols or source evaluator are required. This pass
targets the tagged ABI, so transferring a scalar through a field, call,
join or return requires a 63-bit payload. Local arithmetic uses full words.
The representation limit is observable even for checked ANF (HeapAnfLimits).
-/

namespace Emit
open LowerM

abbrev M := ExceptT String LowerM

/-- Keep the raw result of a primitive until an actual ABI boundary. -/
inductive Value where
  | tagged (r : VReg)
  | raw (r : VReg)

structure Block where
  id : UInt16
  regs : List VReg
  tok : VReg
  off : UInt16
  count : UInt8

structure Names where
  owned : List (AnfVar × Value) := []
  borrowed : List (AnfVar × Value) := []
  tokens : List (AnfVar × VReg) := []
  joins : List (Nat × Block) := []

def reserve (n : Nat := 0) : M Block := do
  if n ≥ 256 then throw "block arity exceeds UInt8"
  let (i,rs,t,o,k) ← allocBlockHeader (List.replicate n 0)
  return ⟨i,rs,t,o,k⟩

def enter (b : Block) : M Unit :=
  liftM (startAllocatedBlock b.id [] b.regs b.tok b.off b.count)

def close (term : SinterSlot) : M Unit := do
  let s ← get
  if s.slots.size - s.curStart ≥ 2048 then throw "block exceeds observation interval"
  sealAllocatedBlock term

def jump (b : Block) (rs : List VReg := []) : M Unit := do
  if rs.length != b.regs.length then throw "jump arity mismatch"
  let (off,n) ← pushArgRegs rs
  if b.id ≤ (← get).curBlk then emitObs
  close (.br b.id off n (← get).liveTok)

def branch (cond : VReg) (yes no : Block) : M Unit := do
  let fromBlock := (← get).curBlk
  if yes.id ≤ fromBlock || no.id ≤ fromBlock then emitObs
  close (.brCond cond yes.id 0 0 no.id 0 0 (← get).liveTok)

def splitLongBlock : M Unit := do
  let s ← get
  if s.slots.size - s.curStart > 960 then
    let b ← reserve
    jump b
    enter b
    emitObs

def imm (op : AluOp) (x : VReg) (n : UInt32) : M VReg := do
  let r ← freshVReg
  emitSlot (.aluImm op r x n)
  return r

def alu (op : AluOp) (x y : VReg) : M VReg := do
  let r ← freshVReg
  emitSlot (.alu op r x y)
  return r

def cmp (cc : CmpCond) (x y : VReg) (low := false) : M VReg := do
  let r ← freshVReg
  emitSlot (.cmp cc low r x y)
  return r

def Value.encode : Value → M VReg
  | .tagged r => pure r
  | .raw r => liftM (emitTag r)

def Value.payload : Value → M VReg
  | .tagged r => imm .lshr64 r 1
  | .raw r => pure r

def Names.peek (e : Names) : AnfAtom → M Value
  | .scalar n => do return .raw (← emitConst n)
  | .var x => do
    let some v := e.owned.lookup x <|> e.borrowed.lookup x | throw "unbound variable"
    return v

def Names.consume (e : Names) : AnfAtom → M (Value × Names)
  | .scalar n => do return (.raw (← emitConst n),e)
  | .var x => do
    let some (v,tail) := RcEnv.removeFirst x e.owned | throw "missing owned binding"
    return (v,{ e with owned := tail })

def Names.token (e : Names) (x : AnfVar) : M (VReg × Names) := do
  let some (r,tail) := RcEnv.removeFirst x e.tokens | throw "missing reuse token"
  return (r,{ e with tokens := tail })

def Names.bind (e : Names) (x : Nat) (v : Value) (borrow := false) : Names :=
  if borrow then { e with borrowed := (x,v) :: e.borrowed }
  else { e with owned := (x,v) :: e.owned }

def Names.bindFields (e : Names) (xs : List Nat) (rs : List VReg) (borrow := false) :=
  (xs.zip rs).foldl (fun s p => s.bind p.1 (.tagged p.2) borrow) e

def actuals (e : Names) : List AnfAtom → List BorrowMode → M (List VReg × Names)
  | [], [] => pure ([],e)
  | x :: xs, m :: ms => do
    let (v,e') ← match m with
      | .owned => e.consume x
      | .borrowed => do pure (← e.peek x,e)
    let r ← v.encode
    let (rs,e'') ← actuals e' xs ms
    return (r :: rs,e'')
  | _, _ => throw "call arity mismatch"

def transfer (e : Names) (xs : List AnfAtom) :=
  actuals e xs (List.replicate xs.length .owned)

def callee (e : Names) (f : Nat) (args : List AnfAtom) : M (List VReg × Names) := do
  let some d := (← get).decls[f]? | throw "unknown callee"
  if d.params.length ≥ 256 then throw "callee arity exceeds UInt8"
  actuals e args (d.params.map Prod.snd)

def readFields (r : VReg) (n : Nat) : M (List VReg) := do
  if n ≥ 256 then throw "scanned field count exceeds UInt8"
  (List.range n).mapM fun i => liftM (emitHeapLoad r (8*(i+1)).toUInt32)

def duplicate (v : Value) : M Unit := do
  let .tagged r := v | return
  let box ← reserve
  let done ← reserve
  branch (← imm .and64 r 1) done box
  enter box
  let hdr ← emitHeapLoad r 0
  emitHeapStore r (← imm .add64 hdr 1) 0
  jump done
  enter done

/-- Consume the parent first, then increment every extracted field on the
shared edge. Only the unique edge passes a nonzero ticket to the join. -/
def detach (e : Names) (dst x n : Nat) (xs : List Nat) : M Names := do
  if xs.length != n then throw "reset arity mismatch"
  let (v,rest) ← e.consume (.var x)
  let p ← v.encode
  let rs ← readFields p n
  let hdr ← emitHeapLoad p 0
  let one ← emitConst 1
  let unique ← reserve
  let shared ← reserve
  let done ← reserve 1
  branch (← cmp .eq hdr one true) unique shared
  enter unique
  emitHeapStore p (← emitConst (header 0 0 n)) 0
  jump done [p]
  enter shared
  emitHeapStore p (← imm .sub64 hdr 1) 0
  rs.forM fun r => duplicate (.tagged r)
  jump done [← emitConst 0]
  enter done
  let [ticket] := done.regs | throw "missing ticket register"
  return { rest.bindFields xs rs with tokens := (dst,ticket) :: rest.tokens }

def bump (n : Nat) : M VReg := do
  let zero ← emitConst 0
  let p ← emitHeapLoad zero 0
  emitHeapStore zero (← imm .add64 p (8*(n+1)).toUInt32) 0
  return p

/-- A null ticket and a mismatched shell both require fresh storage.
A discarded shell has no footprint in the bump-only allocator. -/
def acquire (n : Nat) : Option VReg → M VReg
  | none => bump n
  | some p => do
    let inspect ← reserve
    let slow ← reserve
    let hit ← reserve
    let done ← reserve 1
    branch p inspect slow
    enter inspect
    let hdr ← emitHeapLoad p 0
    branch (← cmp .eq hdr (← emitConst (header 0 0 n))) hit slow
    enter hit
    jump done [p]
    enter slow
    jump done [← bump n]
    enter done
    let [r] := done.regs | throw "missing allocation register"
    return r

def box (e : Names) (tag : UInt16) (xs : List AnfAtom) (ticket : Option VReg) :
    M (Value × Names) := do
  if xs.length ≥ 256 then throw "scanned field count exceeds UInt8"
  let (rs,rest) ← transfer e xs
  splitLongBlock
  let p ← acquire xs.length ticket
  emitHeapStore p (← emitConst (header 1 tag xs.length)) 0
  rs.zipIdx.forM fun (r,i) => emitHeapStore p r (8*(i+1)).toUInt32
  return (.tagged p,rest)

/-- The index of the one auxiliary procedure follows all source functions. -/
def dropIndex : M UInt16 := do return (← get).decls.length.toUInt16

def release (v : Value) : M Unit := do
  let .tagged p := v | return
  let inspect ← reserve
  let unique ← reserve
  let shared ← reserve
  let done ← reserve
  branch (← imm .and64 p 1) done inspect
  enter inspect
  let hdr ← emitHeapLoad p 0
  branch (← cmp .eq hdr (← emitConst 1) true) unique shared
  enter shared
  emitHeapStore p (← imm .sub64 hdr 1) 0
  jump done
  enter unique
  let count ← imm .and64 (← imm .lshr64 hdr 48) 255
  let _ ← emitCallSlot (← dropIndex) [p,count]
  jump done
  enter done

def dropFields (rs : List VReg) : M Unit := do
  let [p,count] := rs | throw "drop helper arity mismatch"
  let loop ← reserve 1
  let body ← reserve
  let done ← reserve
  let zero ← emitConst 0
  jump loop [zero]
  enter loop
  emitObs
  let [i] := loop.regs | throw "missing loop register"
  branch (← cmp .ult i count) body done
  enter body
  let q ← alu .add64 p (← imm .shl64 i 3)
  let child ← emitHeapLoad q 8
  release (.tagged child)
  jump loop [← imm .add64 i 1]
  enter done
  close (.ret .i64 zero (← get).liveTok)

def rhs (e : Names) : AnfRhs → M (Value × Names)
  | .atom a => e.consume a
  | .prim op a b => do
    let x ← (← e.peek a).payload
    let y ← (← e.peek b).payload
    return (.raw (← emitRawPrim op x y),e)
  | .ctorBox tag fs => box e tag fs none
  | .reuseCtor tok tag fs => do
    let (p,rest) ← e.token tok
    box rest tag fs (some p)
  | .projField x i => do
    if i ≥ 255 then throw "projection offset outside scanned layout"
    let p ← (← e.peek (.var x)).encode
    return (.tagged (← emitHeapLoad p (8*(i+1)).toUInt32),e)
  | .directCall f args => do
    let (rs,rest) ← callee e f args
    return (.tagged (← emitCallSlot f.toUInt16 rs),rest)
  | .mkPap .. | .applyN .. => throw "closure requires a closure layout"
  | .runtimeCall .. => throw "effect requires a runtime"
  | _ => throw "array requires a dynamic layout"

/-- Track referenced join blocks and the need for recursive drop while
emitting code, so no traversal over the emitted slots is needed. -/
structure Uses where
  blocks : List UInt16 := []
  drops : Bool := false

def Uses.merge (x y : Uses) : Uses :=
  ⟨x.blocks ++ y.blocks, x.drops || y.drops⟩

mutual
def exp (e : Names) : AnfExp → M Uses
  | .ret a => do
    let (v,_) ← e.consume a
    let r ← v.encode
    close (.ret .i64 r (← get).liveTok)
    return {}
  | .letVal dst r b => do
    let (v,rest) ← rhs e r
    splitLongBlock
    let borrow := match r with | .projField .. => true | _ => false
    exp (rest.bind dst v borrow) b
  | .dup x b => do
    let v ← e.peek (.var x)
    duplicate v
    exp (e.bind x v) b
  | .drop x b => do
    let (v,rest) ← e.consume (.var x)
    release v
    let used ← exp rest b
    return match v with
      | .raw _ => used
      | .tagged _ => { used with drops := true }
  | .dropReuse r b => do
    let (_,rest) ← e.token r
    exp rest b
  | .reset r x n xs b => do
    let rest ← detach e r x n xs
    exp rest b
  | .ifScalar a t f => do
    let cond ← (← e.peek a).payload
    let yes ← reserve
    let no ← reserve
    branch cond yes no
    enter yes
    let left ← exp e t
    enter no
    return left.merge (← exp e f)
  | .cases x as d => do
    let p ← (← e.peek (.var x)).encode
    let sc ← imm .and64 p 1
    let uses ← arms e p sc as
    match d with
    | none => close (.trap 1); return uses
    | some b => return uses.merge (← exp e b)
  | .jp id xs defn b => do
    let dest ← reserve xs.length
    let scope := { e with joins := (id,dest) :: e.joins }
    let used ← exp scope b
    enter dest
    if !used.blocks.contains dest.id then
      -- Unreachable joins have no dominating lexical environment.
      close (.trap 1)
      return used
    emitObs
    return used.merge (← exp (scope.bindFields xs dest.regs) defn)
  | .jmp id args => do
    let some dest := e.joins.lookup id | throw "unknown join"
    if args.length != dest.regs.length then throw "join arity mismatch"
    let (rs,_) ← transfer e args
    jump dest rs
    return { blocks := [dest.id] }
  | .tailCall f args => do
    let (rs,_) ← callee e f args
    let (off,n) ← pushArgRegs rs
    close (.tailCall f.toUInt16 off n (← get).liveTok)
    return {}

/-- Match in source order. The count participates in the comparison.
A scalar scrutinee never reaches a header load. Leave the miss block open. -/
def arms (e : Names) (p sc : VReg) : List AnfAlt → M Uses
  | [] => pure {}
  | .mk tag scalar xs body :: tail => do
    if xs.length ≥ 256 then throw "case width exceeds UInt8"
    if scalar && !xs.isEmpty then throw "scalar alternative has fields"
    let yes ← reserve
    let next ← reserve
    if scalar then
      branch (← cmp .eq p (← emitConst (tagScalar tag.toUInt64))) yes next
    else
      let check ← reserve
      branch sc next check
      enter check
      let bits ← imm .lshr64 (← emitHeapLoad p 0) 32
      let key ← emitConst (header 0 tag xs.length >>> 32)
      branch (← cmp .eq bits key) yes next
    enter yes
    let rs ← readFields p xs.length
    let used ← exp (e.bindFields xs rs true) body
    enter next
    return used.merge (← arms e p sc tail)
end

def assemble (ds : List AnfFunDecl) (name : String) (arity : Nat)
    (body : List VReg → M Uses) : Except String (SinterFunc × Bool) := do
  let emit : M Uses := do
    let start ← reserve arity
    enter start
    body start.regs
  let (res,s) := emit.run.run { decls := ds }
  let used ← res
  if s.regTypes.size ≥ 65536 || s.blocks.size ≥ 65536 || s.argWords.size ≥ 65536 ||
      s.slots.size ≥ 2^32 then throw "SSA index exceeds wire width"
  return (SinterFunc.ofSlots name arity.toUInt8 .i64 s.regTypes s.blocks s.slots (s.args id),used.drops)

def procedure (ds : List AnfFunDecl) (d : AnfFunDecl) : Except String (SinterFunc × Bool) :=
  assemble ds d.name d.params.length fun rs =>
    let e := (d.params.zip rs).foldr (fun ((x,mode),r) env =>
      env.bind x (.tagged r) (mode == .borrowed)) ({} : Names)
    exp e d.body

end Emit

/-- Candidate lowering for the single tagged word interface. Failures
report missing bindings, layout and effect requirements or wire limits.
The pass emits code directly and never calls a translation validator.
See HeapAnfLimits for the obstruction to unrestricted correctness. -/
def lowerVerifiedHeapAnf (m : AnfModule) : Except String SinterModule := do
  let some main := m.funcs[m.entryFunc]? | throw "missing entry function"
  let wrapper := !(formal main.params).borrowed.isEmpty
  let entry := if wrapper then m.funcs.length else m.entryFunc
  let ds := if wrapper then m.funcs ++
    [{ name := "owned_entry", params := transferred main.params,
       body := entryBody m.entryFunc main }] else m.funcs
  if ds.length ≥ 65536 then throw "function index exceeds UInt16"
  let pairs ← ds.mapM (Emit.procedure ds)
  let funcs := (pairs.map Prod.fst).toArray
  let funcs ← if pairs.any Prod.snd then do
    let (helper,_) ← Emit.assemble ds "drop_children" 2 fun rs => do
      Emit.dropFields rs
      return {}
    pure (funcs.push helper)
  else pure funcs
  return { funcs, entryFunc := entry.toUInt16 }

end Sinter.Cert.UpfrontGeneralAnfSim
