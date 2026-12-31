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
  | "Nat.succ" | "System.Platform.getNumBits" | "UInt16.toNat" | "UInt64.toNat"
  | "UInt64.ofNat" | "USize.toNat" | "USize.ofNat" | "Nat.toUSize"
  | "USize.neg" | "USize.complement" => some 1
  | "String.Internal.append"
  | "USize.add" | "USize.sub" | "USize.mul" | "USize.div" | "USize.mod"
  | "USize.land" | "USize.lor" | "USize.xor" | "USize.shiftLeft" | "USize.shiftRight"
  | "USize.decEq" | "USize.decLt" | "USize.decLe"
  | "UInt16.decEq" | "UInt64.shiftRight" | "UInt64.shiftLeft"
  | "List.length" | "List.getLast?" | "Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.div" | "Nat.mod"
  | "Nat.pow" | "Nat.gcd" | "Nat.beq" | "Nat.ble" | "Nat.land" | "Nat.lor"
  | "Nat.xor" | "Nat.shiftLeft" | "Nat.shiftRight" => some 2
  | "List.get" | "List.drop" | "List.filter" | "Quot.mk" => some 3
  | "List.elem" => some 4
  | "List.foldl" => some 5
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
  let widths := old.widths || more.any (fun r =>
    r.name.startsWith "USize." || r.name == "Nat.toUSize") ||
    (Cert.ConePure.refs body).contains bits || delta.any fun d =>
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
  width : Option Nat
  globals : Cells := #[]
  shared : Cells := #[]

-- Keep the large declaration array immutable when capturing the prefix
-- of earlier, query-local cells for a new suspended computation.
private def Context.cell? (c : Context) (i : Nat) : Option Cell :=
  if h : i < c.globals.size then some c.globals[i] else c.shared[i-c.globals.size]?

private def Context.find (c : Context) (n : KName) : Option Row := do
  c.lib.rows[(← c.lib.symbols.find? n).toNat]?

private def Context.ctor (c : Context) (name : KName) (params arity : Nat) : Option Row := do
  let r ← c.find name
  guard (r.kind == 1 && r.params == params && r.arity == arity)
  return r

-- Keep machine words in their kernel representation so the same value
-- can flow into ordinary projections and recursors as well as primitives.
private def wordBuilder (c : Context) (name : String) (bits : Nat) : Option (Nat → Value) := do
  let word ← c.ctor (.mkStr2 name "ofBitVec") 0 1
  let bv ← c.ctor (.mkStr2 "BitVec" "ofFin") 1 2
  let fin ← c.ctor (.mkStr2 "Fin" "mk") 1 3
  let width := Thunk.pure (Value.nat bits)
  let bound := Thunk.pure (Value.nat (2^bits))
  return fun n =>
    let f := Thunk.pure (Value.head fin #[bound,Thunk.pure (.nat n),Thunk.pure .erased])
    let v := Thunk.pure (Value.head bv #[width,f])
    .head word #[v]

private def word? (name : String) (limit : Nat) (x : Cell) : Option Nat := do
  let .head w #[v] := read x | none
  let .head b #[_,f] := read v | none
  let .head r #[_,n,_] := read f | none
  guard (w.kind == 1 && w.name == name && b.kind == 1 && b.name == "BitVec.ofFin" &&
    r.kind == 1 && r.name == "Fin.mk")
  let n ← num? n
  guard (n < limit)
  return n

private def asU64 (x : Cell) : Option UInt64 := do
  return (← word? "UInt64.ofBitVec" (2^64) x).toUInt64

/-- Expose the ordinary constructor spine of a kernel string literal.
Its data is a list of UTF-8 bytes. Keep the width and bound arguments
of BitVec and Fin, erasing only types and proofs. In particular the
ordinary recursor rules still decide equality, including mixed operands
where one side was computed. -/
private def stringValue (c : Context) (s : String) : Option Value := do
  let str ← c.ctor (.mkStr2 "String" "ofByteArray") 0 2
  let ba ← c.ctor (.mkStr2 "ByteArray" "mk") 0 1
  let arr ← c.ctor (.mkStr2 "Array" "mk") 1 2
  let nil ← c.ctor (.mkStr2 "List" "nil") 1 1
  let cons ← c.ctor (.mkStr2 "List" "cons") 1 3
  let u8 ← wordBuilder c "UInt8" 8
  let z := Thunk.pure Value.erased
  let bytes := s.toUTF8.data.foldr (init := Thunk.pure (Value.head nil #[z])) fun b tail =>
    Thunk.pure (Value.head cons #[z,Thunk.pure (u8 b.toNat),tail])
  let data := Thunk.pure (Value.head arr #[z,bytes])
  return .head str #[Thunk.pure (.head ba #[data]),z]

private def string? (s : Cell) : Option String := do
  let .head str #[b,_] := read s | none
  let .head ba #[a] := read b | none
  let .head arr #[_,xs] := read a | none
  guard (str.kind == 1 && ba.kind == 1 && arr.kind == 1 &&
    str.name == "String.ofByteArray" && ba.name == "ByteArray.mk" && arr.name == "Array.mk")
  let mut bytes := ByteArray.empty
  let mut rest := xs
  for _ in [:16777216] do
    let .head r args := read rest | none
    guard (r.kind == 1)
    if r.name == "List.nil" && args.size == 1 then return ← String.fromUTF8? bytes
    guard (r.name == "List.cons" && args.size == 3)
    bytes := bytes.push (← word? "UInt8.ofBitVec" 256 args[1]!).toUInt8
    rest := args[2]!
  none

-- Keep the two platform interpretations independent, including overflow,
-- zero divisors and shift counts at or above the word width.
private def usize (c : Context) (op : String) (xs : Cells) : Option Value := do
  let w ← c.width
  let bound := 2^w
  let make ← wordBuilder c "USize" w
  let wrap := fun n : Nat => make (n % bound)
  if op == "USize.ofNat" || op == "Nat.toUSize" then return wrap (← num? xs[0]!)
  let x ← word? "USize.ofBitVec" bound xs[0]!
  if op == "USize.toNat" then return .nat x
  if op == "USize.neg" then return wrap (bound - x)
  if op == "USize.complement" then return make (bound - 1 - x)
  let y ← word? "USize.ofBitVec" bound (← xs[1]?)
  match op with
  | "USize.add" => return wrap (x + y)
  | "USize.sub" => return wrap (x + bound - y)
  | "USize.mul" => return wrap (x * y)
  | "USize.div" => return make (x / y)
  | "USize.mod" => return make (x % y)
  | "USize.land" => return make (x &&& y)
  | "USize.lor" => return make (x ||| y)
  | "USize.xor" => return make (x ^^^ y)
  | "USize.shiftLeft" => return wrap (x <<< (y % w))
  | "USize.shiftRight" => return make (x >>> (y % w))
  | "USize.decEq" | "USize.decLt" | "USize.decLe" =>
    let intro ← c.ctor (.mkStr2 "Decidable" "intro") 1 3
    let z := Thunk.pure Value.erased
    let t : Test := ⟨op != "USize.decEq", if op == "USize.decLt" then x+1 else x, y⟩
    return .head intro #[z,Thunk.pure (.test t),z]
  | _ => none

private abbrev Apply := Value → Cells → Value
private abbrev Eval := Term → Cells → Value

private def truth? (v : Value) : Option Bool := do
  match expose 65536 v with
  | .test t => return t.eval
  | .head r #[] =>
    guard (r.kind == 1 && r.arity == 0)
    if r.name == "Bool.true" then return true
    guard (r.name == "Bool.false")
    return false
  | _ => none

-- Interpret the list spines directly. Keep elements, the accumulator and
-- the tail of a filter lazy, and use the supplied comparator, even for
-- machine words. List.elem compares the needle on the left.
private def filterList (apply : Apply) (pred : Cell) : Nat → Cell → Value
  | 0, _ => .refused
  | k+1, xs => Id.run do
    let .head r args := read xs | return .refused
    if r.name == "List.nil" then return .head r args
    unless r.name == "List.cons" && args.size == 3 do return .refused
    let some keep := truth? (apply pred.get #[args[1]!]) | return .refused
    let tail := args[2]!
    if !keep then return filterList apply pred k tail
    return .head r #[args[0]!,args[1]!,Thunk.mk fun _ => filterList apply pred k tail]

private def scanList (c : Context) (apply : Apply) (op : String) (args : Cells) : Option Value := do
  let elem := op == "List.elem"
  let fold := op == "List.foldl"
  let mut xs := args.back!
  let mut acc := if fold then args[3]! else args[0]!
  let mut empty := true
  for _ in [:16777216] do
    let .head r vs := read xs | none
    if r.name == "List.nil" then
      if elem then return .head (← c.ctor (.mkStr2 "Bool" "false") 0 0) #[]
      if fold then return acc.get
      if empty then return .head (← c.ctor (.mkStr2 "Option" "none") 1 1) #[args[0]!]
      return .head (← c.ctor (.mkStr2 "Option" "some") 1 2) #[args[0]!,acc]
    guard (r.name == "List.cons" && vs.size == 3)
    let x := vs[1]!
    if elem then
      let cmp ← field? (read args[1]!) 0
      let v := apply cmp.get #[args[2]!,x]
      if ← truth? v then return v
    else if fold then
      let prev := acc
      acc := Thunk.mk fun _ => apply args[2]!.get #[prev,x]
    else
      acc := x
      empty := false
    xs := vs[2]!
  none

private def prim (c : Context) (apply : Apply) (op : String) (xs : Cells) : Option Value := do
  if op.startsWith "USize." || op == "Nat.toUSize" then return ← usize c op xs
  match op with
  | "String.Internal.append" =>
    stringValue c (String.append (← string? xs[0]!) (← string? xs[1]!))
  | "Nat.succ" => return .nat ((← num? xs[0]!) + 1)
  | "UInt16.toNat" => return .nat (← word? "UInt16.ofBitVec" 65536 xs[0]!)
  | "UInt16.decEq" =>
    let x ← word? "UInt16.ofBitVec" 65536 xs[0]!
    let y ← word? "UInt16.ofBitVec" 65536 xs[1]!
    let intro ← c.ctor (.mkStr2 "Decidable" "intro") 1 3
    let z := Thunk.pure Value.erased
    return .head intro #[z,Thunk.pure (.test ⟨false,x,y⟩),z]
  | "UInt64.toNat" => return .nat (← asU64 xs[0]!).toNat
  | "UInt64.ofNat" =>
    return (← wordBuilder c "UInt64" 64) (← num? xs[0]!).toUInt64.toNat
  | "UInt64.shiftRight" | "UInt64.shiftLeft" =>
    let x ← asU64 xs[0]!
    let y ← asU64 xs[1]!
    return (← wordBuilder c "UInt64" 64) (if op == "UInt64.shiftRight" then x >>> y else x <<< y).toNat
  | "Quot.mk" => return xs[2]!.get
  | "Quot.lift" => return apply xs[3]!.get #[xs[5]!]
  | "List.get" | "List.drop" | "List.length" => listPrim op xs
  | "List.filter" => return filterList apply xs[1]! 16777216 xs[2]!
  | "List.elem" | "List.foldl" | "List.getLast?" => scanList c apply op xs
  | "System.Platform.getNumBits" =>
    let width ← c.width
    let r ← c.ctor (.mkStr2 "Subtype" "mk") 2 4
    let z := Thunk.pure Value.erased
    return .head r #[z,z,Thunk.pure (.nat width),z]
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

-- Exercise the real constructor layouts, including the erased proof
-- fields and both interpretations of an overflowing machine word.
private def primitiveTest (bits : Nat) : Option (Nat × String) := do
  let mut symbols : InternTable := {}
  let mut rows := #[]
  for (ty,ctor,params,arity) in [("Fin","mk",1,3),("BitVec","ofFin",1,2),
      ("USize","ofBitVec",0,1),("UInt8","ofBitVec",0,1),("List","nil",1,1),
      ("List","cons",1,3),("Array","mk",1,2),("ByteArray","mk",0,1),("String","ofByteArray",0,2)] do
    let n := KName.mkStr2 ty ctor
    let (id,t) := symbols.intern n
    symbols := t
    rows := rows.push ({id := id.toNat, name := n.toString, kind := 1, params, arity} : Row)
  let c : Context := {lib := {symbols,rows},width := some bits}
  let call := prim c (fun _ _ => .refused)
  let make ← wordBuilder c "USize" bits
  let sum ← call "USize.add" #[Thunk.pure (make (2^32-1)),Thunk.pure (make 1)]
  let .nat n ← call "USize.toNat" #[Thunk.pure sum] | none
  let a ← stringValue c "λ\x00"
  let b ← stringValue c "界"
  let s ← call "String.Internal.append" #[Thunk.pure a,Thunk.pure b]
  return (n,← string? (Thunk.pure s))

#guard primitiveTest 32 == some (0,"λ\x00界")
#guard primitiveTest 64 == some (4294967296,"λ\x00界")

private def enter (c : Context) (eval : Eval) (apply : Apply) (v : Value) (xs : Cells) :
    Value := Id.run do
  if xs.isEmpty then return v
  match expose 65536 v with
  | .lam ar body env =>
    if xs.size == ar then return eval body (if env.isEmpty then xs else env ++ xs)
    if xs.size < ar then return .lam (ar-xs.size) body (env ++ xs)
    return apply (eval body (env ++ xs.extract 0 ar)) (xs.extract ar xs.size)
  | .head r saved =>
    if saved.size ≥ r.arity then return .refused
    let all := if saved.isEmpty then xs else saved ++ xs
    if all.size < r.arity then return .head r all
    let args := if all.size == r.arity then all else all.extract 0 r.arity
    let result := match r.kind with
      | 1 => some (Value.head r args)
      | 2 => iota c eval apply r args
      | 3 => prim c apply r.name args
      | _ => none
    if all.size == r.arity then return result.getD .refused
    return apply (result.getD .refused) (all.extract r.arity all.size)
  | _ => return .refused

private def global (eval : Eval) (r : Row) : Value :=
  if r.name == "Nat.zero" then .nat 0
  else if r.kind == 0 || r.kind == 4 then eval r.body #[]
  else if r.kind == 3 && r.arity == 0 then .refused
  else .head r #[]

-- Forward existing cells unchanged. A chain of applications passing the
-- same variable should not retain a chain of environments to read it.
private def delay (c : Context) (eval : Eval) (env : Cells) (x : Term) : Cell :=
  match x with
  | .bound i => if i < env.size then env[env.size-1-i]! else Thunk.pure .refused
  | .erased => Thunk.pure .erased
  | .lit n => Thunk.pure (.nat n)
  | .global i => match c.cell? i with
    | some cell => cell
    | none => Thunk.mk fun _ => eval x #[]
  | _ => Thunk.mk fun _ => eval x env

private def reduce (c : Context) (eval : Eval) (apply : Apply) (e : Term) (env : Cells) :
    Value := Id.run do
  match e with
  | .erased => return .erased
  | .str s => return (stringValue c s).getD .refused
  | .bound i => return if i < env.size then env[env.size-1-i]!.get else .refused
  | .lit n => return .nat n
  | .global i =>
    if let some cell := c.cell? i then return cell.get
    let some row := c.lib.rows[i]? | return .refused
    return global eval row
  | .proj i x =>
    let some slot := field? (expose 65536 (eval x env)) i | return .refused
    return slot.get
  | .lam ar body => return .lam ar body env
  | .bind x b => return eval b (env.push (delay c eval env x))
  | .app fn args =>
    let delayed := args.map (delay c eval env)
    return apply (eval fn env) delayed

mutual
private def evalAt (c : Context) : Nat → Eval
  | 0 => fun _ _ => .refused
  | k+1 => fun e env => reduce c (evalAt c k) (applyAt c k) e env

private def applyAt (c : Context) : Nat → Apply
  | 0 => fun _ _ => .refused
  | k+1 => fun v xs => enter c (evalAt c k) (applyAt c k) v xs
end

/-- A quoted goal may inline the same closed computation inside a
loop body. Give closed applications query-local slots after the last
declaration. A slot can reference only earlier slots. Any reference
to a binder prevents lifting, including under a lambda. -/
private structure Sharing where
  indices : Std.HashMap Term Nat := {}
  terms : Array Term := #[]

private def share (base : Nat) : Nat → Term → StateM Sharing (Term × Bool)
  | 0, t => pure (t,false)
  | k+1, t => do
    match t with
    | .bound _ => return (t,false)
    | .lam ar body => return (.lam ar (← share base k body).1,false)
    | .bind v body => return (.bind (← share base k v).1 (← share base k body).1,false)
    | .proj i x =>
      let (x,closed) ← share base k x
      return (.proj i x,closed)
    | .app fn args =>
      let (fn,ok) ← share base k fn
      let xs ← args.mapM (share base k)
      let app := Term.app fn (xs.map Prod.fst)
      unless ok && xs.all Prod.snd do return (app,false)
      let s ← get
      if let some i := s.indices[app]? then return (.global i,true)
      if s.terms.size ≥ 1024 then return (app,false)
      let i := base + s.terms.size
      set (Sharing.mk (s.indices.insert app i) (s.terms.push app))
      return (.global i,true)
    | _ => return (t,true)

private def residual (lib : Library) (root : Term) (width : Option Nat) : Value := Id.run do
  let c : Context := {lib,width}
  let globals := lib.rows.map fun r => Thunk.mk fun _ => global (evalAt c 65536) r
  let ((root,_),plan) := share lib.rows.size 4096 root |>.run {}
  let mut shared := #[]
  for term in plan.terms do
    let ctx := {c with globals,shared}
    shared := shared.push (Thunk.mk fun _ => evalAt ctx 65536 term #[])
  return evalAt {c with globals,shared} 65536 root #[]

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

-- Zero is a checked refusal, disjoint from both Boolean tags and all
-- continuation indices. Do not send an empty function to the WF checker
-- when reduction reaches an unsupported operand.
private def procedure (i : Nat) (v : Value) : SinterFunc :=
  match v with
  | .test t => emitTest t none
  | .branch t _ _ =>
    if i < frontier then emitTest t (some (2*i+1,2*i+2)) else result (i+4)
  | .head r #[] =>
    if r.kind != 1 || r.arity != 0 then result 0
    else if r.name == "Bool.true" then result 3
    else if r.name == "Bool.false" then result 1
    else result 0
  | _ => result 0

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
arm, refused operation or invalid tag declines just this query. -/
private def execute (lib : Library) (root : Term) (width : Option Nat) : IO (Option Bool × Nat) := do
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
    if tag == 0 then return (none,count)
    if tag == 1 || tag == 3 then return (some (tag == 3),count)
    unless tag.toNat ≥ frontier + 4 do throw (IO.userError "invalid continuation")
    let some cont := cells[tag.toNat-4]? | throw (IO.userError "missing continuation")
    next := cont
  throw (IO.userError "decision depth")

-- A dormant reference to getNumBits need not duplicate the entire
-- computation. First leave the primitive unavailable. Only a completed,
-- replayed decision can succeed without it. If reduction gets stuck,
-- require independent successful answers at both supported widths.
private def decideWidths (lib : Library) (root : Term) (trace : Bool) : IO (Bool × Nat) := do
  let (answer,n) ← execute lib root none
  if let some bit := answer then return (bit,n)
  let unsupported := IO.userError "unsupported decision operand"
  unless lib.widths do throw unsupported
  let (some x,j) ← execute lib root (some 64) | throw unsupported
  let (some y,k) ← execute lib root (some 32) | throw unsupported
  unless x == y do
    if trace then IO.eprintln "sinter: width-dependent result"
    throw (IO.userError "word size disagreement")
  return (x,n+j+k)

def run (lib : Library) (root : Term) (trace : Bool) : IO Bool := do
  let start ← IO.monoNanosNow
  let (answer,count) ← try decideWidths lib root trace catch ex =>
    if trace then IO.eprintln s!"sinter: graph trap {ex}"
    throw ex
  if trace then
    IO.eprintln s!"sinter: graph compiled={count} rows={lib.rows.size} bits={lib.widths.toNat} jit_us={((← IO.monoNanosNow)-start)/1000}"
  return answer

end Sinter.Jit.Decision
