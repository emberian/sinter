/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.MegaGhidra.AlgebraicCleanAndRepIso

set_option autoImplicit false
namespace Sinter.MegaGhidra
open Ir Core

private def reg (isa : ISA) (r : VReg) : String :=
  if r ≥ 31 then s!"tmp{r-31}" else
  match isa with
  | .sbpf => if r == 10 then "framePtr" else s!"r{r}"
  | .arm64 => s!"x{r}"
  | .x64 => (["rax","rcx","rdx","rbx","rsp","rbp","rsi","rdi"][r.toNat]?).getD s!"r{r}"

private def field : UInt32 → Option String
  | 0 => some "reserveX" | 8 => some "reserveY"
  | 16 => some "feeBps" | 24 => some "amountIn" | _ => none

private def memory (op : SinterSlot) :=
  match op with | .sliceLoad .. | .sliceStore .. => true | _ => false

/-- Restrict the specialization to a read-only, invariant base. No
inference across stores, integer uses of the pointer, or unknown offsets. -/
private def poolShape (ops : List SinterSlot) (bs : Array Code) : Bool :=
  let reads := ops.filterMap fun op => match op with
    | .sliceLoad .w64 true _ 0 1 _ k => field k
    | _ => none
  reads.eraseDups.length == 4 && bs.all (fun b => match b.flow with
    | .test 1 .. => false | _ => true) && ops.all (fun op => match op with
      | .sliceLoad .w64 true d 0 1 _ k => d != 1 && (field k).isSome
      | .sliceLoad .. | .sliceStore .. => false
      | _ => match instruction op with
        | .step (.set a) => a.dst != 1 && !a.expr.reads.contains 1
        | _ => false)

private def comparison (cc : CmpCond) (small : Bool) (x y : String) :=
  let a := if small then x ++ ".toUInt32" else x
  let b := if small then y ++ ".toUInt32" else y
  let sa := a ++ (if small then ".toInt32" else ".toInt64")
  let sb := b ++ (if small then ".toInt32" else ".toInt64")
  match cc with
  | .eq => s!"{a} == {b}" | .ne => s!"{a} != {b}"
  | .ult => s!"{a} < {b}" | .ule => s!"{a} ≤ {b}"
  | .ugt => s!"{a} > {b}" | .uge => s!"{a} ≥ {b}"
  | .slt => s!"{sa} < {sb}" | .sle => s!"{sa} ≤ {sb}"
  | .sgt => s!"{sa} > {sb}" | .sge => s!"{sa} ≥ {sb}"

private def expr (a : AluOp) (x y : String) : Option String := do
  let narrow := a.code ≥ 9 && a.code ≤ 17
  let l := if narrow then x ++ ".toUInt32" else x
  let r := if narrow then y ++ ".toUInt32" else y
  let text ← match a with
    | .add64 | .add32 => some s!"{l} + {r}"
    | .sub64 | .sub32 => some s!"{l} - {r}"
    | .mul64 | .mul32 => some s!"{l} * {r}"
    | .udiv64 => some s!"{l} / {r}"
    | .urem64 => some s!"{l} % {r}"
    | .xor64 | .xor32 => some s!"{l} ^^^ {r}"
    | .and64 | .and32 => some s!"{l} &&& {r}"
    | .or64 | .or32 => some s!"{l} ||| {r}"
    | .shl64 | .shl32 => some s!"{l} <<< ({r} &&& {if narrow then 31 else 63})"
    | .lshr64 | .lshr32 => some s!"{l} >>> ({r} &&& {if narrow then 31 else 63})"
    | .ashr64 => some s!"UInt64.ofBitVec ({l}.toBitVec.sshiftRight ({r} &&& 63).toNat)"
    | .ashr32 => some s!"UInt32.ofBitVec ({l}.toBitVec.sshiftRight ({r} &&& 31).toNat)"
    | .zext32 => some s!"{l}.toUInt32.toUInt64"
    | _ => none
  return if narrow then s!"({text}).toUInt64" else text

private def useWidth (w : MemWidth) := s!".w{8*w.bytes}"

private def statement (name : VReg → String) (pool : Bool) (op : SinterSlot) :
    Option (Option String × String) := do
  let bind := fun (r : VReg) (v : String) => s!"let {name r} : UInt64 := {v}"
  let bin := fun (a : AluOp) (d x : VReg) (y : String) => do
    let v ← expr a (name x) y
    pure (if totalAlu a then none else some s!"{y} == 0", bind d v)
  match op with
  | .const64 _ d k => return (none,bind d (toString k))
  | .mov _ d x => return (none,bind d (name x))
  | .alu a d x y => bin a d x (name y)
  | .aluImm .add64 d x k =>
    if k.toInt32 < 0 then
      return (none,bind d s!"{name x} - {0 - ScopedAeGraph.sx k}")
    return (none,bind d s!"{name x} + {k}")
  | .aluImm a d x k => bin a d x s!"({ScopedAeGraph.sx k} : UInt64)"
  | .cmp cc small d x y =>
    return (none,bind d s!"if {comparison cc small (name x) (name y)} then 1 else 0")
  | .sliceLoad w _ d _ x _ k =>
    if pool then return (none,bind d ("pool." ++ (← field k)))
    return (none,bind d s!"mem.readMasked {useWidth w} true {name x} {k}")
  | .sliceStore w _ _ x v _ k =>
    return (none,s!"let mem := mem.writeMasked {useWidth w} {name x} {k} {name v}")
  | _ => none

private def registers (mask : Live) :=
  ((List.range 48).map Nat.toUInt16).filter fun r => mask &&& mark r != 0

private def params (names : List String) :=
  if names.isEmpty then "" else " (" ++ String.intercalate " " names ++ " : UInt64)"

private def body (indent : String) (name : VReg → String) (b : Code)
    (pool writes : Bool) (go : Nat → String) : Option String := do
  let mut pad := indent
  let mut src := ""
  for op in b.ops do
    if let .mov _ d x := op then
      if d == x then continue
    let (trap,line) ← statement name pool op
    if let some test := trap then
      src := src ++ pad ++ s!"if {test} then none else\n"
      pad := pad ++ "  "
    src := src ++ pad ++ line ++ "\n"
  let tail ← match b.flow with
    | .exit => some (if writes then s!"some ({name 0}, mem)" else s!"some {name 0}")
    | .jump j => some (go j)
    | .test c y n => some s!"if {name c} != 0 then {go y} else {go n}"
    | .next => none
  return src ++ pad ++ tail ++ "\n"

private def successors : Flow → List Nat
  | .test _ y n => [y,n]
  | .jump j => [j]
  | _ => []

private structure Binding where
  text : String
  literal : Option UInt64 := none
  condition : Option String := none
  zeroTest : Option (String × Bool) := none
  deriving Inhabited

private def constant (n : UInt64) : Binding := {text := s!"({n} : UInt64)",literal := some n}

/-- Follow straight lines and chains of guards with a common early
return. Bind names once so a later overwrite cannot capture an input.
More general joins use the shared local functions below. -/
private def guards (isa : ISA) (bs : Array Code) (pool : Bool) : Option String := do
  let mut env := (Array.range 48).map fun r => ({text := reg isa r.toUInt16} : Binding)
  let mut idx := 0
  let mut pad := "  "
  let mut src := ""
  let mut nonzero : List String := []
  let mut pc := 0
  let early := fun (j : Nat) => match bs[j]? with
    | some ⟨[],.exit⟩ => true
    | _ => false
  for _ in [:bs.size] do
    let b ← bs[pc]?
    for op in b.ops do
      let val := fun (r : VReg) => env[r.toNat]!
      let bin := fun a x (rhs : Binding) => do
        let term ← expr a (val x).text rhs.text
        let check := !(totalAlu a) && !rhs.literal.any (· != 0) && !nonzero.contains rhs.text
        pure (term,if check then some (rhs.text ++ " == 0") else none)
      match op with
      | .mov _ d x => env := env.set! d.toNat (val x)
      | .const64 _ d v => env := env.set! d.toNat (constant v)
      | .sliceLoad .w64 _ d _ _ _ k =>
        guard pool
        env := env.set! d.toNat {text := "pool." ++ (← field k)}
      | .cmp cc small d x y =>
        let cond := comparison cc small (val x).text (val y).text
        let zero := if !small && (cc == .eq || cc == .ne) && (val y).literal == some 0
          then some ((val x).text,cc == .eq) else none
        env := env.set! d.toNat {
          text := s!"(if {cond} then (1 : UInt64) else 0)"
          condition := some cond, zeroTest := zero}
      | _ =>
        let (d,term,test) ← match op with
          | .alu a d x y => do pure (d,← bin a x (val y))
          | .aluImm a d x k => do pure (d,← bin a x (constant (ScopedAeGraph.sx k)))
          | _ => none
        if let some cond := test then
          src := src ++ pad ++ s!"if {cond} then none else\n"
          pad := pad ++ "  "
        let localName := s!"v{idx}"
        idx := idx+1
        src := src ++ pad ++ s!"let {localName} : UInt64 := {term}\n"
        env := env.set! d.toNat {text := localName}
    let result := "some " ++ env[0]!.text
    match b.flow with
    | .exit => return src ++ pad ++ result ++ "\n"
    | .jump t => pc := t
    | .test c y n =>
      let v := env[c.toNat]!
      let cond := v.condition.getD (v.text ++ " != 0")
      guard (early y || early n)
      if let some (operand,eq) := v.zeroTest then
        if eq == early y then nonzero := operand :: nonzero
      let check := if early y then cond else s!"¬ ({cond})"
      src := src ++ pad ++ s!"if {check} then {result} else\n"
      pad := pad ++ "  "
      pc := if early y then n else y
    | .next => none
  none

/-- Shared forward destinations become local functions. A self edge
becomes a recursive function. Cross-block back edges use explicit state. -/
def prettyDecompileLean (g : Graph) : Option String := do
  let (live,bs) ← clean (← g.code)
  let ops := bs.toList.flatMap (·.ops)
  let pool := g.isa == .sbpf && poolShape ops bs
  let writes := ops.any fun op => match op with | .sliceStore .. => true | _ => false
  let mem := !pool && ops.any memory
  let name := reg g.isa
  let inputs := fun (i : Nat) =>
    (registers live[i]!).filter fun r => !(pool && r == 1)
  let args := fun i => params ((inputs i).map name)
  let passed := fun i => String.join ((inputs i).map fun r => " " ++ name r)
  let ids := List.range bs.size
  let calls := fun (i : Nat) => successors bs[i]!.flow
  let loop := ids.any fun i => (calls i).any (· ≤ i)
  let dispatch := ids.any fun i => (calls i).any (· < i)
  let ret := if writes then "Option (UInt64 × ArenaView)" else "Option UInt64"
  let memArg := if writes then " (mem : ArenaView)" else ""
  let memVal := if writes then " mem" else ""
  let mut src := if pool then
      "import Sinter.MegaGhidra.AlgebraicCleanAndRepIso\nopen Sinter.MegaGhidra\n\n"
    else if mem then "import Sinter.Ir.Sem\nopen Sinter.Ir\n\n" else ""
  src := src ++ "def recovered" ++ (if loop then " (fuel : Nat)" else "") ++
    (if pool then " (pool : PoolState)" else if mem then " (mem : ArenaView)" else "") ++
    args 0 ++ " : " ++ ret ++ " :=\n"
  if !loop && !mem then
    if let some plain := guards g.isa bs pool then return src ++ plain
  if dispatch then
    let regs := (registers (live.foldl (· ||| ·) 0)).filter fun r => !(pool && r == 1)
    let go := fun (i : Nat) => s!"dispatch fuel {i}" ++ memVal ++ String.join
      (regs.map fun r => if live[i]! &&& mark r != 0 then " " ++ name r else " 0")
    src := src ++ "  let rec dispatch (fuel pc : Nat)" ++ memArg ++ params (regs.map name) ++
      " : " ++ ret ++ " :=\n    match fuel with\n    | 0 => none\n    | fuel+1 =>\n      match pc with\n"
    for i in ids do
      src := src ++ s!"      | {i} =>\n" ++ (← body "        " name bs[i]! pool writes go)
    return src ++ "      | _ => none\n  " ++ go 0 ++ "\n"
  let go := fun (i : Nat) => s!"block{i}" ++ (if (calls i).contains i then " fuel" else "") ++
    memVal ++ passed i
  for i in ids.reverse do
    let recur := (calls i).contains i
    if recur then
      src := src ++ s!"  let rec block{i} (fuel : Nat)" ++ memArg ++ args i ++
        " : " ++ ret ++ " :=\n    match fuel with\n    | 0 => none\n    | fuel+1 =>\n" ++
        (← body "      " name bs[i]! pool writes go)
    else
      src := src ++ s!"  let block{i}" ++ memArg ++ args i ++ " : " ++ ret ++ " :=\n" ++
        (← body "    " name bs[i]! pool writes go)
  return src ++ "  " ++ go 0 ++ "\n"

end Sinter.MegaGhidra
