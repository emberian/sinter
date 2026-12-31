/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanPlugin
import Sinter.Object.Elf64Reloc

/-! Lean ABI entry points for checked x86-64 arena code. The Lean runtime
    lives in the process loading the plugin. The host adapter owns the
    conversion between Lean objects and private Sinter heap offsets. -/
set_option autoImplicit false

namespace Sinter.Frontend.LeanAbi
open Sinter.Backend Sinter.Object.Elf64Reloc

/-- One nibble per argument, least significant first after the result.
    Zero terminates the argument list. See host/sinter_lean_abi.c. -/
private def kind : KExpr → Option Nat
  | .const n [] =>
    if n == .mkSimple "Nat" then some 1
    else if n == .mkSimple "Bool" then some 2
    else if n == .mkSimple "ByteArray" then some 3
    else none
  | .app (.const n [.zero]) (.const elem []) =>
    if n != .mkSimple "Array" then none
    else if elem == .mkSimple "Nat" then some 4
    else if elem == .mkSimple "Bool" then some 5
    else none
  | _ => none

structure Signature where
  arity : Nat
  bits : UInt32
  deriving BEq

private def parseType (args : List Nat) : KExpr → Option Signature
  | .forallE _ arg rest => do
    guard (args.length < 5)
    parseType ((← kind arg) :: args) rest
  | result => do
    guard (!args.isEmpty)
    let n := args.foldl (fun acc k => 16 * acc + k) 0
    return ⟨args.length, (16 * n + (← kind result)).toUInt32⟩

private def signature (env : KEnv) (entry : KName) : Option Signature :=
  match env.findDecl? entry with
  | some (.defn _ [] ty _ none) | some (.opaqueDecl _ [] ty (some _)) => parseType [] ty
  | _ => none

/-- Expose only monomorphic first-order calls with explicit scalar or
    container types. A replacement must obey the same boundary. -/
def check (env : KEnv) (name : String) (entry : KName) : Option Signature := do
  guard (name.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    name.toList.all (fun c => c.isAlphanum || c == '_') &&
    !name.startsWith "lean_" && !name.startsWith "sinter_lean_" && !name.endsWith "___boxed")
  let sig ← signature env entry
  if let some r := env.csimpRules.find? (·.srcConst == entry) then
    guard (signature env r.targetConst == some sig)
  return sig

open Sinter.Perceus

-- A borrowed parameter may still be retained inside a worker. Only grant
-- completely read-only access when the managed code cannot even touch its
-- header. Propagate the restriction through direct and recursive calls.
private abbrev Reads := Array (Array Bool)

private def readsCall (ok : Reads) (x f : Nat) (args : List AnfAtom) : Bool :=
  args.zipIdx.all fun (a,i) => !atomTouchesVar x a || (ok[f]?.bind (·[i]?)).getD false

private def readsRhs (ok : Reads) (x : Nat) : AnfRhs → Bool
  | .arrayLen _ => true
  | .arrayGet _ i _ | .runtimeCall (.bytes .get) [_,i] => !atomTouchesVar x i
  | .directCall f args => readsCall ok x f args
  | rhs => !rhsTouchesVar x rhs

mutual
private def readsOnly (ok : Reads) (x : Nat) : AnfExp → Bool
  | .letVal _ rhs b _ => readsRhs ok x rhs && readsOnly ok x b
  | .tailCall f args => readsCall ok x f args
  | .dup y b | .drop y b | .dropReuse y b => x != y && readsOnly ok x b
  | .reset _ y _ _ b => x != y && readsOnly ok x b
  | .jp _ _ j b => readsOnly ok x j && readsOnly ok x b
  | .ifScalar a t e => !atomTouchesVar x a && readsOnly ok x t && readsOnly ok x e
  | .cases y arms d => x != y && readsArms ok x arms &&
      (match d with | some b => readsOnly ok x b | none => true)
  | e => !expMentionsVar x e

private def readsArms (ok : Reads) (x : Nat) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ b :: rest => readsOnly ok x b && readsArms ok x rest
end

-- At the public return the adapter knows how to turn a view back into
-- a Lean owner. A worker returning its argument to another worker cannot
-- make that assumption. In particular, never follow a call in this test.
mutual
private def headerOnly (x : Nat) : AnfExp → Bool
  | .ret _ => true
  | .dup _ b | .drop _ b => headerOnly x b
  | .letVal _ (.arrayLen _) b _ => headerOnly x b
  | .letVal _ rhs b _ => !rhsTouchesVar x rhs && headerOnly x b
  | .ifScalar a t e => !atomTouchesVar x a && headerOnly x t && headerOnly x e
  | .cases y arms d => x != y && headerArms x arms &&
      (match d with | some b => headerOnly x b | none => true)
  | e => !expMentionsVar x e

private def headerArms (x : Nat) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ b :: rest => headerOnly x b && headerArms x rest
end

private theorem headerUses :
    headerOnly 0 (.drop 1 (.ret (.var 0))) = true ∧
    headerOnly 0 (.letVal 1 (.arrayGet 0 (.scalar 0)) (.ret (.var 1))) = false ∧
    headerOnly 0 (.tailCall 0 [.var 0]) = false := by decide +kernel

/-- The high bit of a Nat or array argument nibble permits a private
    three-word header with no payload. Bits 24..28 identify parameters
    with no header access, including in callees. The table uses ANF
    indices before runtime pruning. Fall back conservatively on missing
    summaries or a long propagation chain. -/
def Signature.withReads (sig : Signature) (a : ExecutableArtifact) (rt : Nat) : Signature := Id.run do
  let some (_,idx) := a.exports.getLast? | return sig
  if idx < rt then return sig
  let ds := a.managed.toArray
  let some d := ds[idx-rt]? | return sig
  if d.params.length != sig.arity then return sig
  let mut bits := sig.bits
  for (x,_) in d.params, i in [:sig.arity] do
    let shift := (4 + 4*i).toUInt32
    if ((bits >>> shift) &&& 15) != 2 && headerOnly x d.body then
      bits := bits ||| ((8 : UInt32) <<< shift)
  let mut ok := ds.map fun f => f.params.toArray.map (·.2 == .borrowed)
  for _ in [:32] do
    let next := ds.map fun f => f.params.toArray.map fun (x,m) =>
      m == .borrowed && readsOnly ok x f.body
    if next == ok then
      for r in ok[idx-rt]!, i in [:sig.arity] do
        if r then bits := bits ||| ((1 : UInt32) <<< (24+i).toUInt32)
      return {sig with bits}
    ok := next
  return {sig with bits}

private theorem rejectRetain :
    readsOnly #[] 0 (.letVal 1 (.arrayLen 0) (.ret (.var 1))) = true ∧
    readsOnly #[] 0 (.dup 0 (.ret (.var 1))) = false ∧
    readsOnly #[#[false]] 0 (.tailCall 0 [.var 0]) = false := by decide +kernel

/-- SysV passes up to five Lean values in RDI through R8. R9D holds the
    descriptor. A tail jump preserves stack alignment and the return PC.
    The interpreter's owning entry takes a boxed Bool and returns one.
    All relocations lie past the end of the replayed text. -/
private def adapter (t : Text) (name : String) (bits : UInt32) : Text :=
  let code := t.code.push4 0xf3 0x0f 0x1e 0xfa |>.push2 0x41 0xb9 |>.pushU32LE bits |>.push8 0xe9
  { code := code.pushU32LE 0, defs := t.defs.push (name,t.code.size)
    calls := t.calls.push (code.size,"sinter_lean_invoke_v2") }

/-- Only the direct heap templates can address borrowed payloads via
    base-relative offsets. Masked slices always use private copies. Bits
    0..23 hold the result and five parameters, 31 selects the owning ABI. -/
def pluginObject (code : ByteArray) (body alloc : Nat) (name : String) (sig : Signature)
    (directHeap : Bool := false) :
    Option ByteArray := do
  guard (body < code.size && alloc < code.size)
  let t : Text := {code := {bytes := code}, defs := #[("sinter_lean_body",body),("sinter_lean_alloc",alloc)]}
  let bits := if directHeap then sig.bits ||| 0x40000000 else sig.bits
  let t := adapter t name bits
  let t := adapter t (name ++ "___boxed") (bits ||| 0x80000000)
  objectFile t ["sinter_lean_body","sinter_lean_alloc"]

/-- Use the installed linker when available, or the system ELF linker
    in a Lake build directory. Publish only a successful link. -/
def link (obj : ByteArray) (outDir stem : String) : IO Unit := do
  let bin ← IO.appDir
  let helper := bin / "sinter_lean_abi.o"
  let lld := bin / ".." / ".." / "bin" / "ld.lld"
  let cmd := if ← lld.pathExists then lld.toString else "ld"
  IO.FS.withTempDir fun dir => do
    let input := dir / "body.o"
    let output := dir / "plugin.so"
    IO.FS.writeBinFile input obj
    let result ← IO.Process.output {
      cmd, args := #["-shared", "-z", "noexecstack", "-z", "now", "-z", "relro", "-o",
        output.toString, input.toString, helper.toString] }
    unless result.exitCode == 0 do throw (IO.userError result.stderr)
    IO.FS.createDirAll outDir
    IO.FS.writeBinFile s!"{outDir}/lib{stem}.so" (← IO.FS.readBinFile output)

private theorem mixed_arguments :
    let ty := fun n => KExpr.const (.mkSimple n) []
    let arr := KExpr.app (.const (.mkSimple "Array") [.zero]) (ty "Nat")
    let fn := KExpr.forallE .anonymous
    parseType [] (fn arr (fn (ty "Bool") (ty "ByteArray"))) == some ⟨2,0x243⟩ := by decide +kernel

private theorem rejects_wide_scalar :
    parseType [] (.forallE .anonymous (.const (.mkSimple "UInt64") [])
      (.const (.mkSimple "Nat") [])) = none := by decide +kernel

end Sinter.Frontend.LeanAbi
