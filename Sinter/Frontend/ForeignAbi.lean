/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.BuiltinTable
import Sinter.Frontend.KernelAst
import Sinter.Backend.X64Encoding

/-! Fixed-prototype AMD64 process imports. The ordinary constructor layout
keeps the borrowed buffers live across C and carries scalar bits in the
unscanned suffix. The process port receives one owned packet in RDX. -/
set_option autoImplicit false
namespace Sinter.Frontend.ForeignAbi
open Sinter.Perceus Sinter.Backend X64

inductive Kind where
  | u8 | u16 | u32 | u64 | f32 | f64 | bool | bytes | string | void
  deriving BEq, DecidableEq, Repr, Inhabited

def Kind.slice (k : Kind) := k == .bytes || k == .string
def Kind.fp (k : Kind) := k == .f32 || k == .f64

private def kind : KExpr → Option Kind
  | .const (.str .anonymous name) [] =>
    match name with
    | "UInt8" => some .u8
    | "UInt16" => some .u16
    | "UInt32" => some .u32
    | "UInt64" | "USize" => some .u64
    | "Float" => some .f64
    | "Float32" => some .f32
    | "Bool" => some .bool
    | "ByteArray" => some .bytes
    | "String" => some .string
    | "Unit" => some .void
    | _ => none
  | _ => none

structure Signature where
  args : List Kind
  result : Kind
  io : Bool
  deriving BEq, Repr, Inhabited

def Signature.raw (s : Signature) := s.args.map fun a => !a.slice

private def parse (acc : List Kind) : KExpr → Option Signature
  | .forallE _ t b => do
    let a ← kind t
    guard (a != .void && acc.length < 14)
    parse (a::acc) b
  | t => do
    let (io,ty) := match t with
      | .app (.const (.str .anonymous "IO") _) a => (true,a)
      | _ => (false,t)
    let r ← kind ty
    guard (!r.slice && (io || r != .void))
    return ⟨acc.reverse,r,io⟩

/-- SysV allocates integer and SSE registers independently. String and
ByteArray occupy two integer slots. strlen takes a single C string. -/
def signature (sym : String) (ty : KExpr) : Option Signature := do
  guard (sym.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    sym.toList.all (fun c => c.isAlphanum || c == '_') && !sym.startsWith "lean_")
  let s ← parse [] ty
  let fp := s.args.countP Kind.fp
  guard (fp ≤ 8 && s.args.length - fp + s.args.countP Kind.slice ≤ 6)
  if sym == "strlen" then guard (s.args == [.string] && s.result == .u64)
  return s

structure Import where
  name : KName
  symbol : String
  sig : Signature
  deriving Repr, Inhabited

/-- Keep the freestanding Float primitives. A separate user declaration
of the C functions can request libm's own implementation. -/
def eligible (name : KName) (sym : String) : Bool :=
  !useLeanBody name sym && ((lookupBuiltinExternSym? sym).isNone ||
    ((sym == "sin" || sym == "cos") && name != .mkStr2 "Float" sym))

def candidates (ds : List KDecl) : List Import :=
  ds.filterMap fun
    | .defn name [] ty _ (some sym) => do
      guard (eligible name sym)
      return ⟨name,sym,← signature sym ty⟩
    | _ => none

def bindings (xs : List Import) := xs.zipIdx.map fun (x,i) => (x.name,i)

mutual
private def slots (ids : List Nat) : AnfExp → List Nat
  | .letVal _ (.runtimeCall (.process (.foreign i)) _) b _ =>
    slots (if ids.contains i then ids else i::ids) b
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => slots ids b
  | .ifScalar _ l r | .jp _ _ l r => slots (slots ids l) r
  | .cases _ as d => armSlots (match d with | some b => slots ids b | none => ids) as
  | _ => ids
private def armSlots (ids : List Nat) : List AnfAlt → List Nat
  | [] => ids
  | .mk _ _ _ b :: rest => armSlots (slots ids b) rest
end

/-- Select only imports surviving specialization, reachability and RC.
A source file containing an unused extern stays freestanding. -/
def live (table : List Import) (ds : List AnfFunDecl) : Option (List (Nat × Import)) := do
  if table.isEmpty then return []
  let ids := ds.foldl (fun acc d => slots acc d.body) []
  ids.reverse.mapM fun i => do return (i,← table[i]?)

private def integerRegs := [rdi,rsi,rdx,rcx,r8,r9]

def integerCount (xs : List Kind) :=
  xs.length - xs.countP Kind.fp + xs.countP Kind.slice

/-- Check the inverse of the very permutation used by ANF, including
which side of the GC scan boundary contains each source argument. -/
def Placed (s : Signature) (i : Nat) : Prop :=
  let a := s.args[i]!
  let j := physicalField s.raw i
  let prior := s.args.take i
  (permuteCtorFields s.raw)[j]? = some i ∧ j < s.args.length ∧
    (j < s.args.countP Kind.slice ↔ a.slice = true) ∧
    (a.fp = true → prior.countP Kind.fp < 8) ∧
    (a.fp = false → integerCount prior + (if a.slice then 2 else 1) ≤ 6)

instance (s : Signature) (i : Nat) : Decidable (Placed s i) := by
  unfold Placed
  infer_instance

/-- Assign the integer and SSE banks by counting only preceding slots.
R10 is the heap base and R11 the packet. RAX is free for every move. -/
def moveArg (x : Import) (i : Nat) : Encoding :=
  let a := x.sig.args[i]!
  let prior := x.sig.args.take i
  let j := physicalField x.sig.raw i
  let load := encLoad64Disp rax r11 (8*(j+1) : Nat)
  if a.fp then
    let rexW := if a == .f64 then Encoding.one 0x48 else Encoding.nil
    load ++ Encoding.one 0x66 ++ rexW ++
      Encoding.three 0x0f 0x6e (modrm 3 (prior.countP Kind.fp).toUInt8 rax)
  else
    let g := integerCount prior
    let store := encMov64rr integerRegs[g]! rax
    if !a.slice then load ++ store
    else
      let len := if x.symbol == "strlen" then Encoding.nil else
        let dst := integerRegs[g+1]!
        encLoad64Disp dst rax 8 ++ (if a == .string then encGrp1Imm true 5 dst 1 else Encoding.nil)
      load ++ encBinRr true 1 rax r10 ++ len ++ encGrp1Imm true 0 rax 24 ++ store

private def setup := encLoad64Disp r10 rdi 0 ++ encMov64rr r11 rdx ++ encBinRr true 1 r11 r10

def arguments (x : Import) : Option Encoding :=
  let ids := List.range x.sig.args.length
  if ids.all (fun i => decide (Placed x.sig i)) then
    some (setup ++ ids.encode (moveArg x))
  else none

theorem arguments_certified {x : Import} {e : Encoding} (h : arguments x = some e) :
    (∀ i < x.sig.args.length, Placed x.sig i) ∧
    e.view = setup.view ++ (List.range x.sig.args.length).flatMap (fun i => (moveArg x i).view) := by
  simp only [arguments] at h
  split at h
  · rename_i ok
    injection h with eq
    subst e
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at ok
    exact ⟨ok,by simp⟩
  · contradiction

private def receive : Kind → Encoding
  | .f64 => Encoding.four 0x66 0x48 0x0f 0x7e ++ Encoding.one 0xc0
  | .f32 => Encoding.four 0x66 0x0f 0x7e 0xc0
  | .u8 => Encoding.three 0x0f 0xb6 0xc0
  | .u16 => Encoding.three 0x0f 0xb7 0xc0
  | .u32 => encMov32rr rax rax
  | .bool => encGrp1Imm false 4 rax 1 ++ encBinRr false 1 rax rax ++ encGrp1Imm false 0 rax 1
  | .void => encMov64ri rax 1
  | _ => Encoding.nil

/-- Save RDI on the stack before register assignment. MOV R11D,imm32
zero-extends the PLT address. Only fixed, non-variadic prototypes enter. -/
def trampoline (x : Import) (target : Nat) : Option (List UInt8) := do
  guard (target < 2^32)
  let args ← arguments x
  return [0x57] ++ args.view ++ [0x41,0xbb] ++ (u32LE target.toUInt32).view ++
    [0x41,0xff,0xd3] ++ (receive x.sig.result).view ++ [0x5f,0xc3]

/-- Structural certificate for the emitted call frame, register plan and
exact target immediate. The stack slot is above the C return address.
The callee is trusted to implement its declared C prototype and SysV ABI. -/
theorem trampoline_certified {x : Import} {target : Nat} {bytes : List UInt8}
    (h : trampoline x target = some bytes) (sp : Nat) (aligned : sp % 16 = 8) :
    target.toUInt32.toNat = target ∧ (sp-8) % 16 = 0 ∧ sp-8+8 = sp ∧
    (∀ i < x.sig.args.length, Placed x.sig i) ∧
    ∃ args, arguments x = some args ∧
      bytes = [0x57] ++ args.view ++ [0x41,0xbb] ++ (u32LE target.toUInt32).view ++
        [0x41,0xff,0xd3] ++ (receive x.sig.result).view ++ [0x5f,0xc3] := by
  by_cases ht : target < 2^32
  · simp only [trampoline, ht, guard, ↓reduceIte, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    refine ⟨?_,by omega,by omega,?_⟩
    · exact Nat.mod_eq_of_lt ht
    obtain ⟨_,_,a,ha,eq⟩ := h
    exact ⟨(arguments_certified ha).1,a,ha,eq.symm⟩
  · simp only [trampoline, guard, ite_eq_right ht] at h
    cases h

/-- Selector space below 64 belongs to the syscall port. Preserve that
port byte-for-byte as the fallthrough of the comparison chain. -/
def port (imports : List (Nat × Import)) (slot : Nat → Nat) (linux : List UInt8) :
    Option (List UInt8) := do
  let mut chunks := []
  for ((id,x),i) in imports.zipIdx do
    guard (64+id < 2^31)
    let body ← trampoline x (slot i)
    guard (body.length < 2^31)
    let test := (encGrp1Imm true 7 rsi (64+id : Nat)).view
    chunks := (test ++ [0x0f,0x85] ++ (u32LE body.length.toUInt32).view ++ body) :: chunks
  return chunks.foldl (fun tail block => block ++ tail) linux

end Sinter.Frontend.ForeignAbi
