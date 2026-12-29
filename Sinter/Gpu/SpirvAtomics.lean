-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Gpu.VulkanHostApi

/-!
# Scoped integer operations for GLCompute

Instruction boundaries are exact. Scope and semantics operands are references to
constants. Only GroupOperation is a literal. The grammar reserves 231 for the
weak compare-exchange, which is outside this profile. The first word combines
the 16-bit word count (including the header) with the 16-bit opcode.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Sinter.Gpu.SpirvAtomics

abbrev Id := UInt32

inductive Binary where
  | exchange | iAdd | iSub | sMin | uMin | sMax | uMax | and | or | xor
  deriving DecidableEq, Repr

inductive Scan where
  | reduce | inclusiveScan | exclusiveScan
  deriving DecidableEq, Repr

inductive Inst where
  | load (t r p s m : Id)
  | store (p s m x : Id)
  | cas (t r p s m f x c : Id)
  | inc (t r p s m : Id)
  | dec (t r p s m : Id)
  | controlBarrier (e s m : Id)
  | memoryBarrier (s m : Id)
  | elect (t r e : Id)
  | ballot (t r e x : Id)
  | shuffleXor (t r e x k : Id)
  | binary (op : Binary) (t r p s m x : Id)
  | ballotBitCount (t r e : Id) (g : Scan) (x : Id)
  | groupIAdd (t r e : Id) (g : Scan) (x : Id)
  deriving DecidableEq, Repr

def Binary.opcode : Binary → Nat
  | .exchange => 229
  | .iAdd => 234
  | .iSub => 235
  | .sMin => 236
  | .uMin => 237
  | .sMax => 238
  | .uMax => 239
  | .and => 240
  | .or => 241
  | .xor => 242

def Scan.literal : Scan → UInt32
  | .reduce => 0
  | .inclusiveScan => 1
  | .exclusiveScan => 2

def packet (opcode : Nat) (args : List UInt32) : List UInt32 :=
  UInt32.ofNat ((args.length + 1) * 65536 + opcode) :: args

def encode : Inst → List UInt32
  | .load t r p s m => packet 227 [t, r, p, s, m]
  | .store p s m x => packet 228 [p, s, m, x]
  | .cas t r p s m f x c => packet 230 [t, r, p, s, m, f, x, c]
  | .inc t r p s m => packet 232 [t, r, p, s, m]
  | .dec t r p s m => packet 233 [t, r, p, s, m]
  | .controlBarrier e s m => packet 224 [e, s, m]
  | .memoryBarrier s m => packet 225 [s, m]
  | .elect t r e => packet 333 [t, r, e]
  | .ballot t r e x => packet 339 [t, r, e, x]
  | .shuffleXor t r e x k => packet 346 [t, r, e, x, k]
  | .binary op t r p s m x => packet op.opcode [t, r, p, s, m, x]
  | .ballotBitCount t r e g x => packet 342 [t, r, e, g.literal, x]
  | .groupIAdd t r e g x => packet 349 [t, r, e, g.literal, x]

def decode : List UInt32 → Option Inst
  | [] => none
  | h :: ws =>
    match h.toNat % 65536, h.toNat / 65536 with
    | 227, 6 => match ws with
      | [t, r, p, s, m] => some (.load t r p s m)
      | _ => none
    | 228, 5 => match ws with
      | [p, s, m, x] => some (.store p s m x)
      | _ => none
    | 230, 9 => match ws with
      | [t, r, p, s, m, f, x, c] => some (.cas t r p s m f x c)
      | _ => none
    | 232, 6 => match ws with
      | [t, r, p, s, m] => some (.inc t r p s m)
      | _ => none
    | 233, 6 => match ws with
      | [t, r, p, s, m] => some (.dec t r p s m)
      | _ => none
    | 224, 4 => match ws with
      | [e, s, m] => some (.controlBarrier e s m)
      | _ => none
    | 225, 3 => match ws with
      | [s, m] => some (.memoryBarrier s m)
      | _ => none
    | 333, 4 => match ws with
      | [t, r, e] => some (.elect t r e)
      | _ => none
    | 339, 5 => match ws with
      | [t, r, e, x] => some (.ballot t r e x)
      | _ => none
    | 346, 6 => match ws with
      | [t, r, e, x, k] => some (.shuffleXor t r e x k)
      | _ => none
    | 229, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .exchange t r p s m x)
      | _ => none
    | 234, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .iAdd t r p s m x)
      | _ => none
    | 235, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .iSub t r p s m x)
      | _ => none
    | 236, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .sMin t r p s m x)
      | _ => none
    | 237, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .uMin t r p s m x)
      | _ => none
    | 238, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .sMax t r p s m x)
      | _ => none
    | 239, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .uMax t r p s m x)
      | _ => none
    | 240, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .and t r p s m x)
      | _ => none
    | 241, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .or t r p s m x)
      | _ => none
    | 242, 7 => match ws with
      | [t, r, p, s, m, x] => some (.binary .xor t r p s m x)
      | _ => none
    | 342, 6 => match ws with
      | [t, r, e, 0, x] => some (.ballotBitCount t r e .reduce x)
      | [t, r, e, 1, x] => some (.ballotBitCount t r e .inclusiveScan x)
      | [t, r, e, 2, x] => some (.ballotBitCount t r e .exclusiveScan x)
      | _ => none
    | 349, 6 => match ws with
      | [t, r, e, 0, x] => some (.groupIAdd t r e .reduce x)
      | [t, r, e, 1, x] => some (.groupIAdd t r e .inclusiveScan x)
      | [t, r, e, 2, x] => some (.groupIAdd t r e .exclusiveScan x)
      | _ => none
    | _, _ => none

set_option maxRecDepth 4096
theorem decode_encode (i : Inst) : decode (encode i) = some i := by
  cases i <;> first | cases ‹Binary› | cases ‹Scan› | skip
  all_goals
    simp only [encode, packet, Binary.opcode, Scan.literal, List.length_cons, List.length_nil]
    rfl

#trjitt_verify_axioms decode_encode

theorem word_fixtures :
    encode (.binary .iAdd 1 2 3 4 5 6) = [0x000700ea,1,2,3,4,5,6] ∧
    decode [0x000900e6,1,2,3,4,5,6,7,8] = some (.cas 1 2 3 4 5 6 7 8) ∧
    decode [0x0006015d,1,2,3,2,4] = some (.groupIAdd 1 2 3 .exclusiveScan 4) := by decide

/-- #tooth Bad word count, trailing operands, weak CAS and a reserved scan. -/
theorem tooth_packet_refused :
    decode [0x000600ea,1,2,3,4,5,6] = none ∧ decode [0x000300e1,2,3,4] = none ∧
    decode [0x000600e7,1,2,3,4,5] = none ∧ decode [0x00060156,1,2,3,3,4] = none := by decide

#trjitt_verify_axioms word_fixtures
#trjitt_verify_axioms tooth_packet_refused

/-! ## Standalone instruction typing

The input context describes the declarations available *before* the instruction.
It supplies exact type IDs, integer constants, and enabled subgroup features.
The surrounding module is responsible for dominance, entry point and layout.
This sufficient GLCompute profile uses UniformMemory for StorageBuffer. Decode
AtomicCounterMemory as a distinct bit and exclude that storage class in
Vulkan. The profile excludes MakeAvailable and MakeVisible (including their
unpaired forms in VUID-StandaloneSpirv-MemorySemantics-10872 and 10873).
-/

inductive Scope where
  | device | workgroup | subgroup | invocation
  deriving DecidableEq, Repr

def scopeOf (w : UInt32) : Option Scope :=
  match w.toNat with
  | 1 => some .device
  | 2 => some .workgroup
  | 3 => some .subgroup
  | 4 => some .invocation
  | _ => none

inductive Order where
  | relaxed | acquire | release | acquireRelease
  deriving DecidableEq, Repr

def Order.acquires (o : Order) : Bool := o == .acquire || o == .acquireRelease
def Order.releases (o : Order) : Bool := o == .release || o == .acquireRelease

inductive Storage where
  | storageBuffer | workgroup
  deriving DecidableEq, Repr

structure Semantics where
  order : Order
  storageBufferMemory : Bool := false
  workgroupMemory : Bool := false
  atomicCounterMemory : Bool := false
  deriving DecidableEq, Repr

def semanticsOf (w : UInt32) : Option Semantics := do
  guard (w &&& 0x54e == w)
  let o ← match (w &&& 14).toNat with
    | 0 => some Order.relaxed
    | 2 => some .acquire
    | 4 => some .release
    | 8 => some .acquireRelease
    | _ => none
  return ⟨o, w &&& 64 != 0, w &&& 256 != 0, w &&& 1024 != 0⟩

def Semantics.covers (m : Semantics) : Storage → Bool
  | .workgroup => m.workgroupMemory
  | .storageBuffer => m.storageBufferMemory

def Semantics.valid (m : Semantics) (s : Scope) : Bool :=
  !m.atomicCounterMemory &&
  (if m.order == .relaxed then !m.storageBufferMemory && !m.workgroupMemory
   else s != .invocation && (m.storageBufferMemory || m.workgroupMemory))

inductive Ty where
  | u32 | i32 | bool | uvec4
  deriving DecidableEq, Repr

inductive Decl where
  | type (kind : Ty)
  | value (ty : Id)
  | constant (ty : Id) (word : UInt32)
  | pointer (space : Storage) (pointee : Id)
  deriving DecidableEq, Repr

structure Env where
  lookup : Id → Option Decl
  bound : Id
  deviceScope : Bool
  basic : Bool
  ballot : Bool
  shuffle : Bool
  arithmetic : Bool

def Env.find (env : Env) (x : Id) : Option Decl :=
  if 0 < x ∧ x < env.bound then env.lookup x else none

def Env.integer (env : Env) (t : Id) : Bool :=
  env.find t == some (.type .u32) || env.find t == some (.type .i32)

def Env.typeId (env : Env) (x : Id) : Option Id := do
  match ← env.find x with
  | .constant t _ | .value t => return t
  | _ => none

def Env.isType (env : Env) (x : Id) (ty : Ty) : Bool :=
  (env.typeId x).bind env.find == some (.type ty)

def Env.literal (env : Env) (x : Id) : Option UInt32 := do
  let .constant t w ← env.find x | none
  guard (env.integer t)
  return w

def Env.scope (env : Env) (x : Id) : Option Scope := do
  let s ← (env.literal x).bind scopeOf
  guard (s != .device || env.deviceScope)
  return s

def Env.memory (env : Env) (s : Scope) (x : Id) : Option Semantics := do
  let m ← (env.literal x).bind semanticsOf
  guard (m.valid s)
  return m

def Env.fresh (env : Env) (x : Id) : Bool :=
  0 < x && x < env.bound && (env.find x).isNone

inductive Atomic where
  | load | store (x : Id) | inc | dec
  | binary (op : Binary) (x : Id)
  | cas (failure : Semantics) (x cmp : Id)
  deriving DecidableEq, Repr

inductive Group where
  | elect | ballot (x : Id) | count (g : Scan) (x : Id)
  | shuffleXor (x k : Id) | iAdd (g : Scan) (x : Id)
  deriving DecidableEq, Repr

inductive Operation where
  | atomic (p : Id) (space : Storage) (s : Scope) (m : Semantics) (r : Option Id) (op : Atomic)
  | fence (s : Scope) (m : Semantics)
  | barrier (exec mem : Scope) (m : Semantics)
  | group (r : Id) (op : Group)
  deriving DecidableEq, Repr

def Atomic.legal (op : Atomic) (m : Semantics) (a : Storage) : Bool :=
  (m.order == .relaxed || m.covers a) &&
  match op with
  | .load => !m.order.releases
  | .store _ => !m.order.acquires
  | .cas f _ _ => !f.order.releases && (!f.order.acquires || m.order.acquires) &&
    (f.order == .relaxed || f.covers a)
  | _ => true

def Env.atomic (env : Env) (p s m t : Id) (r : Option Id) (op : Atomic) : Option Operation := do
  let .pointer a ty ← env.find p | none
  guard (env.integer t && ty == t && r.all env.fresh)
  let sc ← env.scope s
  let sem ← env.memory sc m
  guard (op.legal sem a)
  guard (show Bool from match op with
    | .binary _ x | .store x => env.typeId x == some t
    | .cas _ x c => env.typeId x == some t && env.typeId c == some t
    | _ => true)
  return .atomic p a sc sem r op

def Env.group (env : Env) (t r e : Id) (op : Group) : Option Operation := do
  guard (env.basic && env.fresh r && env.scope e == some .subgroup)
  guard (show Bool from match op with
    | .elect => env.find t == some (.type .bool)
    | .ballot x => env.ballot && env.find t == some (.type .uvec4) && env.isType x .bool
    | .count _ x => env.ballot && env.integer t && env.isType x .uvec4
    | .shuffleXor x k => env.shuffle && env.integer t && env.typeId x == some t && env.isType k .u32
    | .iAdd _ x => env.arithmetic && env.integer t && env.typeId x == some t)
  return .group r op

/-- Resolve references and construct executable operations in one pass. -/
def validate (env : Env) : Inst → Option Operation
  | .load t r p s m => env.atomic p s m t r .load
  | .store p s m x => do env.atomic p s m (← env.typeId x) none (.store x)
  | .inc t r p s m => env.atomic p s m t r .inc
  | .dec t r p s m => env.atomic p s m t r .dec
  | .binary b t r p s m x => env.atomic p s m t r (.binary b x)
  | .cas t r p s m f x c => do
    let failure ← env.memory (← env.scope s) f
    env.atomic p s m t r (.cas failure x c)
  | .memoryBarrier s m => do
    let sc ← env.scope s
    let sem ← env.memory sc m
    guard (sem.order != .relaxed)
    return .fence sc sem
  | .controlBarrier e s m => do
    let exec ← env.scope e
    guard (exec == .workgroup || exec == .subgroup)
    let sc ← env.scope s
    return .barrier exec sc (← env.memory sc m)
  | .elect t r e => env.group t r e .elect
  | .ballot t r e x => env.group t r e (.ballot x)
  | .ballotBitCount t r e g x => env.group t r e (.count g x)
  | .shuffleXor t r e x k => env.group t r e (.shuffleXor x k)
  | .groupIAdd t r e g x => env.group t r e (.iAdd g x)

/-- A purely execution barrier is legal but cannot publish shared scratch. -/
def publishesScratch : Operation → Bool
  | .barrier .workgroup s m =>
    (s == .workgroup || s == .device) && m.order == .acquireRelease && m.workgroupMemory
  | _ => false

theorem load_store_orders (m : Semantics) (a : Storage) (x : Id) :
    (Atomic.load.legal m a = true → m.order = .relaxed ∨ m.order = .acquire) ∧
    ((Atomic.store x).legal m a = true → m.order = .relaxed ∨ m.order = .release) := by
  cases h : m.order <;> simp [Atomic.legal, h, Order.acquires, Order.releases]

#trjitt_verify_axioms load_store_orders

def exampleEnv : Env where
  bound := 32
  deviceScope := true
  basic := true
  ballot := true
  shuffle := true
  arithmetic := true
  lookup x := match x.toNat with
    | 1 => some (.type .u32)
    | 2 => some (.pointer .workgroup 1)
    | 3 => some (.constant 1 2)
    | 4 => some (.constant 1 0x102)
    | 5 => some (.constant 1 0x104)
    | 6 => some (.constant 1 0x108)
    | 7 => some (.constant 1 0x48)
    | 8 => some (.constant 1 3)
    | 9 => some (.constant 1 0)
    | 10 => some (.value 1)
    | 11 => some (.constant 1 4)
    | 12 => some (.constant 1 0x408)
    | 13 => some (.type .bool)
    | 14 => some (.value 13)
    | 15 => some (.type .uvec4)
    | 16 => some (.value 15)
    | 17 => some (.constant 1 1)
    | _ => none

theorem scoped_examples :
    validate exampleEnv (.store 2 3 5 10) =
      some (.atomic 2 .workgroup .workgroup ⟨.release,false,true,false⟩ none (.store 10)) ∧
    (validate exampleEnv (.load 1 20 2 11 9)).isSome = true ∧
    (validate exampleEnv (.cas 1 20 2 3 6 4 10 10)).isSome = true ∧
    (validate exampleEnv (.memoryBarrier 17 7)).isSome = true ∧
    (validate exampleEnv (.ballot 15 20 8 14)).isSome = true ∧
    (validate exampleEnv (.ballotBitCount 1 20 8 .exclusiveScan 16)).isSome = true ∧
    (validate exampleEnv (.controlBarrier 3 3 6)).any publishesScratch = true := by decide

/-- #tooth The missing WorkgroupMemory bit breaks the producer-consumer contract. -/
theorem tooth_missing_workgroup_memory :
    (validate exampleEnv (.controlBarrier 3 3 7)).any publishesScratch = false ∧
    (validate exampleEnv (.controlBarrier 3 3 9)).any publishesScratch = false ∧
    validate exampleEnv (.memoryBarrier 3 9) = none := by decide

/-- #tooth Invalid orders, mismatched types, scope, capability and mask. -/
theorem tooth_acquire_store_refused :
    validate exampleEnv (.store 2 3 4 10) = none ∧
    validate exampleEnv (.load 1 20 2 3 5) = none ∧
    validate exampleEnv (.cas 1 20 2 3 6 5 10 10) = none ∧
    validate exampleEnv (.binary .iAdd 1 20 2 3 6 14) = none ∧
    validate exampleEnv (.elect 13 20 3) = none ∧
    validate exampleEnv (.memoryBarrier 11 4) = none ∧
    validate { exampleEnv with deviceScope := false } (.memoryBarrier 17 7) = none ∧
    validate exampleEnv (.memoryBarrier 3 12) = none ∧ semanticsOf 0x106 = none := by decide

#trjitt_verify_axioms scoped_examples
#trjitt_verify_axioms tooth_missing_workgroup_memory
#trjitt_verify_axioms tooth_acquire_store_refused

/-! ## One linearization point per atomic instruction -/

def Binary.eval (op : Binary) (old x : UInt32) : UInt32 :=
  match op with
  | .exchange => x
  | .iAdd => old + x
  | .iSub => old - x
  | .sMin => if old.toBitVec.toInt < x.toBitVec.toInt then old else x
  | .uMin => min old x
  | .sMax => if old.toBitVec.toInt < x.toBitVec.toInt then x else old
  | .uMax => max old x
  | .and => old &&& x
  | .or => old ||| x
  | .xor => old ^^^ x

/-- None means there was no modification, including failed CAS. -/
def Atomic.modify (regs : Id → UInt32) (old : UInt32) : Atomic → Option UInt32
  | .load => none
  | .store x => some (regs x)
  | .inc => some (old + 1)
  | .dec => some (old - 1)
  | .binary op x => some (op.eval old (regs x))
  | .cas _ x cmp => if old == regs cmp then some (regs x) else none

abbrev Lane := Fin 32
/-- Four 32-bit components, indexed least-significant bit first. -/
abbrev Ballot := Fin 4 → Lane → Bool

def ballot (active pred : Lane → Bool) : Ballot :=
  fun w i => w == 0 && active i && pred i

def lanes (g : Scan) (i : Lane) : List Lane :=
  match g with
  | .reduce => List.finRange 32
  | .inclusiveScan => (List.finRange 32).take (i.val + 1)
  | .exclusiveScan => (List.finRange 32).take i.val

def bitCount (mask : Ballot) (g : Scan) (i : Lane) : UInt32 :=
  UInt32.ofNat (((lanes g i).filter (mask 0)).length)

def groupIAdd (active : Lane → Bool) (x : Lane → UInt32) (g : Scan) (i : Lane) : UInt32 :=
  (((lanes g i).filter active).map x).sum

/-- Scalar modification order. A lane with no request does not issue an atomic. -/
def scalarFetch (request : Lane → Bool) : List Lane → UInt32 → (Nat → Option UInt32) × UInt32
  | [], base => (fun _ => none, base)
  | i :: rest, base =>
    let tail := scalarFetch request rest (if request i then Binary.iAdd.eval base 1 else base)
    (fun j => match j with
      | 0 => if request i then some base else none
      | k+1 => tail.1 k, tail.2)

private theorem scalar_spec (request : Lane → Bool) (xs : List Lane) (base : UInt32) :
    (scalarFetch request xs base).2 = base + UInt32.ofNat (xs.filter request).length ∧
    ∀ j, (scalarFetch request xs base).1 j =
      xs[j]?.bind (fun i => if request i then
        some (base + UInt32.ofNat ((xs.take j).filter request).length) else none) := by
  induction xs generalizing base with
  | nil => simp [scalarFetch]
  | cons i xs ih =>
    have bump (n : Nat) : base + 1 + UInt32.ofNat n = base + UInt32.ofNat (n + 1) := by
      rw [UInt32.add_assoc, Nat.add_comm, UInt32.ofNat_add]
      rfl
    constructor
    · cases h : request i <;> simp [scalarFetch, Binary.eval, h, (ih _).1, bump]
    · intro j
      cases j with
      | zero => simp [scalarFetch]
      | succ j =>
        cases h : request i <;>
          simp [scalarFetch, Binary.eval, h, (ih _).2, bump]

#trjitt_verify_axioms scalar_spec

/-- The elected lane reserves the popcount in one fetch-add. Each participant
adds its exclusive ballot rank to the broadcast old counter. -/
def coalesce (active pred : Lane → Bool) (base : UInt32) : (Lane → Option UInt32) × UInt32 :=
  let mask := ballot active pred
  let count := bitCount mask .reduce 0
  (fun i => if mask 0 i then some (base + bitCount mask .exclusiveScan i) else none,
    Binary.iAdd.eval base count)

theorem wave32_ballot_atomic_coalesce_sound (active pred : Lane → Bool) (base : UInt32) :
    let scalar := scalarFetch (fun i => active i && pred i) (List.finRange 32) base
    let wave := coalesce active pred base
    wave.2 = scalar.2 ∧ ∀ i : Lane, wave.1 i = scalar.1 i.val := by
  have h := scalar_spec (fun i => active i && pred i) (List.finRange 32) base
  refine ⟨h.1.symm, ?_⟩
  intro i
  rw [h.2]
  simp [coalesce, ballot, bitCount, lanes, List.getElem?_eq_getElem, i.isLt]
  rfl

#trjitt_verify_axioms wave32_ballot_atomic_coalesce_sound

theorem ballot_scan_is_iadd (active pred : Lane → Bool) (g : Scan) (i : Lane) :
    bitCount (ballot active pred) g i =
      groupIAdd active (fun j => if pred j then 1 else 0) g i := by
  unfold bitCount groupIAdd
  generalize lanes g i = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    cases ha : active j <;> cases hp : pred j <;>
      simp [ballot, ha, hp, UInt32.ofNat_add, UInt32.add_comm] at ih ⊢ <;>
      simp [ih, UInt32.add_comm]

#trjitt_verify_axioms ballot_scan_is_iadd

/-! ## Executable workgroup

A schedule picks the next invocation. Atomic words have a single modification
order. The auxiliary version vector records which ordinary writes by each
producer are visible. A release fence prepares a publication, an acquire fence
imports the publications observed by earlier reads. A control barrier advances
its entire execution scope together. This is a scoped, straight-line interleaving
model for one workgroup with uniform collective sites.
-/

abbrev Tid := Nat × Lane
abbrev Location := Storage × Nat
abbrev Versions := Storage → Tid → Nat

def Scope.includes (s : Scope) (i j : Tid) : Bool :=
  match s with
  | .device | .workgroup => true
  | .subgroup => i.1 == j.1
  | .invocation => i == j

structure Publication where
  writer : Tid
  scope : Scope
  versions : Versions

def joinViews (i : Tid) (sc : Scope) (m : Semantics) (v : Versions)
    (ps : List Publication) : Versions := fun a j =>
  if m.order.acquires && m.covers a then
    ps.foldl (fun n p =>
      if sc.includes i p.writer && p.scope.includes p.writer i then max n (p.versions a j)
      else n) (v a j)
  else v a j

def publish (i : Tid) (sc : Scope) (m : Semantics) (v : Versions) : List Publication :=
  if m.order.releases then [⟨i, sc, fun a j => if m.covers a then v a j else 0⟩] else []

structure Thread where
  code : List (Nat × Operation) := []
  reg : Id → UInt32 := fun _ => 0
  masks : Id → Ballot := fun _ _ _ => false
  ptr : Id → Nat := fun p => p.toNat
  seen : Versions := fun _ _ => 0
  prepared : List Publication := []
  observed : List Publication := []

def Thread.advance (t : Thread) : Thread := { t with code := t.code.tail }

def Thread.write (t : Thread) (r : Id) (x : UInt32) : Thread :=
  { t with reg := fun k => if k = r then x else t.reg k }

structure Workgroup where
  members : List Tid
  threads : Tid → Thread
  words : Location → UInt32 := fun _ => 0
  releases : Location → List Publication := fun _ => []

def Workgroup.put (w : Workgroup) (i : Tid) (t : Thread) : Workgroup :=
  { w with threads := fun j => if j = i then t else w.threads j }

def issueAtomic (w : Workgroup) (i : Tid) (p : Id) (a : Storage)
    (sc : Scope) (m : Semantics) (r : Option Id) (op : Atomic) : Workgroup :=
  let t := w.threads i
  let loc := (a, t.ptr p)
  let old := w.words loc
  let value := op.modify t.reg old
  let sem := match op with
    | .cas f _ _ => if value.isNone then f else m
    | _ => m
  let incoming := match op with
    | .store _ => []
    | _ => w.releases loc
  let v := joinViews i sc sem t.seen incoming
  let next := match r with
    | some id => t.advance.write id old
    | none => t.advance
  let w' := w.put i { next with seen := v, observed := incoming ++ t.observed }
  match value with
  | none => w'
  | some new =>
    let outgoing := publish i sc sem v ++ t.prepared ++ incoming
    { w' with
      words := fun k => if k = loc then new else w.words k
      releases := fun k => if k = loc then outgoing else w.releases k }

/-- An inactive shuffle source has an undefined result, so this execution
has no defined successor. All reads in a collective use the pre-step snapshot. -/
def groupLane (w : Workgroup) (i : Tid) (r : Id) (op : Group) : Option Thread := do
  let t := (w.threads i).advance
  let active := fun j : Lane => decide ((i.1, j) ∈ w.members)
  let read := fun x j => (w.threads (i.1, j)).reg x
  match op with
  | .elect =>
    return t.write r (if (List.finRange 32).find? active == some i.2 then 1 else 0)
  | .ballot x =>
    let b := ballot active (fun j => read x j != 0)
    return { t with masks := fun k => if k = r then b else t.masks k }
  | .count g x => return t.write r (bitCount (t.masks x) g i.2)
  | .iAdd g x => return t.write r (groupIAdd active (read x) g i.2)
  | .shuffleXor x k =>
    let j := i.2.val ^^^ (t.reg k).toNat
    if h : j < 32 then
      guard (active ⟨j,h⟩)
      return t.write r (read x ⟨j,h⟩)
    else none

def collective (w : Workgroup) (i : Tid) (site : Nat) (op : Operation)
    (exec : Scope) (lane : Tid → Option Thread) : Option Workgroup := do
  let peers := w.members.filter (exec.includes i)
  let mut out := w
  for j in peers do
    guard ((w.threads j).code.head? == some (site, op))
    out := out.put j (← lane j)
  return out

def step (w : Workgroup) (i : Tid) : Option Workgroup := do
  guard (i ∈ w.members)
  let t := w.threads i
  let (site, op) ← t.code.head?
  match op with
  | .atomic p a s m r action => return issueAtomic w i p a s m r action
  | .fence sc m =>
    return w.put i { t.advance with
      seen := joinViews i sc m t.seen t.observed
      prepared := publish i sc m t.seen ++ t.prepared }
  | .barrier exec sc m =>
    let pub := (w.members.filter (exec.includes i)).flatMap fun j =>
      publish j sc m (w.threads j).seen
    collective w i site op exec fun j =>
      let u := w.threads j
      some { u.advance with seen := joinViews j sc m u.seen pub }
  | .group r g => collective w i site op .subgroup (fun j => groupLane w j r g)

def run (w : Workgroup) (schedule : List Tid) := schedule.foldlM step w

theorem atomic_iadd_step (w : Workgroup) (i : Tid) (p x r : Id) (a : Storage)
    (sc : Scope) (m : Semantics) :
    let loc := (a, (w.threads i).ptr p)
    let w' := issueAtomic w i p a sc m (some r) (.binary .iAdd x)
    (w'.threads i).reg r = w.words loc ∧
    w'.words loc = w.words loc + (w.threads i).reg x ∧
    ∀ k, k ≠ loc → w'.words k = w.words k := by
  simp [issueAtomic, Atomic.modify, Workgroup.put, Thread.write, Binary.eval]
  intros
  simp_all

#trjitt_verify_axioms atomic_iadd_step

def duo (ops : List (Nat × Operation)) : Workgroup where
  members := [(0,0),(0,1)]
  threads i := { code := ops, reg := fun _ => 1,
                 seen := fun _ j => if j = i then 7 else 0 }

def syncScratch : Semantics := ⟨.acquireRelease, false, true, false⟩

theorem two_lane_execution :
    let op := Operation.atomic 2 .workgroup .workgroup syncScratch (some 20) (.binary .iAdd 10)
    let w := duo [(0,op),(1,.barrier .workgroup .workgroup syncScratch),
      (2,.group 21 (.iAdd .inclusiveScan 10)), (3,.group 22 (.shuffleXor 20 10))]
    (run w [(0,1),(0,0),(0,1),(0,0),(0,0)]).map (fun u =>
      (u.words (.workgroup,2), (u.threads (0,0)).reg 20, (u.threads (0,1)).reg 21,
        (u.threads (0,1)).reg 22, (u.threads (0,1)).seen .workgroup (0,0))) =
      some (2,1,2,1,7) := by decide

/-- #tooth A stalled peer blocks rendezvous. A barrier for StorageBuffer leaves
scratch invisible. An inclusive rank issues the end, not the start, of a slot. -/
theorem tooth_collective :
    let b := Operation.barrier .workgroup .workgroup ⟨.acquireRelease,true,false,false⟩
    let w := duo [(0,b)]
    (step (w.put (0,1) {}) (0,0)).isSome = false ∧
    (step w (0,0)).map (fun u => (u.threads (0,1)).seen .workgroup (0,0)) = some 0 ∧
    (coalesce (fun _ => true) (· == 4) 12).1 4 = some 12 ∧
    bitCount (ballot (fun _ => true) (· == 4)) .inclusiveScan 4 = 1 := by decide

#trjitt_verify_axioms two_lane_execution
#trjitt_verify_axioms tooth_collective

/-! ## Histograms and reservation queues

The scheduler supplies the order of requests. Each request loads its operands
into registers and uses the same workgroup atomic transition as the interpreter.
The returned value is read back from the destination register.
-/

structure Request where
  thread : Tid
  bin : Nat
  amount : UInt32
  deriving DecidableEq, Repr

def reserve (w : Workgroup) (r : Request) : UInt32 × Workgroup :=
  let t := w.threads r.thread
  let input := w.put r.thread { t with ptr := fun _ => r.bin, reg := fun _ => r.amount }
  let out := issueAtomic input r.thread 1 .workgroup .workgroup syncScratch (some 2) (.binary .iAdd 3)
  ((out.threads r.thread).reg 2, out)

theorem reserve_spec (w : Workgroup) (r : Request) (b : Nat) :
    (reserve w r).1 = w.words (.workgroup,r.bin) ∧
    (reserve w r).2.words (.workgroup,b) =
      w.words (.workgroup,b) + (if b = r.bin then r.amount else 0) := by
  by_cases h : b = r.bin
  · subst b
    simp [reserve, issueAtomic, Atomic.modify, Workgroup.put, Thread.write, Binary.eval]
  · simp [reserve, issueAtomic, Atomic.modify, Workgroup.put, Thread.write, Binary.eval, h]

#trjitt_verify_axioms reserve_spec

def serve (w : Workgroup) : List Request → List UInt32 × Workgroup
  | [] => ([], w)
  | r :: rs =>
    let one := reserve w r
    let rest := serve one.2 rs
    (one.1 :: rest.1, rest.2)

def weight (b : Nat) (r : Request) : Nat := if b = r.bin then r.amount.toNat else 0

theorem serve_sum (w : Workgroup) (rs : List Request) (b : Nat) :
    (serve w rs).2.words (.workgroup,b) =
      w.words (.workgroup,b) + UInt32.ofNat (rs.map (weight b)).sum := by
  induction rs generalizing w with
  | nil => simp [serve]
  | cons r rs ih =>
    simp only [serve, ih, (reserve_spec w r b).2, List.map_cons, List.sum_cons,
      UInt32.add_assoc, UInt32.ofNat_add]
    by_cases h : b = r.bin <;> simp [weight, h]

#trjitt_verify_axioms serve_sum

/-- A bin's final count is independent of the permutation, and every returned
old count includes exactly the contributions to that bin before its issue. -/
theorem histogram_linearizable (w : Workgroup) (input pre : List Request)
    (r : Request) (post : List Request) (perm : (pre ++ r :: post).Perm input) :
    (∀ b, (serve w (pre ++ r :: post)).2.words (.workgroup,b) =
      w.words (.workgroup,b) + UInt32.ofNat (input.map (weight b)).sum) ∧
    (serve w (pre ++ r :: post)).1[pre.length]? =
      some (w.words (.workgroup,r.bin) + UInt32.ofNat (pre.map (weight r.bin)).sum) := by
  constructor
  · intro b
    rw [serve_sum, (perm.map (weight b)).sum_nat]
  · rw [← serve_sum]
    clear perm
    induction pre generalizing w with
    | nil => exact congrArg some (reserve_spec w r r.bin).1
    | cons a pre ih => exact ih (reserve w a).2

#trjitt_verify_axioms histogram_linearizable

open VulkanHostApi.Worklist

def queueRequest {n : Nat} (tid : Fin n → Tid) (count : Fin n → UInt32) (i : Fin n) :
    Request := ⟨tid i, 0, count i⟩

theorem queue_refines_chain {n : Nat} (w : Workgroup) (tid : Fin n → Tid)
    (count old : Fin n → UInt32) (co : List (Fin n)) (final : UInt32)
    (chain : RmwChain count old (w.words (.workgroup,0)) co final) :
    let result := serve w (co.map (queueRequest tid count))
    result.1 = co.map old ∧ result.2.words (.workgroup,0) = final := by
  induction co generalizing w with
  | nil => exact ⟨rfl, Eq.symm chain⟩
  | cons i co ih =>
    obtain ⟨head, tail⟩ := chain
    have spec := reserve_spec w (queueRequest tid count i) 0
    have update : (reserve w (queueRequest tid count i)).2.words (.workgroup,0) =
        w.words (.workgroup,0) + count i := spec.2
    have next := ih (reserve w (queueRequest tid count i)).2 (by rw [update]; exact tail)
    exact ⟨by simp only [List.map_cons, serve, next.1, spec.1, head]; rfl, next.2⟩

#trjitt_verify_axioms queue_refines_chain

/-- No overflow, arbitrary capacity and any permutation of the invocations.
The issued intervals have unique owners and cover the entire usable prefix. -/
theorem atomic_worklist_linearizable {n : Nat} (w : Workgroup) (tid : Fin n → Tid)
    (count : Fin n → UInt32) (co : List (Fin n)) (cap : Nat)
    (perm : co.Perm (List.finRange n)) (fits : checkCounter (w.words (.workgroup,0)) count = true) :
    let result := serve w (co.map (queueRequest tid count))
    let endWord := result.2.words (.workgroup,0)
    endWord.toNat = (w.words (.workgroup,0)).toNat + total count (List.finRange n) ∧
    ∃ old, result.1 = co.map old ∧ RmwChain count old (w.words (.workgroup,0)) co endWord ∧
      (∀ i j k, writes cap count old i k → writes cap count old j k → i = j) ∧
      (∀ k, (w.words (.workgroup,0)).toNat ≤ k → k < min cap endWord.toNat →
        ∃ i, writes cap count old i k) := by
  have chain := every_order_realized count (w.words (.workgroup,0)) perm
  have refinement := queue_refines_chain w tid count _ co _ chain
  obtain ⟨sum, _, _, unique, cover⟩ :=
    VulkanHostApi.atomicIAdd_rmw_intervals_pairwise_disjoint_and_exact_sum cap perm chain fits
  dsimp only
  rw [refinement.2]
  exact ⟨sum, _, refinement.1, chain, unique, cover⟩

#trjitt_verify_axioms atomic_worklist_linearizable

theorem histogram_and_queue_fixture :
    let w := duo []
    let rs : List Request := [⟨(0,0),3,1⟩, ⟨(0,1),4,1⟩, ⟨(0,0),3,1⟩]
    let qs := ([1,0] : List (Fin 2)).map
      (queueRequest (fun i => (0,⟨i.val,by omega⟩)) (fun i => if i = 0 then 2 else 3))
    (serve w rs).1 = [0,0,1] ∧ (serve w rs).2.words (.workgroup,3) = 2 ∧
    (serve w qs).1 = [0,3] ∧ (serve w qs).2.words (.workgroup,0) = 5 := by decide

/-- #tooth Two separately scheduled reads followed by stores lose an increment.
A wrapping reservation fails the queue precondition. -/
theorem tooth_lost_update :
    let r : Request := ⟨(0,0),0,1⟩
    let w := duo []
    let stale := w.words (.workgroup,0)
    stale + 1 ≠ (serve w [r,{ r with thread := (0,1) }]).2.words (.workgroup,0) ∧
    checkCounter 0xffffffff (fun _ : Fin 2 => 1) = false := by decide

#trjitt_verify_axioms histogram_and_queue_fixture
#trjitt_verify_axioms tooth_lost_update

/-! ## Scope and operation fixtures -/

/-- A paired publication advances a consumer's version frontier exactly on
the intersection of both scopes and storage masks. -/
theorem scoped_publication (producer consumer : Tid) (src dst : Scope) (m n : Semantics)
    (fromView toView : Versions) (a : Storage) (origin : Tid) :
    joinViews consumer dst n toView (publish producer src m fromView) a origin =
      if n.order.acquires && n.covers a && m.order.releases && m.covers a &&
          dst.includes consumer producer && src.includes producer consumer then
        max (toView a origin) (fromView a origin)
      else toView a origin := by
  cases h : m.order.releases <;> cases ha : m.covers a <;>
    simp [joinViews, publish, h, ha, Bool.and_eq_true, List.foldl]
  all_goals
    repeat' split
    all_goals simp_all

#trjitt_verify_axioms scoped_publication

def messagePassing (src dst : Scope) : Workgroup :=
  let producer : Tid := (0,0)
  let consumer : Tid := (1,0)
  let rel := Semantics.mk .release false true false
  let acq := Semantics.mk .acquire false true false
  let relaxed := Semantics.mk .relaxed false false false
  { members := [producer,consumer]
    threads := fun i =>
      if i = producer then
        { code := [(0,.fence src rel),(1,.atomic 1 .workgroup src relaxed none (.store 2))]
          seen := fun _ j => if j = producer then 9 else 0
          reg := fun _ => 17 }
      else
        { code := [(2,.atomic 1 .workgroup dst relaxed (some 3) .load),(3,.fence dst acq)] } }

def handoff (src dst : Scope) : Option (UInt32 × Nat) :=
  (run (messagePassing src dst) [(0,0),(0,0),(1,0),(1,0)]).map fun w =>
    let t := w.threads (1,0)
    (t.reg 3, t.seen .workgroup (0,0))

/-- #tooth A subgroup fence on either side cannot carry the producer's
ordinary writes to another wave. -/
theorem tooth_scope_handoff :
    handoff .workgroup .workgroup = some (17,9) ∧
    handoff .subgroup .workgroup = some (17,0) ∧
    handoff .workgroup .subgroup = some (17,0) := by decide

theorem ballot_elect_execution :
    let w := duo [(0,.group 4 .elect),(1,.group 5 (.ballot 4)),
      (2,.group 6 (.count .exclusiveScan 5)),(3,.group 7 (.count .reduce 5))]
    (run w [(0,0),(0,1),(0,0),(0,1)]).map (fun u =>
      ((u.threads (0,0)).reg 4,(u.threads (0,1)).reg 4,(u.threads (0,1)).reg 6,
        (u.threads (0,0)).reg 7)) = some (1,0,1,1) := by decide

/-- #tooth Swapping signed and unsigned comparisons, or using a failed CAS
as a write, changes observable words. -/
theorem tooth_atomic_values :
    let regs := fun x : Id => if x = 2 then (99 : UInt32) else 7
    Atomic.modify regs 7 (.cas syncScratch 2 3) = some 99 ∧
    Atomic.modify regs 8 (.cas syncScratch 2 3) = none ∧
    Atomic.modify regs 0xffffffff .inc = some 0 ∧ Atomic.modify regs 0 .dec = some 0xffffffff ∧
    Binary.sMin.eval 0xffffffff 1 = 0xffffffff ∧ Binary.uMin.eval 0xffffffff 1 = 1 ∧
    Binary.sMax.eval 0xffffffff 1 = 1 ∧ Binary.uMax.eval 0xffffffff 1 = 0xffffffff ∧
    Binary.exchange.eval 5 4 = 4 ∧ Binary.iSub.eval 5 4 = 1 ∧
    Binary.and.eval 5 6 = 4 ∧ Binary.or.eval 5 6 = 7 ∧ Binary.xor.eval 5 6 = 3 := by decide

#trjitt_verify_axioms tooth_scope_handoff
#trjitt_verify_axioms ballot_elect_execution
#trjitt_verify_axioms tooth_atomic_values

end Sinter.Gpu.SpirvAtomics
