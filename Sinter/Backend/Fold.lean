/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.CodeBuf

/-! Structural keys for procedure folding, shared with the layout proofs. -/
set_option autoImplicit false
namespace Sinter.Core.Layout
open Sinter.Backend

/-- Input buffers are complete procedures emitted at local origin zero.
    Only whole, address-insensitive procedures without observations are eligible.
    Normalize private block owners, retain global function IDs. -/
inductive Ref where
  | call (fn : Nat)
  | localBlock (index : Nat)
  deriving DecidableEq, Hashable

inductive Kind where
  | rel32 | table32 (base : Nat) | imm26 (op : UInt32) | imm19 (op : UInt32)
  deriving DecidableEq, Hashable

structure Patch where
  offset : Nat
  target : Ref
  kind : Kind
  deriving DecidableEq, Hashable

structure Key where
  bytes : List UInt8
  refs : List Patch
  labels : List Nat
  deriving DecidableEq, Hashable

def normalizedRefs (owner : Nat) (b : CodeBuf) (labels : List Nat)
    (target : Nat → Nat := id) : Option (List Patch) := do
  guard (b.obs.isEmpty && b.size > 0 && labels.all (· < b.size))
  let labelCount := labels.length
  let mut stop := 0
  let mut refs := Array.emptyWithCapacity b.fixups.size
  for f in b.fixups do
    guard (stop ≤ f.offset && f.offset + 4 ≤ b.size)
    stop := f.offset + 4
    let dst ← match f.target with
      | .func i => pure (Ref.call (target i))
      | .block i j => do
        guard (i == owner && j < labelCount)
        pure (.localBlock j)
    let k ← match f.kind with
      | .rel32 => pure Kind.rel32
      | .table32 base => pure (.table32 base)
      | .imm19 op => do
        guard (op &&& 0x00ffffe0 == 0)
        pure (.imm19 op)
      | .imm26 op => do
        guard (op &&& 0x03ffffff == 0)
        pure (.imm26 op)
    refs := refs.push (Patch.mk f.offset dst k)
  return refs.toList

/-- Each row names the earliest procedure with the same bytes, local
layout, calling convention, observations and relocation sites. Callees
are kept separately, in relocation order. Split a class whenever any
callee lands in a different class, including across forward and cyclic
edges. Never publish a partition that is still changing. -/
def refineCalls (shapes : Array Nat) (calls : Array (List Nat)) : Array Nat := Id.run do
  let mut owners := shapes
  -- Bound the cost for long chains of nearly identical procedures.
  -- Only mismatches need a new key or an entry in the split table.
  for _ in [:8] do
    let mut next := owners
    let mut split : Std.HashMap (Nat × List Nat) Nat := {}
    for i in [:owners.size] do
      let rep := owners[i]!
      if rep == i then continue
      let target := fun j => owners[j]?.getD j
      let ids := calls[i]!.map target
      if ids == calls[rep]!.map target then continue
      let key := (rep,ids)
      if let some j := split[key]? then
        next := next.set! i j
      else
        split := split.insert key i
        next := next.set! i i
    if split.isEmpty then return owners
    owners := next
  -- Conservative fallback. Only self references and already proven
  -- aliases can change a key here. Forward targets retain their IDs.
  let mut exact := Array.emptyWithCapacity shapes.size
  let mut seen : Std.HashMap (Nat × List Nat) Nat := {}
  for i in [:shapes.size] do
    let ids := calls[i]!.map fun j => if i == j then 0 else 1 + exact[j]?.getD j
    let key := (shapes[i]!,ids)
    let rep := seen.getD key i
    if rep == i then seen := seen.insert key i
    exact := exact.push rep
  return exact

def normalize (owner : Nat) (b : CodeBuf) (labels : List Nat) : Option Key := do
  return ⟨b.bytes.data.toList,← normalizedRefs owner b labels,labels⟩

def Patch.place (pc owner : Nat) (f : Patch) : Fixup :=
  ⟨pc + f.offset,
    match f.target with
    | .call i => .func i
    | .localBlock j => .block owner j,
    match f.kind with
    | .rel32 => .rel32
    | .table32 base => .table32 (pc + base)
    | .imm19 op => .imm19 op
    | .imm26 op => .imm26 op⟩

def offset (k : Key) : List Key → Nat
  | [] => 0
  | h :: t => if k = h then 0 else h.bytes.length + offset k t

def entries (keys : List Key) := (keys.map (fun k => offset k keys.eraseDups)).toArray

def blocks (keys : List Key) := (keys.map fun k =>
  (k.labels.map (offset k keys.eraseDups + ·)).toArray).toArray

def appendKey (keys : List Key) (b : CodeBuf) (k : Key) : CodeBuf :=
  { bytes := b.bytes ++ ⟨k.bytes.toArray⟩
    fixups := b.fixups ++ (k.refs.map (Patch.place b.size (keys.idxOf k))).toArray }

def pack (keys : List Key) : CodeBuf :=
  keys.eraseDups.foldl (appendKey keys) (CodeBuf.empty 0)

def link (keys : List Key) := (pack keys).resolve (entries keys) (blocks keys)

structure Folded where
  code : CodeBuf
  addresses : Array Nat
  saved : Nat

def foldIdenticalProcs (procs : Array (CodeBuf × List Nat)) : Option Folded := do
  let keys ← procs.toList.zipIdx.mapM fun ((b,labels),i) => normalize i b labels
  let out ← link keys
  return ⟨out,entries keys,(keys.map (·.bytes.length)).sum - out.size⟩

end Sinter.Core.Layout
