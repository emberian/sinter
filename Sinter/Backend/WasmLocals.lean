/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.Wasm
import Sinter.Refine.BitSet

/-! Typed local reuse in large structured bodies. Interval endpoints
are numbered in reverse instruction order. A loop-carried local spans
the entire loop, even if its last textual use precedes its first write.
Parameters keep their original ABI indices. -/
set_option autoImplicit false
namespace Sinter.Backend.WasmLocals
open Sinter.Frontend.Wasm

private structure Range where
  lo : Nat
  hi : Nat
  deriving Inhabited

open Sinter.Refine
variable {w : Nat}

-- Local indices are Nat, including indices above the UInt16 SSA range.
@[inline] private def lane (i : Nat) : Fin 64 := ⟨i % 64,Nat.mod_lt _ (by decide)⟩

@[inline] private def update (a : BitSet w) (i : Nat) (on : Bool) :=
  if h : i / 64 < w then
    let x := a.word _ h
    let mask := Word.mask (lane i)
    a.put _ h (if on then x ||| mask else x &&& ~~~mask)
  else a

private structure Scan (w : Nat) where
  ranges : Array (Option Range)
  pos : Nat := 0
  live : BitSet w

private def touch (s : Scan w) (i start : Nat) : Scan w :=
  let span := match s.ranges[i]! with
    | some old => Range.mk (min start old.lo) s.pos
    | none => Range.mk start s.pos
  {s with ranges := s.ranges.set! i (some span)}

private def extend (s : Scan w) (start : Nat) : Scan w := Id.run do
  let mut out := s
  for i in [:s.ranges.size] do
    if h : i / 64 < w then
      if BitSet.test (s.live.word _ h) (lane i) then out := touch out i start
  return out

/-- Backward transfer through the structured label stack. For a loop
the transfer has form gen ∪ (backedge ∩ preserved). Its least fixed
point is gen, obtained by starting the backedge at the empty set. -/
private def scan : Nat → List (BitSet w) → Scan w → List WasmInstr → Option (Scan w)
  | 0,_,_,_ => none
  | n+1,ls,s,body => do
    let mut s := s
    for op in body.reverse do
      s := {s with pos := s.pos + 1}
      match op with
      | .localGet i => s := {(touch s i s.pos) with live := update s.live i true}
      | .localSet i | .localTee i =>
        s := {(touch s i s.pos) with live := update s.live i false}
      | .br d => s := {s with live := ls[d]!}
      | .brIf d => s := {s with live := s.live.union ls[d]!}
      | .brTable ds d =>
        s := {s with live := ds.foldl (fun x i => x.union ls[i]!) ls[d]!}
      | .unreachable | .ret | .returnCall .. | .returnCallIndirect .. => s := {s with live := .empty w}
      | .block _ b => s ← scan n (s.live::ls) s b
      | .loop _ b =>
        let start := s.pos
        s ← scan n (.empty w::ls) s b
        s := extend s start
      | .ifElse _ y z =>
        let cont := s.live
        let a ← scan n (cont::ls) s y
        let b ← scan n (cont::ls) {a with live := cont} z
        s := {b with live := a.live.union b.live}
      | _ => pure ()
    return s

private def rename (map : Array Nat) : Nat → List WasmInstr → Option (List WasmInstr)
  | 0,_ => none
  | k+1,body => body.mapM fun op => do
    match op with
    | .localGet i => return .localGet map[i]!
    | .localSet i => return .localSet map[i]!
    | .localTee i => return .localTee map[i]!
    | .block t b => return .block t (← rename map k b)
    | .loop t b => return .loop t (← rename map k b)
    | .ifElse t y z => return .ifElse t (← rename map k y) (← rename map k z)
    | _ => return op

def compact (arity : Nat) (fn : WasmFunc) : Option WasmFunc := do
  let count := arity + fn.locals.length
  let initial := BitSet.empty ((count + 63) / 64)
  let s ← scan 65 [initial] ⟨Array.replicate count none,0,initial⟩ fn.body
  let ranges := (extend s s.pos).ranges
  let used := fn.locals.zipIdx.filterMap fun (t,i) =>
    ranges[arity+i]!.map fun span => (span,t,arity+i)
  let mut pool : Array (WasmTy × Nat) := #[]
  let mut map := (List.range count).toArray
  for (span,t,i) in used.mergeSort (fun a b => a.1.lo ≤ b.1.lo) do
    let j := pool.findIdx fun (u,stop) => t == u && stop < span.lo
    map := map.set! i (arity+j)
    pool := if j == pool.size then pool.push (t,span.hi) else pool.set! j (t,span.hi)
  return {fn with locals := pool.toList.map Prod.fst, body := ← rename map 65 fn.body}

end Sinter.Backend.WasmLocals
