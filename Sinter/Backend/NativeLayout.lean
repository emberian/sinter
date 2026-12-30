/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RegAlloc

/-! Shared layout for ordinary native emission and replay of external witnesses. -/
set_option autoImplicit false
namespace Sinter.Cert
open Sinter.Ir Sinter.Backend

structure ReplayedBody where
  entry : Nat
  arity : UInt8
  offsets : Array Nat
  points : List ObserveEntry
  chunks : List (List UInt8)
  deriving DecidableEq

structure NativeLayout where
  cursor : Nat := 0
  revChunks : List (List UInt8) := []
  obsRev : List ObserveEntry := []
  -- Complete, independently replayed heap bodies and their live maps.
  bodies : List ReplayedBody := []
  deriving DecidableEq

def NativeLayout.bytes (l : NativeLayout) : List UInt8 := l.revChunks.reverse.flatten

def NativeLayout.push (l : NativeLayout) (e : Encoding) : NativeLayout :=
  { l with cursor := l.cursor + e.length, revChunks := e.view :: l.revChunks }

structure Templates where
  plan : AllocPlan
  entry : Nat
  offsets : Array Nat
  alignment : Nat
  prologue : Encoding
  body : Nat → SinterSlot → Option Encoding
  term : Nat → Nat → SinterSlot → Option Encoding
  physical : RegLoc → PhysLoc

def layoutFunc (fn : SinterFunc) (t : Templates) (start : NativeLayout)
    (windows := fn.blockSlices) :
    Option NativeLayout := do
  guard (start.cursor == t.entry && t.entry % t.alignment == 0 &&
    t.prologue.length % t.alignment == 0 && t.offsets.size == fn.blocks.size)
  let slices ← windows
  let (out, stop) ← (List.range fn.blocks.size).foldlM
      (init := (start.push t.prologue, 0)) fun (cur, first) bi => do
    let blk ← fn.blocks[bi]?
    let offset ← t.offsets[bi]?
    guard (offset == cur.cursor && blk.startOp.toNat == first)
    let slots ← slices[bi]?
    let term ← slots.getLast?
    let (body, _) ← (slots.take (slots.length - 1)).foldlM
        (init := (cur, first)) fun (l, pc) sl => do
      guard (slotSupportedNative sl)
      let bytes ← t.body l.cursor sl
      guard (bytes.length % t.alignment == 0)
      let next := l.push bytes
      match sl with
      | .observePt id _ =>
        guard (bi < 65536 && l.cursor < 4294967296)
        -- The allocation check ties liveAtObs to the recomputed CFG live sets.
        let (_, _, _, live) ← t.plan.liveAtObs.find? fun (i, b, p, _) =>
          i == id && b.toNat == bi && p.toNat == pc
        let row : ObserveEntry :=
          ⟨id, bi.toUInt16, pc.toUInt32, l.cursor.toUInt32,
            (live.map fun (r, loc) => (r, t.physical loc)).toArray⟩
        pure ({ next with obsRev := row :: l.obsRev }, pc + 1)
      | _ => pure (next, pc + 1)
    guard (slotSupportedNative term)
    let endBytes ← t.term bi body.cursor term
    guard (endBytes.length % t.alignment == 0)
    pure (body.push endBytes, blk.endOp.toNat)
  guard (stop == fn.numOps.toNat)
  pure out

/-- Replay duplicates from their claimed entry with the final call map.
    An alias must match a complete earlier procedure, including its block
    boundaries and arity. The canonical bytes occur exactly once in text. -/
def layoutPrivate (fn : SinterFunc) (t : Templates) (start : NativeLayout)
    (windows : Option (Array (List SinterSlot))) : Option NativeLayout := do
  let part ← layoutFunc fn t { cursor := t.entry } windows
  if t.entry == start.cursor then
    let bodies := ReplayedBody.mk t.entry fn.arity t.offsets part.obsRev part.revChunks :: start.bodies
    return { cursor := part.cursor, revChunks := part.revChunks ++ start.revChunks,
             obsRev := part.obsRev ++ start.obsRev, bodies }
  guard (decide (t.entry < start.cursor))
  let ⟨_,arity,labels,points,chunks⟩ ← start.bodies.find? (·.entry == t.entry)
  guard (arity == fn.arity && labels == t.offsets && points == part.obsRev &&
    chunks.reverse.flatten == part.bytes)
  return {start with obsRev := part.obsRev ++ start.obsRev}

def withReplay (ir : SinterModule) (fetch : Nat → SinterFunc → ReplayData)
    (i : Nat) (k : SinterFunc → ReplayData → Option NativeLayout) : Option NativeLayout := do
  let f ← ir.funcs[i]?
  k f (fetch i f)

theorem withReplay_eq (ir : SinterModule) (cache : ModuleReplay ir) :
    withReplay ir cache.fetch = withReplay ir (fun _ => replayData) := by
  funext i k
  unfold withReplay
  cases h : ir.funcs[i]? with
  | none => rfl
  | some f => simp only [Option.bind_eq_bind, Option.bind_some, cache.fetch_eq h]

/-- Width pass. Only addresses and branch-width choices survive this pass.
The second pass writes each byte with all call and block targets available. -/
structure AddressRow where
  entry : Nat
  offsets : Array Nat
  widths : Array (Bool × Bool)
  deriving Inhabited

structure Sizing where
  setup : Nat
  body : Nat → SinterSlot → Option Encoding
  term : Nat → Array Nat → Nat → SinterSlot → Option (Encoding × Bool × Bool)

def measure (m : SinterModule) (plans : Array AllocPlan)
    (size : SinterFunc → AllocPlan → DecodedFunc → Sizing) (limit : Nat) :
    Option (Array AddressRow) := do
  let mut rows := #[]
  let mut pc := 0
  for i in List.range m.funcs.size do
    let fn ← m.funcs[i]?
    let plan ← plans[i]?
    let data ← decodeNative fn
    let t := size fn plan data
    let entry := pc
    pc := pc + t.setup
    let mut offsets := #[]
    let mut widths := #[]
    for bi in List.range data.blocks.size do
      offsets := offsets.push pc
      let slots ← data.blocks[bi]?
      for k in List.range (slots.size - 1) do
        let bytes ← t.body pc (← slots[k]?)
        pc := pc + bytes.length
      let (bytes,a,b) ← t.term bi offsets pc (← slots.back?)
      pc := pc + bytes.length
      widths := widths.push (a,b)
    guard (pc ≤ limit)
    rows := rows.push ⟨entry,offsets,widths⟩
  return rows

end Sinter.Cert
