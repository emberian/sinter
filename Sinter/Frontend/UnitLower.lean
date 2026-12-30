/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.TmcAndLayout

/-! Resident, proof-carrying procedure compilation. The RC and SSA
transitions consume call stubs. Their results cannot be constructed by
decoding an unchecked blob of SSA. -/
set_option autoImplicit false
namespace Sinter.Frontend.UnitLower
open Sinter.Ir Sinter.Perceus Sinter.Perceus.LowerM

deriving instance DecidableEq for FieldLayout

private abbrev Same {α : Type} (x y : α) := Option (PLift (x = y))

private def same {α : Type} [DecidableEq α] (x y : α) : Same x y :=
  if h : x = y then some ⟨h⟩ else none

-- Nested mutual ANF has no derived DecidableEq. Failure, including
-- exhaustion of the comparison budget, merely takes the ordinary path.
mutual
private def sameExp : Nat → (a b : AnfExp) → Same a b
  | 0, _, _ => none
  | _+1, .ret x, .ret y => do
    let ⟨h⟩ ← same x y
    return ⟨by cases h; rfl⟩
  | n+1, .letVal x r b u, .letVal y s c w => do
    let ⟨hu⟩ ← same u w
    let ⟨h⟩ ← same (x,r) (y,s)
    let ⟨e⟩ ← sameExp n b c
    return ⟨by cases hu; cases Prod.mk.inj h with | intro u v => cases u; cases v; cases e; rfl⟩
  | n+1, .dup x b, .dup y c
  | n+1, .drop x b, .drop y c
  | n+1, .dropReuse x b, .dropReuse y c => do
    let ⟨h⟩ ← same x y
    let ⟨e⟩ ← sameExp n b c
    return ⟨by cases h; cases e; rfl⟩
  | n+1, .reset x s i xs b, .reset y t j ys c => do
    let ⟨h⟩ ← same x y
    let ⟨k⟩ ← same s t
    let ⟨l⟩ ← same i j
    let ⟨m⟩ ← same xs ys
    let ⟨e⟩ ← sameExp n b c
    return ⟨by cases h; cases k; cases l; cases m; cases e; rfl⟩
  | n+1, .cases x xs b, .cases y ys c => do
    let ⟨h⟩ ← same x y
    let ⟨k⟩ ← sameAlts n xs ys
    let ⟨e⟩ ← sameDefault n b c
    return ⟨by cases h; cases k; cases e; rfl⟩
  | n+1, .ifScalar x a b, .ifScalar y c d => do
    let ⟨h⟩ ← same x y
    let ⟨k⟩ ← sameExp n a c
    let ⟨e⟩ ← sameExp n b d
    return ⟨by cases h; cases k; cases e; rfl⟩
  | n+1, .jp x xs a b, .jp y ys c d => do
    let ⟨h⟩ ← same x y
    let ⟨l⟩ ← same xs ys
    let ⟨k⟩ ← sameExp n a c
    let ⟨e⟩ ← sameExp n b d
    return ⟨by cases h; cases l; cases k; cases e; rfl⟩
  | _+1, .jmp x xs, .jmp y ys
  | _+1, .tailCall x xs, .tailCall y ys => do
    let ⟨h⟩ ← same x y
    let ⟨l⟩ ← same xs ys
    return ⟨by cases h; cases l; rfl⟩
  | _, _, _ => none

private def sameAlts : Nat → (a b : List AnfAlt) → Same a b
  | _, [], [] => some ⟨rfl⟩
  | n+1, .mk t s xs b :: as, .mk u r ys c :: bs => do
    let ⟨h⟩ ← same t u
    let ⟨k⟩ ← same s r
    let ⟨l⟩ ← same xs ys
    let ⟨e⟩ ← sameExp n b c
    let ⟨m⟩ ← sameAlts n as bs
    return ⟨by cases h; cases k; cases l; cases e; cases m; rfl⟩
  | _, _, _ => none

private def sameDefault : Nat → (a b : Option AnfExp) → Same a b
  | _, none, none => some ⟨rfl⟩
  | n+1, some b, some c => do
    let ⟨h⟩ ← sameExp n b c
    return ⟨by cases h; rfl⟩
  | _, _, _ => none
end

def sameDecl : (a b : AnfFunDecl) → Same a b
  | ⟨x,ps,b,i,l⟩, ⟨y,qs,c,j,m⟩ => do
    let ⟨h⟩ ← same x y
    let ⟨k⟩ ← same ps qs
    let ⟨e⟩ ← same i j
    let ⟨f⟩ ← same l m
    let ⟨g⟩ ← sameExp 65536 b c
    return ⟨by cases h; cases k; cases e; cases f; cases g; rfl⟩

structure Saved {C V : Type} (run : CallTable → C → AnfFunDecl → V) where
  input : AnfFunDecl
  context : C
  calls : CallTable
  output : V
  valid : output = run calls context input

/-- Intern one ABI vector per round. Both the identity shortcut and
the structural fallback return the very same equality witness. -/
private def sameTable (a b : CallTable) : Same a b :=
  if h : withPtrEq a b (fun _ => decide (a.abis = b.abis)) (by rintro rfl; simp) then
    some ⟨CallTable.ext (of_decide_eq_true h)⟩
  else none

def shareTable {C V} {run : CallTable → C → AnfFunDecl → V}
    (rows : Array (Option (Saved run))) (a : CallTable) : {x // x = a} := Id.run do
  for r in rows do
    if let some row := r then
      if let some ⟨h⟩ := sameTable row.calls a then return ⟨row.calls,h⟩
      break
  return ⟨a,rfl⟩

def Saved.get? {C V} [DecidableEq C] {run : CallTable → C → AnfFunDecl → V}
    (row : Saved run) (a : CallTable) (c : C) (d : AnfFunDecl) :
    Option {x // x = run a c d} := do
  let ⟨hc⟩ ← same row.context c
  let ⟨hd⟩ ← sameDecl row.input d
  let ⟨ha⟩ ← sameTable row.calls a
  return ⟨row.output, by rw [← ha, ← hc, ← hd]; exact row.valid⟩

def rc (a : CallTable) (budget : Nat) (d : AnfFunDecl) :=
  compileDeclWith (indexDecls a.stubs) d budget (eraseScalarRc := true)

abbrev RC := Saved rc
abbrev SSA := Saved (lowerOneWithOrigins Scalar.fuse Tmc.eligible)

structure Store where
  rcRows : Array (Option RC) := #[]
  ssaRows : Array (Option SSA) := #[]
  rcHits : Nat := 0
  ssaHits : Nat := 0
  origins : Array LoopOrigins := #[]

def compileRC (old : Store) (keep : String → Bool) (ds : List AnfFunDecl)
    (budget : AnfFunDecl → Nat) : Store × List AnfFunDecl := Id.run do
  let a := (shareTable old.rcRows (CallTable.make ds)).val
  let mut rows := #[]
  let mut hits := 0
  let mut out := #[]
  for d in ds do
    let fuel := budget d
    unless keep d.name do
      out := out.push (rc a fuel d)
      rows := rows.push none
      continue
    let hit := old.rcRows[rows.size]?.join.bind (·.get? a fuel d)
    if hit.isSome then hits := hits+1
    let result := match hit with
      | some saved => saved
      | none => ⟨rc a fuel d,rfl⟩
    out := out.push result.val
    rows := rows.push (some (⟨d,fuel,a,result.val,result.property⟩ : RC))
  return ({rcRows := rows, rcHits := hits},out.toList)

def step (old : Store) (keep : String → Bool) (next : Store) (a : CallTable)
    (c : LowerContext) (d : AnfFunDecl) : Store × SinterFunc × ClosedTable :=
  if keep d.name then
    let hit := old.ssaRows[c.self]?.join.bind (·.get? a c d)
    let result := match hit with
      | some saved => saved
      | none => ⟨lowerOneWithOrigins Scalar.fuse Tmc.eligible a c d,rfl⟩
    let row : SSA := ⟨d,c,a,result.val,result.property⟩
    ({next with ssaRows := next.ssaRows.push (some row)
                origins := next.origins.push result.val.1
                ssaHits := if hit.isSome then next.ssaHits+1 else next.ssaHits},result.val.2)
  else
    let (os,out) := lowerOneWithOrigins Scalar.fuse Tmc.eligible a c d
    ({next with ssaRows := next.ssaRows.push none, origins := next.origins.push os},out)

end Sinter.Frontend.UnitLower
