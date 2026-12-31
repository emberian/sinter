/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.NatLoopUnswitch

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
  | ⟨x,ps,b,i,l,o⟩, ⟨y,qs,c,j,m,p⟩ => do
    let ⟨h⟩ ← same x y
    let ⟨k⟩ ← same ps qs
    let ⟨e⟩ ← same i j
    let ⟨f⟩ ← same l m
    let ⟨u⟩ ← same o p
    let ⟨g⟩ ← sameExp 65536 b c
    return ⟨by cases h; cases k; cases e; cases f; cases u; cases g; rfl⟩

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
abbrev SSA := Saved Sinter.Core.NatLoopUnswitch.lowerWithOrigins

structure Store where
  rcRows : Array (Option RC) := #[]
  ssaRows : Array (Option SSA) := #[]
  rcHits : Nat := 0
  ssaHits : Nat := 0
  origins : Array LoopOrigins := #[]

/-- The CLI supplies maps proved equal to the sequential ones before
using the lowering result as a heap origin. -/
structure Schedule where
  map : {α β : Type} → (α → β) → List α → List β := fun {_ _} => List.map

private def rcRow (old : Store) (keep : String → Bool) (a : CallTable)
    (budget : AnfFunDecl → Nat) (item : AnfFunDecl × Nat) : Option RC × Bool × AnfFunDecl :=
  let (d,i) := item
  let fuel := budget d
  if !keep d.name then (none,false,rc a fuel d) else
  let hit := old.rcRows[i]?.join.bind (·.get? a fuel d)
  let result := match hit with
    | some saved => saved
    | none => ⟨rc a fuel d,rfl⟩
  (some ⟨d,fuel,a,result.val,result.property⟩,hit.isSome,result.val)

def compileRC (old : Store) (keep : String → Bool) (ds : List AnfFunDecl)
    (budget : AnfFunDecl → Nat) (schedule : Schedule := {}) : Store × List AnfFunDecl := Id.run do
  let a := (shareTable old.rcRows (CallTable.make ds)).val
  if !ds.any (fun d => keep d.name) then
    let out := schedule.map (fun d => rc a (budget d) d) ds
    return ({rcRows := Array.replicate ds.length none},out)
  let mut rows := #[]
  let mut hits := 0
  let mut out := #[]
  for (row,hit,d) in schedule.map (rcRow old keep a budget) ds.zipIdx do
    rows := rows.push row
    if hit then hits := hits+1
    out := out.push d
  return ({rcRows := rows, rcHits := hits},out.toList)

def step (old : Store) (keep : String → Bool) (next : Store) (a : CallTable)
    (c : LowerContext) (d : AnfFunDecl) : Store × SinterFunc × ClosedTable :=
  if keep d.name then
    let hit := old.ssaRows[c.self]?.join.bind (·.get? a c d)
    let result := match hit with
      | some saved => saved
      | none => ⟨Sinter.Core.NatLoopUnswitch.lowerWithOrigins a c d,rfl⟩
    let row : SSA := ⟨d,c,a,result.val,result.property⟩
    ({next with ssaRows := next.ssaRows.push (some row)
                origins := next.origins.push result.val.1
                ssaHits := if hit.isSome then next.ssaHits+1 else next.ssaHits},result.val.2)
  else
    let (os,out) := Sinter.Core.NatLoopUnswitch.lowerWithOrigins a c d
    ({next with ssaRows := next.ssaRows.push none, origins := next.origins.push os},out)

-- Before the pool fills, only a literal or a box/array with no variable
-- fields can start a new chain of closed children in this procedure.
mutual
private def mayIntern : AnfExp → Bool
  | .letVal _ (.runtimeCall (.natLiteral _) _) _ _ => true
  | .letVal _ (.runtimeCall (.literal (_::_)) []) _ _ => true
  | .letVal _ (.ctorBox _ xs) b _ | .letVal _ (.mkArray xs) b _ =>
    (!xs.isEmpty && xs.all (fun | .scalar _ => true | _ => false)) || mayIntern b
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => mayIntern b
  | .ifScalar _ a b | .jp _ _ a b => mayIntern a || mayIntern b
  | .cases _ as d => armsMayIntern as || (match d with | some b => mayIntern b | none => false)
  | _ => false
private def armsMayIntern : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => mayIntern b || armsMayIntern as
end

private abbrev Output := Store × SinterFunc × ClosedTable

/-- Assign the exact incoming constant pool to each row in source order.
Only potential publishers need to run during planning. Once full the
pool is immutable. Validate every prediction at commit so that a new
kind of literal cannot give a later row a stale address or cache key. -/
def lowerRows (schedule : Schedule) (old : Store) : LowerRows Store :=
  fun run initial calls context ds => Id.run do
    let calls := (shareTable old.ssaRows calls).val
    let mut table : ClosedTable := []
    let mut full := false
    let mut jobs : Array (LowerContext × AnfFunDecl × Option Output) := #[]
    for (d,i) in ds do
      let c := context table d i
      if !full && c.enabled && c.runtimeSize > runtimeTransferIdx.toNat && mayIntern d.body then
        let out := run {} calls c d
        table := out.2.2
        full := decide (table.length ≥ closedCapacity)
        jobs := jobs.push (c,d,some out)
      else
        jobs := jobs.push (c,d,none)
    let work := fun (item : LowerContext × AnfFunDecl × Option Output) =>
      let (c,d,ready) := item
      (c,d,match ready with | some out => out | none => run {} calls c d)
    let mut st := initial
    let mut fs := []
    let mut actual : ClosedTable := []
    for (c,d,out) in schedule.map work jobs.toList do
      let (row,fn,next) := if withPtrEq c.table actual (fun _ => decide (c.table = actual))
          (by intro h; exact decide_eq_true h) then out else run {} calls {c with table := actual} d
      actual := next
      st := {st with ssaRows := st.ssaRows ++ row.ssaRows, ssaHits := st.ssaHits + row.ssaHits,
                     origins := st.origins ++ row.origins}
      fs := fn :: fs
    return (st,fs,actual)

end Sinter.Frontend.UnitLower
