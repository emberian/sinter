/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.RcSound
import Sinter.Backend.RegAlloc
import Sinter.Runtime.IncineratorGc

/-! Executable performance contracts. A rejected request carries the
offending binding, token, register or slot, and the source function. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Sinter.Hints
open Sinter.Perceus Sinter.Backend Sinter.Ir
open Sinter.Runtime.IncineratorGc

inductive PerfCause where
  | freshCtor (tag : UInt16)
  | freshPap (target : Nat)
  | mayAllocate (rhs : AnfRhs)
  | shared (aliasVar : AnfVar)
  | noUniqueOwner
  | badArity (expected actual : Nat)
  | missingToken
  | duplicateToken
  | unusedToken
  | unsupportedControl
  | spill (limit : Nat) (loc : RegLoc)
  | frameSlots (limit actual : Nat)
  | invalidColdBlock (block : Nat)
  | scratchEscape (addr : HeapAddr)
  | invalidCell (addr : HeapAddr)
  | depthExceeded (addr : HeapAddr)
  | unpinned (slot : Nat)
  deriving DecidableEq, Repr

inductive Subject where
  | anf (x : AnfVar)
  | reg (r : VReg)
  | block (b : Nat)
  | slot (i : Nat)
  | frame
  deriving DecidableEq, Repr

structure PerfViolation where
  fn : String
  subject : Subject
  cause : PerfCause
  deriving DecidableEq, Repr

/-! ## Scratch lifetime

The segment owns a contiguous range of 2048 heap slots. Bulk clear writes
only the fixed metadata. The projected RcHeap is a denotational view, never
built by the clear operation. A cleared allocation bit hides stale storage. -/

structure ScratchPhase where
  base : HeapAddr
  seg : Segment
  backing : RcHeap

namespace ScratchPhase

def localSlot (p : ScratchPhase) (i : HeapAddr) : Bool :=
  p.base ≤ i && i < p.base + 2048

def clear (p : ScratchPhase) : ScratchPhase := { p with seg := Segment.empty }

def heap (p : ScratchPhase) : RcHeap :=
  { p.backing with cells := Array.ofFn fun i : Fin p.backing.cells.size =>
      if p.localSlot i.val && !p.seg.isAllocated (i.val - p.base) then .free
      else p.backing.cells[i] }

/-- Three 2048-bit planes, sixteen 128-bit stores per plane. No payload scan. -/
theorem clear_metadata (p : ScratchPhase) :
    p.clear.seg.allocWords = Array.replicate 32 0 ∧
    p.clear.seg.markWords = Array.replicate 32 0 ∧
    p.clear.seg.perceusOwnedWords = Array.replicate 32 0 ∧
    p.clear.seg.fullSummary = 0 ∧ p.clear.backing = p.backing :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem cleared_free (p : ScratchPhase) (i : HeapAddr) (hi : p.localSlot i = true) :
    p.clear.heap.getCell i = .free := by
  have empty : Segment.empty.isAllocated (i-p.base) = false := by
    simp [Segment.isAllocated, Segment.empty, Segment.ofWords, emptyWords, testSlot,
      word, Array.getElem?_replicate, bit]
    split <;> exact BitVec.getLsbD_zero
  simp [RcHeap.getCell, heap, clear, localSlot] at hi ⊢
  simp [hi, empty]

private theorem outside (p : ScratchPhase) (i : HeapAddr) (hi : p.localSlot i = false) :
    p.clear.heap.getCell i = p.heap.getCell i := by
  have hc : p.clear.localSlot i = false := hi
  simp [RcHeap.getCell, heap, hc, hi, show p.clear.backing = p.backing from rfl]

/-- Traverse the certified exit graph before permitting clearance. A
promoted root with a stale child is just as unsafe as a direct escape.
Fuel bounds graph depth, with refusal on exhaustion or a dead cell. -/
def leak (p : ScratchPhase) : Nat → RcVal → Option PerfCause
  | _, .scalar _ => none
  | 0, .ptr a => some (.depthExceeded a)
  | k+1, .ptr a =>
    if p.localSlot a then some (.scratchEscape a)
    else
      match p.heap.getCell a with
      | .live (rc+1) payload => payload.childVals.findSome? (p.leak k)
      | _ => some (.invalidCell a)

def check (p : ScratchPhase) (fn : String) (x : AnfVar) (depth : Nat) (v : RcVal) :
    Except PerfViolation Unit :=
  match p.leak depth v with
  | some e => .error ⟨fn,.anf x,e⟩
  | none => .ok ()

private theorem children {p : ScratchPhase} {k : Nat}
    (ih : ∀ {v pv}, ValRel p.heap v pv → p.leak k v = none → ValRel p.clear.heap v pv) :
    ∀ {vs ps}, ValRelList p.heap vs ps → vs.findSome? (p.leak k) = none →
      ValRelList p.clear.heap vs ps
  | _, _, .nil, _ => .nil
  | _, _, .cons hd tl, ok => by
    rw [List.findSome?] at ok
    split at ok <;> try contradiction
    rename_i h
    exact .cons (ih hd h) (children ih tl ok)

private theorem expand {p : ScratchPhase} {k a rc : Nat} {pl : ObjPayload}
    (ok : p.leak (k+1) (.ptr a) = none) (pos : rc ≥ 1)
    (cell : p.heap.getCell a = .live rc pl) :
    p.clear.heap.getCell a = .live rc pl ∧ pl.childVals.findSome? (p.leak k) = none := by
  rw [leak, cell] at ok
  cases hl : p.localSlot a
  · cases rc with
    | zero => omega
    | succ rc =>
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at ok
      exact ⟨(outside p a hl).trans cell,ok⟩
  · simp [hl] at ok

private theorem keep (p : ScratchPhase) (k : Nat) {v : RcVal} {pv : PureVal}
    (rel : ValRel p.heap v pv) (ok : p.leak k v = none) : ValRel p.clear.heap v pv := by
  induction k generalizing v pv with
  | zero =>
    cases rel with
    | scalar n => exact .scalar n
    | _ => simp [leak] at ok
  | succ k ih =>
    cases rel with
    | scalar n => exact .scalar n
    | ctor pos cell fields =>
      obtain ⟨after,safe⟩ := expand ok pos cell
      exact .ctor pos after (children ih fields safe)
    | pap pos cell caps =>
      obtain ⟨after,safe⟩ := expand ok pos cell
      exact .pap pos after (children ih caps safe)
    | array pos cell elems =>
      obtain ⟨after,safe⟩ := expand ok pos cell
      exact .array pos after (children ih elems safe)

theorem check_valRel (p : ScratchPhase) (fn : String) (x : AnfVar) (depth : Nat)
    {v : RcVal} {pv : PureVal} (rel : ValRel p.heap v pv)
    (ok : p.check fn x depth v = .ok ()) : ValRel p.clear.heap v pv := by
  unfold check at ok
  split at ok <;> try contradiction
  exact keep p depth rel (by assumption)

#trjitt_verify_axioms clear_metadata
#trjitt_verify_axioms cleared_free
#trjitt_verify_axioms check_valRel

def examplePhase : ScratchPhase :=
  { base := 3, seg := Segment.empty.setAllocated 0 (by decide) true
    backing := { cells := #[
      .live 1 (.ctor 4 [.ptr 1]), .live 1 (.array [.scalar 9]),
      .live 1 (.pap 6 2 [.ptr 3]), .live 1 (.array [.scalar 9])] } }

theorem copied_out :
    examplePhase.check "map" 7 0 (.scalar 42) = .ok () ∧
    examplePhase.check "map" 7 2 (.ptr 0) = .ok () ∧
    ValRel examplePhase.clear.heap (.ptr 0) (.ctor 4 [.array [.scalar 9]]) := by
  refine ⟨rfl, rfl, check_valRel _ "map" 7 2 ?_ rfl⟩
  exact .ctor (rc := 1) (fs := [.ptr 1]) (by decide) rfl
    (.cons (.array (rc := 1) (es := [.scalar 9]) (by decide) rfl
      (.cons (.scalar 9) .nil)) .nil)

/-- #tooth Both a direct escape and an escape through a closure fail
at the actual leaked address. The slot really was live before clearing. -/
theorem tooth_scratch :
    examplePhase.check "map" 7 2 (.ptr 3) = .error ⟨"map",.anf 7,.scratchEscape 3⟩ ∧
    examplePhase.check "map" 7 2 (.ptr 2) = .error ⟨"map",.anf 7,.scratchEscape 3⟩ ∧
    examplePhase.heap.getCell 3 = .live 1 (.array [.scalar 9]) ∧
    examplePhase.clear.heap.getCell 3 = .free := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms copied_out
#trjitt_verify_axioms tooth_scratch
end ScratchPhase

/-- Zero RC transfers ownership to tracing. An immortal must also be
pinned by the root set at *each* sweep, since sweeping clears marks. -/
def checkImmortal (fn : String) (h : Heap) (i : Nat) : Except PerfViolation Unit :=
  if h.seg.isAllocated i = true ∧ h.rc i = 0 ∧ h.seg.isOwned i = false ∧
      h.seg.isMarked i = true then .ok ()
  else .error ⟨fn,.slot i,.unpinned i⟩

theorem immortal_sound {fn : String} {h : Heap} {i : Nat} (ok : checkImmortal fn h i = .ok ()) :
    h.dup i = some h ∧ h.drop i = some h ∧ h.reset i = none ∧
    (sweepSegmentBitwise h.seg).isAllocated i = true := by
  unfold checkImmortal at ok
  split at ok <;> try contradiction
  rename_i all
  obtain ⟨live,z,shared,mark⟩ := all
  obtain ⟨d,r⟩ := Heap.shared_zero_writes live z
  refine ⟨d,r,by simp [Heap.reset,shared],?_⟩
  rw [sweepSegmentBitwise_preserves_perceus_and_marked _ _ (Segment.allocated_lt live)]
  simp [live,mark]

def pinned (b : Bool) : Heap :=
  { seg := (Segment.empty.setAllocated 0 (by decide) true).setMark 0 b }

/-- #tooth A zero count alone cannot keep a slot alive. -/
theorem tooth_unpinned :
    checkImmortal "rom" (pinned true) 0 = .ok () ∧
    checkImmortal "rom" (pinned false) 0 = .error ⟨"rom",.slot 0,.unpinned 0⟩ ∧
    (sweepSegmentBitwise (pinned false).seg).isAllocated 0 = false :=
  ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms immortal_sound
#trjitt_verify_axioms tooth_unpinned

/-! ## Allocation and fully in-place updates

A parameter being owned is insufficient for uniqueness. Entry facts carry
a proof for every heap and environment in the specialization's domain.
An unspecialized entry starts with no such facts. -/

def UniqueInput (h : RcHeap) (env : RcEnv) (x : AnfVar) : Prop :=
  ∃ a tag fs rest, env.consumeOwned x = .ok (.ptr a, rest) ∧
    h.getCell a = .live 1 (.ctor tag fs)

structure EntryOwnership where
  domain : RcHeap → RcEnv → Prop
  inhabited : ∃ h env, domain h env
  unique : List AnfVar
  valid : ∀ h env, domain h env → ∀ x ∈ unique, UniqueInput h env x

def unrestricted : EntryOwnership :=
  ⟨fun _ _ => True, ⟨{},{},trivial⟩, [], by simp⟩

namespace Allocation

structure Facts where
  unique : List AnfVar
  lost : List (AnfVar × AnfVar) := []
  holes : List (AnfVar × Nat) := []

def forget (s : Facts) (x : AnfVar) : Facts :=
  { s with unique := s.unique.filter (· != x), lost := s.lost.filter (·.1 != x) }

def consume (s : Facts) : AnfAtom → Facts
  | .scalar _ => s
  | .var x => forget s x

def takeHole (fn : String) (s : Facts) (r : AnfVar) (n : Nat) :
    Except PerfViolation Facts :=
  match s.holes.lookup r with
  | none => .error ⟨fn,.anf r,.missingToken⟩
  | some k =>
    if k = n then .ok { s with holes := s.holes.filter (·.1 != r) }
    else .error ⟨fn,.anf r,.badArity k n⟩

theorem takeHole_size {fn : String} {s t : Facts} {r n : Nat}
    (ok : takeHole fn s r n = .ok t) : s.holes.lookup r = some n ∧ t.holes.lookup r = none := by
  unfold takeHole at ok
  split at ok <;> try contradiction
  rename_i k found
  split at ok <;> try contradiction
  rename_i eq
  subst k
  cases ok
  refine ⟨found,?_⟩
  suffices ∀ xs : List (Nat × Nat), (xs.filter (·.1 != r)).lookup r = none from this _
  intro xs
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    obtain ⟨x,k⟩ := kv
    by_cases e : x = r
    · simp [e, ih]
    · have ne : (r == x) = false := by simp [Ne.symm e]
      simp [e,ih,List.lookup,ne]

/-- The accepted size class selects the actual in-place branch of the
Perceus heap machine, including its telemetry. -/
theorem reuse_sound {fn : String} {s t : Facts} {r k : Nat}
    (h : RcHeap) (a : HeapAddr) (tag : UInt16) (fields : List RcVal)
    (ok : takeHole fn s r fields.length = .ok t)
    (bind : s.holes.lookup r = some k) (live : h.getCell a = .reuseHole k) :
    ∃ out, h.reuseOrAllocCtor (.hole a k) tag fields = .ok (a,out) ∧
      out.freshAllocs = h.freshAllocs ∧ out.reuseHits = h.reuseHits + 1 := by
  have size := (takeHole_size ok).1
  rw [bind] at size
  cases size
  simp [RcHeap.reuseOrAllocCtor, live, RcHeap.setCell]
  split <;> simp

#trjitt_verify_axioms takeHole_size
#trjitt_verify_axioms reuse_sound

def bindRhs (fn : String) (s : Facts) (dst : AnfVar) (rhs : AnfRhs) :
    Except PerfViolation Facts :=
  let fresh := forget s dst
  match rhs with
  | .ctorBox tag _ => .error ⟨fn,.anf dst,.freshCtor tag⟩
  | .mkPap i _ _ => .error ⟨fn,.anf dst,.freshPap i⟩
  | .reuseCtor r _ fields => do
    let t ← takeHole fn fresh r fields.length
    let next := fields.foldl consume t
    return { next with unique := dst :: next.unique }
  | .atom (.var x) =>
    let rest := forget fresh x
    if s.unique.contains x then .ok { rest with unique := dst :: rest.unique }
    else
      match s.lost.lookup x with
      | some y => .ok { fresh with lost := (dst,y) :: (x,dst) :: fresh.lost }
      | none => .ok rest
  | .atom _ | .prim .. | .projField .. | .arrayLen .. | .arrayGet .. => .ok fresh
  | _ => .error ⟨fn,.anf dst,.mayAllocate rhs⟩

def finish (fn : String) (s : Facts) : Except PerfViolation Unit :=
  match s.holes with
  | [] => .ok ()
  | (r,_) :: _ => .error ⟨fn,.anf r,.unusedToken⟩

/- Branches start from the same incoming ownership facts. Every outgoing
path must discharge the same obligations. Opaque calls, join points and
copy-on-write operations require separate summaries and fail closed here. -/
mutual
def walk (fn : String) (fbip : Bool) (s : Facts) : AnfExp → Except PerfViolation Unit
  | .ret _ => finish fn s
  | .letVal dst rhs body => do
    let next ← bindRhs fn s dst rhs
    walk fn fbip next body
  | .dup x body =>
    let t := forget s x
    walk fn fbip { t with lost := (x,x) :: t.lost } body
  | .drop x body => walk fn fbip (forget s x) body
  | .reset r x k fields body =>
    if s.holes.any (·.1 == r) then .error ⟨fn,.anf r,.duplicateToken⟩
    else if fields.length != k then .error ⟨fn,.anf x,.badArity k fields.length⟩
    else if s.unique.contains x then
      let t := fields.foldl forget (forget s x)
      walk fn fbip { t with holes := (r,k) :: s.holes } body
    else
      match s.lost.lookup x with
      | some alias => .error ⟨fn,.anf x,.shared alias⟩
      | none => .error ⟨fn,.anf x,.noUniqueOwner⟩
  | .dropReuse r body =>
    if !s.holes.any (·.1 == r) then .error ⟨fn,.anf r,.missingToken⟩
    else if fbip then .error ⟨fn,.anf r,.unusedToken⟩
    else walk fn fbip {s with holes := s.holes.filter (·.1 != r)} body
  | .ifScalar _ yes no => do
    walk fn fbip s yes
    walk fn fbip s no
  | .cases _ alts other => do
    arms fn fbip s alts
    match other with
    | none => .ok ()
    | some e => walk fn fbip s e
  | .tailCall i _ | .jp i .. | .jmp i _ => .error ⟨fn,.block i,.unsupportedControl⟩

def arms (fn : String) (fbip : Bool) (s : Facts) : List AnfAlt → Except PerfViolation Unit
  | [] => .ok ()
  | .mk _ _ vars body :: rest => do
    walk fn fbip (vars.foldl forget s) body
    arms fn fbip s rest
end

def entry (d : AnfFunDecl) (c : EntryOwnership) : Facts :=
  { unique := c.unique.filter fun x => d.params.lookup x == some .owned }

/-- At an accepted entry, the actual reset operation on any certified
scrutinee produces a hole of precisely the requested size on success. -/
theorem entry_reset {d : AnfFunDecl} {c : EntryOwnership} {x k : Nat}
    {h h' : RcHeap} {env env' : RcEnv} {v : RcVal} {tok : ReuseTok} {fields : List RcVal}
    (inside : c.domain h env) (fact : x ∈ (entry d c).unique)
    (owned : env.consumeOwned x = .ok (v,env'))
    (run : h.resetCtor v k = .ok (tok,fields,h')) :
    ∃ a, tok = .hole a k ∧ h'.getCell a = .reuseHole k ∧
      h'.freshAllocs = h.freshAllocs := by
  obtain ⟨a,tag,fs,rest,eq,live⟩ := c.valid h env inside x (List.mem_filter.mp fact).1
  rw [owned] at eq
  cases eq
  have bound : a < h.cells.size := by
    unfold RcHeap.getCell at live
    split at live <;> first | assumption | contradiction
  simp only [RcHeap.resetCtor,live] at run
  by_cases sz : fs.length = k
  · simp [sz] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    exact ⟨a,rfl,by simp [RcHeap.getCell,RcHeap.setCell,bound],by simp [RcHeap.setCell,bound]⟩
  · simp [sz] at run

#trjitt_verify_axioms entry_reset
end Allocation

def checkZeroAllocContract (d : AnfFunDecl) (c : EntryOwnership := unrestricted) :=
  Allocation.walk d.name false (Allocation.entry d c) d.body

def checkFbipContract (d : AnfFunDecl) (c : EntryOwnership := unrestricted) :=
  Allocation.walk d.name true (Allocation.entry d c) d.body

namespace Allocation

def input : RcHeap := { cells := #[.live 1 (.ctor 3 [.scalar 4])] }
def arg : RcEnv := { owned := [(0,.ptr 0)] }

def checkedInput : EntryOwnership where
  domain h e := h = input ∧ e = arg
  inhabited := ⟨input,arg,rfl,rfl⟩
  unique := [0]
  valid := by
    rintro _ _ ⟨rfl,rfl⟩ x hx
    simp at hx
    subst x
    exact ⟨0,3,[.scalar 4],{},rfl,rfl⟩

def update : AnfFunDecl :=
  { name := "update", params := [(0,.owned)]
    body := .reset 1 0 1 [2] (.letVal 3 (.reuseCtor 1 4 [.var 2]) (.ret (.var 3))) }

theorem in_place :
    checkZeroAllocContract update checkedInput = .ok () ∧
    checkFbipContract update checkedInput = .ok () ∧
    evalRcExp 8 [] input arg [] update.body =
      .ok (.ptr 0, { cells := #[.live 1 (.ctor 4 [.scalar 4])], reuseHits := 1 }) :=
  ⟨rfl,rfl,rfl⟩

private def withBody (e : AnfExp) := {update with body := e}

/-- #tooth Replacing a move with a retained alias forces the shared path. -/
theorem tooth_shared :
    checkFbipContract (withBody <|
      .dup 0 (.letVal 9 (.atom (.var 0)) update.body)) checkedInput =
      .error ⟨"update",.anf 0,.shared 9⟩ ∧
    checkZeroAllocContract update = .error ⟨"update",.anf 0,.noUniqueOwner⟩ :=
  ⟨rfl,rfl⟩

/-- #tooth A second use of the same hole, a changed size class and a fresh
allocation on just one path are all compile-time errors. -/
theorem tooth_fresh :
    checkFbipContract (withBody <| .reset 1 0 1 [2]
      (.letVal 3 (.reuseCtor 1 4 [.var 2])
      (.letVal 4 (.reuseCtor 1 4 [.var 3]) (.ret (.var 4))))) checkedInput =
      .error ⟨"update",.anf 1,.missingToken⟩ ∧
    checkZeroAllocContract (withBody <| .reset 1 0 1 [2]
      (.letVal 3 (.reuseCtor 1 4 []) (.ret (.var 3)))) checkedInput =
      .error ⟨"update",.anf 1,.badArity 1 0⟩ ∧
    checkZeroAllocContract (withBody <| .ifScalar (.var 0) (.ret (.var 0))
      (.letVal 3 (.ctorBox 9 []) (.ret (.var 3)))) =
      .error ⟨"update",.anf 3,.freshCtor 9⟩ ∧
    checkFbipContract (withBody <| .letVal 8 (.mkPap 7 2 []) (.ret (.var 8))) =
      .error ⟨"update",.anf 8,.freshPap 7⟩ := ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth A discarded shell is allocation-free, but violates the
stronger fully in-place contract. -/
theorem tooth_discarded :
    let d := withBody (.reset 1 0 1 [2] (.dropReuse 1 (.ret (.var 2))))
    checkZeroAllocContract d checkedInput = .ok () ∧
    checkFbipContract d checkedInput = .error ⟨"update",.anf 1,.unusedToken⟩ :=
  ⟨rfl,rfl⟩

#trjitt_verify_axioms tooth_discarded
#trjitt_verify_axioms in_place
#trjitt_verify_axioms tooth_shared
#trjitt_verify_axioms tooth_fresh
end Allocation

/-! ## Cold call edges and physical spill budgets -/

abbrev ColdBlockSet := List Nat

namespace Cold

/-- The keys are linear call output tokens, exactly as in
`computeCallLiveSets`. No edge is removed from liveness. -/
structure Calls where
  coldTokens : List VReg := []
  hotRefs : List VReg := []

def classify (f : SinterFunc) (cold : ColdBlockSet) (slices : Array (List SinterSlot)) :
    Calls :=
  slices.toList.zipIdx.foldl (init := {}) fun acc (slots,i) =>
    if cold.contains i then
      let toks := slots.filterMap fun
        | .call _ _ tok .. => some tok
        | _ => none
      { acc with coldTokens := toks ++ acc.coldTokens }
    else
      let b := f.blocks[i]!
      let params := (f.getArgs b.paramsOff b.paramsCnt).getD []
      let refs := slots.flatMap fun s => slotUses f s ++ slotDefs s
      { acc with hotRefs := params ++ refs ++ acc.hotRefs }

def swap (a b x : RegLoc) : RegLoc := if x = a then b else if x = b then a else x

theorem swap_involutive (a b x : RegLoc) : swap a b (swap a b x) = x := by
  by_cases e : a = b
  · subst a
    unfold swap
    split <;> simp_all
  · by_cases h : x = a
    · subst x; simp [swap,Ne.symm e]
    · by_cases k : x = b
      · subst x; simp [swap,h]
      · simp [swap,h,k]

/-- A global exchange preserves non-interference even for coalesced ranges. -/
theorem swap_distinct (a b x y : RegLoc) (h : x ≠ y) : swap a b x ≠ swap a b y := by
  intro bad
  have eq := congrArg (swap a b) bad
  rw [swap_involutive, swap_involutive] at eq
  exact h eq

def exchange (p : AllocPlan) (old : RegLoc) (g : UInt8) : AllocPlan :=
  let rename := swap old (.physGpr g)
  { p with locs := p.locs.map rename
           numPhysUsed := max p.numPhysUsed (g + 1)
           liveAtObs := p.liveAtObs.map fun (id,b,pc,live) =>
             (id,b,pc,live.map fun (v,l) => (v,rename l)) }

/-- Move a hot value that crosses only cold calls to a caller-save GPR.
For a spill, the displaced location must already have a cold-only user.
This keeps the frame size unchanged. Hot call crossings are protected. -/
def prefer (pool : List UInt8) (hot hotAcross : List VReg) (p : AllocPlan) (r : VReg) :
    AllocPlan := Id.run do
  let old := p.locOf r
  if !hot.contains r || hotAcross.any (fun i => p.locOf i == old) then return p
  match old with
  | .physGpr g => if pool.contains g then return p
  | .spill _ => pure ()
  | _ => return p
  let donor := pool.find? fun g =>
    !hot.any (fun i => p.locOf i == .physGpr g) &&
      !hotAcross.any (fun i => p.locOf i == .physGpr g) &&
      (!(isSpill old) || p.locs.toList.contains (.physGpr g))
  match donor with
  | some g => return exchange p old g
  | none => return p
where
  isSpill : RegLoc → Bool
    | .spill _ => true
    | _ => false

structure EdgePlan where
  allocation : AllocPlan
  saves : List (VReg × List UInt8)

def allocate (fn : SinterFunc) (cold : ColdBlockSet) (gprs : Nat)
    (simds : Nat := 12) : Except PerfViolation EdgePlan := do
  if let some i := cold.find? (· ≥ fn.blocks.size) then
    throw ⟨fn.name,.block i,.invalidColdBlock i⟩
  let some slices := fn.blockSlices | throw ⟨fn.name,.block 0,.unsupportedControl⟩
  let c := classify fn cold slices
  let calls := computeCallLiveSets fn
  let rare := calls.filter fun (tok,_) => c.coldTokens.contains tok
  let hot := calls.filter fun (tok,_) => !c.coldTokens.contains tok
  let caller := ((List.range gprs).map Nat.toUInt8).filter fun i =>
    !(defaultCalleeSavedGprs gprs).contains i
  let base := linearScanAlloc fn gprs simds
  let plan := (rare.flatMap Prod.snd).foldl
    (prefer caller c.hotRefs (hot.flatMap Prod.snd)) base
  let saves := rare.map fun (tok,live) =>
    (tok,caller.filter fun g => live.any fun r => plan.locOf r == .physGpr g)
  return ⟨plan,saves⟩

/-- Count distinct physical frame slots, including SIMD spills. Keep one
offending VReg per slot even when a cold exchange coalesces users. -/
def spills (p : AllocPlan) : List (VReg × RegLoc) :=
  p.locs.toList.zipIdx.foldr (init := []) fun (l,i) acc =>
    match l with
    | .spill _ | .spill128 _ =>
      if acc.any (fun item => item.2 == l) then acc else (i.toUInt16,l) :: acc
    | _ => acc

end Cold

def checkMaxSpillsContract (fn : SinterFunc) (k : Nat) (p : AllocPlan) :
    Except PerfViolation Unit :=
  match (Cold.spills p)[k]? with
  | some (r,l) => .error ⟨fn.name,.reg r,.spill k l⟩
  | none =>
    let reserved := p.numSpills.toNat + p.numSpill128.toNat
    if reserved ≤ k then .ok ()
    else .error ⟨fn.name,.frame,.frameSlots k reserved⟩

theorem checkMaxSpills_sound {fn : SinterFunc} {k : Nat} {p : AllocPlan}
    (ok : checkMaxSpillsContract fn k p = .ok ()) :
    (Cold.spills p).length ≤ k ∧ p.numSpills.toNat + p.numSpill128.toNat ≤ k := by
  unfold checkMaxSpillsContract at ok
  cases h : (Cold.spills p)[k]? with
  | none =>
    refine ⟨List.getElem?_eq_none_iff.mp h,?_⟩
    simp only [h] at ok
    split at ok <;> first | assumption | contradiction
  | some pair => simp [h] at ok

def allocateChecked (fn : SinterFunc) (cold : ColdBlockSet) (gprs simds k : Nat) :
    Except PerfViolation Cold.EdgePlan := do
  let result ← Cold.allocate fn cold gprs simds
  checkMaxSpillsContract fn k result.allocation
  return result

#trjitt_verify_axioms Cold.swap_distinct
#trjitt_verify_axioms checkMaxSpills_sound

namespace Cold

def guarded : SinterFunc :=
  SinterFunc.ofSlots "guarded" 1 .i64
    #[.i64,.tok,.tok,.tok,.i64,.tok,.i64,.i64]
    #[⟨0,1,0,1,1⟩, ⟨1,2,1,0,2⟩, ⟨2,6,1,0,3⟩]
    #[.brCond 0 1 1 0 2 1 0 1, .ret .i64 0 2,
      .call .i64 4 5 1 1 0 3, .alu .add64 6 4 4, .alu .add64 7 0 6, .ret .i64 7 5]
    #[0]

def slow : SinterFunc :=
  SinterFunc.ofSlots "slow" 0 .i64 #[.tok,.i64] #[⟨0,2,0,0,0⟩]
    #[.const64 .i64 1 42, .ret .i64 1 0] #[]

def inspect (gprs : Nat) (cold : ColdBlockSet) :=
  (allocate guarded cold gprs).toOption.map fun e =>
    (e.allocation.locOf 0,e.saves)

set_option maxRecDepth 32768 in
theorem cold_changes_placement :
    checkModuleWf ⟨#[guarded,slow],0,ByteArray.empty⟩ &&
    inspect 1 [] == some (.spill 0,[]) &&
    inspect 1 [2] == some (.physGpr 0,[(5,[0])]) &&
    inspect 10 [2] == some (.physGpr 4,[(5,[4])]) := by decide +kernel

set_option maxRecDepth 32768 in
/-- #tooth A one-register pool forces the first spill. An out-of-range
cold hint names the missing block. -/
theorem tooth_spill :
    checkMaxSpillsContract guarded 0 (linearScanAlloc guarded 10) = .ok () ∧
    checkMaxSpillsContract guarded 0 (linearScanAlloc guarded 1) =
      .error ⟨"guarded",.reg 0,.spill 0 (.spill 0)⟩ ∧
    allocate guarded [3] 10 = .error ⟨"guarded",.block 3,.invalidColdBlock 3⟩ :=
  by
    refine ⟨rfl,?_,rfl⟩
    have first : (spills (linearScanAlloc guarded 1))[0]? = some (0,.spill 0) := by decide +kernel
    rw [checkMaxSpillsContract,first]
    rfl

/-- #tooth Scalar and SIMD slots have independent number spaces.
A forged smaller frame count cannot hide a named SIMD spill. -/
theorem tooth_spill128 :
    let v := SinterFunc.ofSlots "vector" 1 .v128 #[.v128,.tok] #[⟨0,1,0,1,1⟩]
      #[.ret .v128 0 1] #[0]
    let plan := linearScanAlloc v 10 0
    checkMaxSpillsContract v 1 plan = .ok () ∧
    checkMaxSpillsContract v 0 { plan with numSpill128 := 0 } =
      .error ⟨"vector",.reg 0,.spill 0 (.spill128 0)⟩ :=
  ⟨rfl,rfl⟩

/-- #tooth A donor caller-save register already holding a value live across
    a hot call must not be swapped with a cold-crossing value. -/
theorem tooth_cold_prefer_protects_hotAcross :
    let p : AllocPlan := { locs := #[.physGpr 1, .physGpr 0], numPhysUsed := 2, numSpills := 0, liveAtObs := [] }
    prefer [0] [0] [1] p 0 = p := rfl

#trjitt_verify_axioms tooth_cold_prefer_protects_hotAcross
#trjitt_verify_axioms tooth_spill128
#trjitt_verify_axioms cold_changes_placement
#trjitt_verify_axioms tooth_spill
end Cold
end Sinter.Hints
