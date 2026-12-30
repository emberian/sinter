/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.DeltaCompiler

/-! Executable examples and counterexamples to weakened premises. -/
set_option autoImplicit false
open Trjitt.SkewSpan
open Sinter.Core.Omni Sinter.Core.Delta
namespace Sinter.Core.OmniTest

/-! ## A capability is needed even for a read. -/
def readCap (cap : UInt64) : OmniTree MemCapE UInt64 := .vis (.load cap 4) .ret
def heap (i : UInt64) := i + 1
abbrev mem := memory (fun cap addr => cap = 9 ∧ addr = 4)

theorem load_ok : OmniWP mem (readCap 9) heap
    (fun v t b => v = 5 ∧ t = heap ∧ b = .idle) := by
  refine .vis ⟨_, _, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ ?_
  rintro _ _ _ ⟨_, rfl, rfl, rfl⟩
  exact .ret ⟨rfl, rfl, rfl⟩

/-- #tooth The same address with an unrelated capability is stuck. -/
theorem tooth_capability : ¬ OmniWP mem (readCap 8) heap (fun _ _ _ => True) := by
  intro p
  obtain ⟨_, _, _, ⟨bad, _⟩, _⟩ := (wp_vis.mp p).1
  exact (by decide : (8 : UInt64) ≠ 9) bad

/-! ## Resolving a demonic choice, then linking to a foreign atomic cell -/

abbrev machine := NondetE.sum AtomicE
abbrev spec : Handler NondetE UInt64 := demonic
abbrev runtime := Handler.sum spec cas

def toss (n : Nat) : OmniTree NondetE Nat := .vis n .ret

theorem toss_wp (s : UInt64) :
    OmniWP spec (toss 2) s (fun n t b => n < 2 ∧ t = s ∧ b = .idle) := by
  refine .vis ⟨0, s, .idle, Nat.zero_lt_succ 1, rfl, rfl⟩ ?_
  rintro a u g ⟨h, rfl, rfl⟩
  exact .ret ⟨h, rfl, rfl⟩

theorem both : Exec spec (toss 2) 0 0 0 .idle ∧ Exec spec (toss 2) 0 1 0 .idle :=
  by
    have run (a : Nat) (ha : a < 2) : Exec spec (toss 2) 0 a 0 .idle := by
      refine .vis (h := spec) (e := 2) (a := a) (g := .idle) (b := .idle) ?_ (.ret ..)
      exact ⟨ha, rfl, rfl⟩
    exact ⟨run 0 (by decide), run 1 (by decide)⟩

/-- #tooth Existential choice would admit this specification. -/
theorem tooth_angelic :
    ¬ OmniWP spec (toss 2) 0 (fun n _ _ => n = 0) :=
  fun wp => Nat.one_ne_zero (wp.sound both.2)

/-- #tooth Universal quantification alone would accept an empty menu. -/
theorem tooth_empty : ¬ OmniWP spec (toss 0) 0 (fun _ _ _ => True) := by
  intro wp
  obtain ⟨_, _, _, h, _, _⟩ := (wp_vis.mp wp).1
  exact Nat.not_lt_zero _ h

def first : Lowering NondetE machine := fun _ => .tau (.ret 0)

theorem first_ok : Implements first spec runtime Eq := by
  rintro e s _ rfl ⟨a, u, b, h, _, _⟩
  exact .tau (.ret ⟨s, .idle, ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h, rfl, rfl⟩,
    rfl, rfl, Nat.le_refl _⟩)

theorem first_wp : OmniWP runtime (lower first (toss 2)) 0
    (fun n t b => n < 2 ∧ t = 0 ∧ b.cost = 0) := by
  apply omni_forward_sim first_ok (toss_wp 0) rfl
  rintro x u _ g d rfl cov ⟨hx, rfl, rfl⟩
  exact ⟨hx, rfl, Nat.eq_zero_of_le_zero cov.2⟩

/-- The left syntax can only choose a number and return an event.
Only the foreign agent can perform CAS. -/
def worker : AgentMod Unit (Sum Bool CAS) NondetE :=
  ⟨Unit, (), fun _ _ => .vis 2 fun n => .ret (.inr ⟨Nat.toUInt64 n, 7⟩, ())⟩

abbrev splice : AgentMod CAS Bool machine :=
  ⟨Nat, 0, fun count op => .vis (.inr op) fun ok => .ret (ok, count + 1)⟩

abbrev source := linkMod (compileMod (injectLeft NondetE AtomicE) worker) splice
abbrev target := linkMod (compileMod first worker) splice

theorem linked : OpenRefines runtime source target := link_compiled first_ok worker splice

def abi (m : AgentMod (Sum Unit CAS) Bool machine) :=
  wrapMod (fun i : Option CAS => match i with | none => .inl () | some op => .inr op)
    (fun ok => if ok then (1 : UInt64) else 0) m

theorem wrapped : OpenRefines runtime (abi source) (abi target) :=
  wrapMod_refines _ _ linked

theorem cas_calls :
    OmniWP runtime ((abi target).turn ((), 0) none) 0
      (fun r s _ => r = (1, (), 1) ∧ s = 7) ∧
    OmniWP runtime ((abi target).turn ((), 1) (some ⟨0, 9⟩)) 7
      (fun r s _ => r = (0, (), 2) ∧ s = 7) := by
  constructor
  · refine .tau (.vis ⟨true, 7, .idle, rfl, rfl, rfl⟩ ?_)
    rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact .ret ⟨rfl, rfl⟩
  · refine .vis ⟨false, 7, .idle, rfl, rfl, rfl⟩ ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact .ret ⟨rfl, rfl⟩

theorem cas_path :
    ∃ z, Path (target.steps runtime) (target.start, 0)
      [⟨[(.inl (), [], true)], 0⟩, ⟨[(.inr ⟨0, 9⟩, [], false)], 0⟩] z ∧ z.2 = 7 := by
  refine ⟨(((), 2), 7), .cons (y := (((), 1), 7)) ?_ (.cons ?_ (.nil _)), rfl⟩
  · exact ⟨.inl (), true, .idle,
      .tau (.vis (h := runtime) (e := .inr ⟨0, 7⟩) (a := true) (g := .idle) (b := .idle) ⟨rfl, rfl, rfl⟩ (.ret ..)), rfl⟩
  · exact ⟨.inr ⟨0, 9⟩, false, .idle,
      .vis (h := runtime) (e := .inr ⟨0, 9⟩) (a := false) (g := .idle) (b := .idle) ⟨rfl, rfl, rfl⟩ (.ret ..), rfl⟩

theorem source_safe (x : source.State) (i : Sum Unit CAS) (s : UInt64) :
    OmniWP runtime (source.turn x i) s (fun _ _ _ => True) := by
  cases i with
  | inl =>
    refine .vis ⟨(0 : Nat), s, .idle, Nat.zero_lt_succ 1, rfl, rfl⟩ ?_
    intro a u g _
    exact .vis ⟨_, _, _, rfl, rfl, rfl⟩ (fun _ _ _ _ => .ret trivial)
  | inr => exact .vis ⟨_, _, _, rfl, rfl, rfl⟩ (fun _ _ _ _ => .ret trivial)

/-- Environment inputs, return values and all internal events in a target
prefix must have a source witness. The private counters need not be visible. -/
theorem linked_prefix {s : UInt64} {bs z}
    (p : Path (target.steps runtime) (target.start, s) bs z) :
    ∃ gs w, Path (source.steps runtime) (source.start, s) gs w ∧
      gs.length = bs.length ∧ (total gs).covers (total bs) := by
  obtain ⟨_, init, sim⟩ := linked.prefixSim (s := s) source_safe
  obtain ⟨gs, w, run, _, len, cost⟩ := omni_prefix_trace_sim sim init p
  exact ⟨gs, w, run, len, cost⟩

/-! ## The server takes one new reply per turn. Costs are in microseconds. -/
namespace Service
abbrev menu := SyscallE.sum (ObservePtE.sum CostCreditE)
abbrev H : Handler menu Unit :=
  Handler.sum (syscall fun _ a => a = 0 ∨ a = 1) (Handler.sum observe charge)

def tick (budget : Nat) (_ : Unit) : OmniTree menu Unit :=
  .vis (.inl 17) fun answer =>
    .vis (.inr (.inl (UInt64.toNat answer))) fun _ =>
      .vis (.inr (.inr budget)) fun _ => .ret ()

def bill (answer : UInt64) (cost : Nat) : Bill :=
  ⟨[.syscall 17 answer, .observe answer.toNat], cost⟩

theorem tick_wp (n : Nat) : OmniWP H (tick n ()) ()
    (fun _ _ g => ∃ a, (a = 0 ∨ a = 1) ∧ g = bill a n) := by
  refine .vis ⟨(0 : UInt64), (), _, Or.inl rfl, rfl, rfl⟩ ?_
  rintro a _ _ ⟨ha, rfl, rfl⟩
  refine .vis ⟨(), (), _, rfl, rfl⟩ ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine .vis ⟨(), (), _, rfl, rfl⟩ ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  exact .ret ⟨a, ha, by simp [bill, Grade.seq, Grade.idle]⟩

def optimize : Lowering menu menu
  | .inl e => .vis (.inl e) .ret
  | .inr (.inl p) => .vis (.inr (.inl p)) .ret
  | .inr (.inr n) => .vis (.inr (.inr (n / 2))) .ret

theorem optimize_ok : Implements optimize H H Eq := by
  rintro (req|p|n) s _ rfl en
  · refine .vis en ?_
    intro a v g h
    refine .ret ⟨v, g, h, rfl, ?_⟩
    rw [Grade.seq_idle]; exact ⟨rfl, Nat.le_refl _⟩
  · refine .vis en ?_
    intro a v g h
    refine .ret ⟨v, g, h, rfl, ?_⟩
    rw [Grade.seq_idle]; exact ⟨rfl, Nat.le_refl _⟩
  · refine .vis (h := H) (e := Sum.inr (Sum.inr (n / 2))) ?_ ?_
    · exact ⟨(), s, _, rfl, rfl⟩
    rintro a _ _ ⟨rfl, rfl⟩
    exact .ret ⟨(), ⟨[], n⟩, ⟨rfl, rfl⟩, rfl, rfl, Nat.div_le_self n 2⟩

abbrev server := reactor H (tick 1000)
abbrev fast := reactor H (lower optimize ∘ tick 1000)
abbrev root : Unit × Unit := ((), ())

theorem bounded {bs z} (p : Path server root bs z) : (total bs).cost = bs.length * 1000 := by
  generalize er : root = x at p
  clear er
  induction p with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨a, _, rfl⟩ := (tick_wp 1000).sound h
    simp [total, Grade.seq, bill, ih, Nat.add_mul, Nat.add_comm]

theorem prefixes {bs z} (p : Path fast root bs z) :
    (∃ gs w, Path server root gs w ∧ gs.length = bs.length ∧
      (total gs).trace = (total bs).trace) ∧ (total bs).cost ≤ bs.length * 1000 := by
  have sim := reactor_sim optimize_ok (tick 1000)
    (fun _ _ => (tick_wp 1000).mono fun _ _ _ _ => trivial)
  obtain ⟨gs, w, run, _, len, tr, le⟩ :=
    omni_prefix_trace_sim sim (x := root) ⟨rfl, rfl⟩ p
  exact ⟨⟨gs, w, run, len, tr⟩, Nat.le_trans le (by rw [bounded run, len]; exact Nat.le_refl _)⟩

theorem active (n : Nat) : Path fast root (List.replicate n (bill 1 500)) root := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    refine .cons ?_ ih
    refine .vis (h := H) (e := .inl 17) (a := (1 : UInt64)) (v := ())
      (g := ⟨[.syscall 17 1], 0⟩) (b := ⟨[.observe 1], 500⟩) ⟨Or.inr rfl, rfl, rfl⟩ ?_
    refine .vis (h := H) (e := .inr (.inl 1)) (a := ()) (v := ())
      (g := ⟨[.observe 1], 0⟩) (b := ⟨[], 500⟩) ⟨rfl, rfl⟩ ?_
    exact .vis (h := H) (e := .inr (.inr 500)) (a := ()) (g := ⟨[], 500⟩)
      (b := .idle) ⟨rfl, rfl⟩ (.ret ..)

/-- #tooth Matching only observations would allow a doubled debit. -/
theorem tooth_overrun : (bill 1 1000).trace = (bill 1 2000).trace ∧
    ¬ (bill 1 1000).covers (bill 1 2000) :=
  ⟨rfl, fun h => (by decide : ¬ 2000 ≤ 1000) h.2⟩

end Service

/-! ## A mark swap asks for the wrong return trip -/
namespace Marks

def left : LTS Bool Event := fun x g y => x ≠ y ∧ g = .idle
def right : LTS Bool Event := fun x g y => x = false ∧ y = true ∧ g = .idle
def start (_ : Unit) := (false, false)
def finish (_ : Unit) := (true, true)
abbrev I := traceBridge left right start finish

def there : (toComp left).Run false true :=
  ⟨[.idle], .cons ⟨by decide, rfl⟩ (.nil _)⟩
def back : (toComp left).Run true false :=
  ⟨[.idle], .cons ⟨by decide, rfl⟩ (.nil _)⟩
def once : (toComp right).Run false true :=
  ⟨[.idle], .cons ⟨rfl, rfl, rfl⟩ (.nil _)⟩

theorem silent {a : LTS Bool Event} (h : ∀ x b y, a x b y → b = .idle)
    {x y bs} (p : Path a x bs y) : total bs = .idle := by
  induction p with
  | nil => rfl
  | cons step _ ih => rw [total, h _ _ _ step, Grade.idle_seq, ih]

theorem same : SameBehaviors I (traceEffect left) (traceEffect right) := by
  intro r o v
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨once, congrArg Grade.trace (silent (a := left) (fun _ _ _ s => s.2) f.property).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨there, congrArg Grade.trace (silent (a := right) (fun _ _ _ s => s.2.2) g.property).symm⟩

theorem accountBoth : MutualImplementation I :=
  (mutual_iff_sameTraces left right start finish).mpr same

/- Both sides can go from false to true. Only the left can go back.
Swapping the marks destroys the converse of the equivalence. -/
theorem tooth_swap_marks :
    (SameBehaviors I (traceEffect left) (traceEffect right) ∧ MutualImplementation I) ∧
    ¬ (WeakInterpretability I ∧ WeakInterpretability (Sinter.Towers.converse I)) := by
  refine ⟨⟨same, accountBoth⟩, fun bad => ?_⟩
  obtain ⟨p, _⟩ := bad.2 () () back
  have no (bs) (run : Path right true bs false) : False := by
    cases run with
    | cons h _ => cases h.1
  exact no _ p.val.2.property

end Marks

namespace Reps
open Perceus Perceus.CallArity

def single : RepIso Unit := RepIso.slot.map (fun _ => ()) (fun _ => .scalar 7) (fun _ => rfl)

theorem switch :
    Layout.repack (Layout.encode ((), single)) RepIso.unit = some [] ∧
    Layout.repack (Layout.encode ((), RepIso.unit)) single = some [.scalar 7] ∧
    ∃ p : (Layout.bridge Unit).B.Run ((), single) ((), RepIso.unit),
      (Layout.bridge Unit).up.run p = (Layout.values Unit).stay () :=
  ⟨Layout.repack_valid _ _ _, Layout.repack_valid _ _ _,
    (Layout.change_rep single).2 ((), single) ((), RepIso.unit) rfl⟩

end Reps

namespace Incremental
def expr : Expr := .add (.mul (.input 0) (.lit 3)) (.lit 2)
def base : Graph := ⟨#[expr, .input 1], []⟩
def rules : List Change := [.addRule 1]

theorem affected :
    marked (markings base 1) 0 = true ∧ marked (markings base 1) 1 = false ∧
    (Rows.cells base 1 {} ⟨1, by decide⟩).val = [] := by
  have miss : marked (markings base 1) 1 = false := Bool.eq_false_iff.mpr
    (mt (marked_iff base 1 (i := 1) (by decide)).mp (by decide))
  exact ⟨(marked_iff base 1 (by decide)).mpr (by decide), miss,
    (Rows.idle base 1 {} ⟨1, by decide⟩ miss).1⟩

/-- #tooth The mutant updates the rule table but skips rule invalidation.
The first row retains two instructions where the fresh image has MADD. -/
def stale (s : Snapshot) (δ : Change) : CodeSlab :=
  match δ with
  | .addRule _ => s.slab
  | .updateDecl .. => (applyChange {} s δ).slab

theorem tooth_skip_mask :
    ((stream {} (fresh base) rules).slab = compile (rules.foldl edit base)) ∧
    ¬ (stale (fresh base) (.addRule 1) = compile (rules.foldl edit base)) := by
  refine ⟨congrArg Snapshot.slab (stream_fresh {} (fresh base) rules), ?_⟩
  intro eq
  have bad := congrArg (fun a : CodeSlab => (a[0]?).map Block.code) eq
  simp only [stale, fresh, compile, Array.getElem?_map] at bad
  exact (by decide : (some [.load 0, .push 3, .mul, .push 2, .add] : Option Code) ≠
    some [.load 0, .push 3, .push 2, .madd]) bad

theorem tooth_mask_is_not_key :
    summary (.lit 5) = summary (.lit 6) ∧
      (fetch (indexSlab (compile ⟨#[.lit 5], []⟩)) (.lit 6, false)).code = [.push 6] ∧
      (build (.lit 5, false)).code ≠ (build (.lit 6, false)).code := by
  rw [fetch_eq]; exact ⟨rfl, rfl, by decide⟩

def mixed : List ΔEdit := [.updateDecl 1 expr, .composeEdits (.addRule 1) (.updateDecl 0 (.lit 8))]

theorem overwritten :
    (audit base (mixed.flatMap flatten)).map Prod.fst = [1, 0, 1, 0] ∧
    streamedRun (indexSlab (compile base)) (fresh base) (mixed.flatMap flatten) =
      batchRun (fresh base) (mixed.flatMap flatten) :=
  ⟨by simp [audit, mixed, flatten, List.map_append, referenceWrites, edit, base]; decide +kernel,
    stream_batch_run ..⟩

end Incremental

/-! ## Native microbenchmark

Each of 256 distinct rule masks selects exactly 16 of the 4096 different
declarations. A round starts without rules and ends with every row fused.
The store starts with only unfused blocks. Fresh compilation, validation,
sorting and printing are outside each measured interval. -/
namespace Bench

def term (i : Nat) : Expr :=
  .add (.mul (.input ⟨i % 16, by omega⟩) (.input ⟨16 + i / 16 % 16, by omega⟩)) (.lit i.toUInt64)

def patternFor (i : Nat) : UInt64 :=
  (1 <<< (i % 16).toUInt64) ||| (1 <<< (16 + i / 16 % 16).toUInt64)

def dataset : Graph := ⟨(Array.range 4096).map term, []⟩

private def report (name : String) (ns : Array Nat) : IO Unit := do
  let sorted := ns.qsort (· < ·)
  let avg := sorted.foldl (· + ·) 0 / sorted.size
  let p50 := sorted[sorted.size / 2]!
  let p95 := sorted[sorted.size * 95 / 100]!
  let p99 := sorted[sorted.size * 99 / 100]!
  IO.println s!"{name} ns n={sorted.size} mean={avg} p50={p50} p95={p95} p99={p99} max={sorted.back!}"

private def validate (s : Snapshot) : IO Unit := do
  unless s.slab = compile s.graph ∧ s.summaries = s.graph.decls.map summary do
    throw (IO.userError "snapshot disagrees with fresh build")

-- Keep the reusable index outside the sample loop, including its lifetime.
@[noinline] private def measure (initial : Snapshot) (pool : Store) (rounds : Nat) : IO Unit := do
  let mut scans := #[]
  let mut rules := #[]
  let mut updates := #[]
  let mut count := 0
  for round in [0:rounds+1] do
    let mut s := initial
    for j in [0:256] do
      let id := (73*j + round) % 256
      let m := patternFor id
      let t₀ ← IO.monoNanosNow
      let bits := dirtyDecls m s.summaries
      let t₁ ← IO.monoNanosNow
      let pop : Nat := bits.words.foldl (fun (n : Nat) w => n + w.toBitVec.cpop.toNat) 0
      unless pop = 16 ∧ marked bits id = true do throw (IO.userError "bad rule cone")
      count := count + pop
      let t₂ ← IO.monoNanosNow
      s := applyEdit pool s (.addRule m)
      let t₃ ← IO.monoNanosNow
      if round != 0 then
        scans := scans.push (t₁ - t₀)
        rules := rules.push (t₃ - t₂)
    validate s
    for j in [0:256] do
      let id := (j*37 + round) % 4096
      let change := ΔEdit.updateDecl id.toUInt32 (term (id + 4096 * (round+1)))
      let start ← IO.monoNanosNow
      s := applyEdit pool s change
      let stop ← IO.monoNanosNow
      if round != 0 then updates := updates.push (stop - start)
    validate s
  IO.println s!"4096 rows, 16 matches per rule, {count} matches including warmup"
  report "dirtyDecls" scans
  report "stream addRule (includes scan)" rules
  report "stream updateDecl" updates
  -- Width, padding and wildcard checks across the first 16-bit wrap.
  let wide := (Array.replicate 65537 (0 : UInt64)).setIfInBounds 65536 1
  let b := dirtyDecls 1 wide
  unless !marked b 0 && marked b 65536 && !marked b 65537 &&
      marked (dirtyDecls 0 wide) 65535 do throw (IO.userError "wide mask mismatch")
  let streamTest := Incremental.mixed ++ [.updateDecl 0xffffffff (.lit 0), .addRule 0]
  validate (streamTest.foldl (applyEdit pool) (fresh Incremental.base))

def run (rounds : Nat) : IO Unit :=
  let initial := fresh dataset
  measure initial (indexSlab initial.slab) rounds

end Bench

end Sinter.Core.OmniTest

def Sinter.Core.OmniTest.main : IO Unit := Sinter.Core.OmniTest.Bench.run 8
