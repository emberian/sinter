-- SPDX-License-Identifier: AGPL-3.0-only
/-!
# Observations of pure backtracking parsers

A failure has no outgoing cursor. A right alternative always restarts
at the cursor on entry to the choice. A success passes its new cursor
to the next parser. This is the pure iterator convention of ParseIt.

A `Slim` implementation retains just a possible pair of cursor and value.
In particular a `next` implementation must return the next *yield*
after skipping internal iterator steps. Factoring out a repeated read
relies on the iterator and parser being pure. A transformer with visible
effects requires an additional argument about replaying those effects.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Parser

variable {σ ε α β R : Type}

/-- Forget the diagnostic and progress bit, retain the cursor on success. -/
abbrev Slim (σ α : Type) := σ → Option (σ × α)

def bind (p : Slim σ α) (k : α → Slim σ β) : Slim σ β :=
  fun s => (p s).bind fun r => k r.2 r.1

def thenP (p : Slim σ α) (q : Slim σ β) : Slim σ β :=
  bind p fun _ => q

def alt (p q : Slim σ α) : Slim σ α :=
  fun s => (p s).orElse fun _ => q s

def sat (next : Slim σ α) (pred : α → Bool) : Slim σ α :=
  fun s => (next s).filter fun r => pred r.2

def project (yes : α → R) (no : R) (reply : Option (σ × α)) : R :=
  match reply with
  | some x => yes x.2
  | none => no

/-- Share the first parser, even if its two continuations use the
    resulting value differently. On a retry after success, the prefix
    would reproduce exactly the same value and cursor. -/
theorem factor (p : Slim σ α) (q r : α → Slim σ β) :
    alt (bind p q) (bind p r) = bind p (fun a => alt (q a) (r a)) := by
  funext s
  unfold alt bind
  cases p s <;> rfl

/-- Both alternatives consult the same next token. Predicates can
    overlap, since either successful test returns that token unchanged. -/
theorem union (next : Slim σ α) (l r : α → Bool) :
    alt (sat next l) (sat next r) = sat next (fun a => l a || r a) := by
  funext s
  unfold alt sat
  cases next s with
  | none => rfl
  | some x => cases h : l x.2 <;> simp [Option.filter, h]

theorem fuse (p : Slim σ α) (next : Slim σ β) (l r : β → Bool) :
    alt (thenP p (sat next l)) (thenP p (sat next r)) =
      thenP p (sat next (fun a => l a || r a)) := by
  unfold thenP
  rw [factor, union]

/-- At the last client discard the final cursor, and run the successful
    continuation on the actual token, even for a non-lawful comparator. -/
def emit (next : Slim σ α) (first l r : α → Bool) (yes : α → R) (no : R) (s : σ) : R :=
  match next s with
  | none => no
  | some (t, a) =>
    if first a then
      match next t with
      | none => no
      | some (_, b) => if l b || r b then yes b else no
    else no

theorem project_fuse (next : Slim σ α) (first l r : α → Bool) (yes : α → R) (no : R)
    (s : σ) :
    project yes no (alt (thenP (sat next first) (sat next l))
      (thenP (sat next first) (sat next r)) s) = emit next first l r yes no s := by
  rw [fuse]
  unfold emit thenP bind sat
  cases next s with
  | none => rfl
  | some x =>
    rcases x with ⟨t, a⟩
    cases h : first a
    · simp [Option.filter, h, project]
    cases ht : next t with
    | none => simp [Option.filter, h, ht, project]
    | some y =>
      rcases y with ⟨u, b⟩
      cases hl : l b <;> cases hr : r b <;> simp [Option.filter, h, ht, hl, hr, project]

/-! # Checking the observation boundary

`Reply` retains the fields of a pure ParseIt result after erasing
proofs. The laws below hold even without any reachability hypothesis
on cursors. A client that iterates until progress stops must retain
the progress information or separately prove that it can recover it.
-/

inductive Reply (σ ε α : Type) where
  | error (e : ε)
  | ok (rest : σ) (moved : Bool) (value : α)
  deriving DecidableEq

namespace Reply

def erase : Reply σ ε α → Option (σ × α)
  | .error _ => none
  | .ok s _ x => some (s, x)

/-- The success continuation may run an arbitrary suffix at the
    returned cursor. The failure continuation only knows that we failed. -/
def observe (ok : σ → α → R) (no : R) : Reply σ ε α → R
  | .error _ => no
  | .ok s _ x => ok s x

/-- This representation preserves exactly the distinctions observable
    to clients with a success continuation and a fixed failure answer. -/
theorem erase_iff (x y : Reply σ ε α) :
    x.erase = y.erase ↔ ∀ (R : Type) (ok : σ → α → R) (no : R),
      x.observe ok no = y.observe ok no := by
  constructor
  · intro h R ok no
    cases x <;> cases y <;> simp [erase, observe] at h ⊢ <;> simp_all
  · intro h
    specialize h (Option (σ × α)) (fun s a => some (s, a)) none
    cases x <;> cases y <;> exact h

def advance (prior : Bool) : Reply σ ε α → Reply σ ε α
  | .error e => .error e
  | .ok t b x => .ok t (prior || b) x

end Reply

abbrev Full (σ ε α : Type) := σ → Reply σ ε α

namespace Full

def bind (p : Full σ ε α) (k : α → Full σ ε β) : Full σ ε β := fun s =>
  match p s with
  | .error e => .error e
  | .ok t b a => (k a t).advance b

def alt (merge : ε → ε → ε) (p q : Full σ ε α) : Full σ ε α := fun s =>
  match p s with
  | .ok t b a => .ok t b a
  | .error e =>
    match q s with
    | .ok t b a => .ok t b a
    | .error d => .error (merge e d)

def recover (p : Full σ ε α) (rescue : ε → Full σ ε α) : Full σ ε α := fun s =>
  match p s with
  | .ok t b a => .ok t b a
  | .error e => rescue e s

/-- Exact obligation for factoring out an arbitrary common parser.
    A failed prefix would have produced the *same* error twice.
    Idempotence of the merger suffices, but is only needed after
    observation and only on reachable failures. -/
theorem factor_iff (merge : ε → ε → ε) (p : Full σ ε α) (q r : α → Full σ ε β)
    (ask : Reply σ ε β → R) (s : σ) :
    ask (alt merge (bind p q) (bind p r) s) =
      ask (bind p (fun a => alt merge (q a) (r a)) s) ↔
    ∀ e, p s = .error e → ask (.error (merge e e)) = ask (.error e) := by
  cases h : p s with
  | error e => simp [alt, bind, h]
  | ok t b a =>
    cases hq : q a t <;> cases hr : r a t <;> simp [alt, bind, h, hq, hr, Reply.advance]

/-- Transform just the failed prefix. A failure in a suffix already
    carries the correct merge of both alternatives. -/
def mapError (f : ε → ε) (p : Full σ ε α) : Full σ ε α := fun s =>
  match p s with
  | .error e => .error (f e)
  | .ok t b a => .ok t b a

/-- When `factor_iff` fails, share the prefix anyway by reconstructing
    the duplicated error. This also works for diagnostic-sensitive
    handlers and for non-associative, non-idempotent mergers. -/
theorem factor_exact (merge : ε → ε → ε) (p : Full σ ε α) (q r : α → Full σ ε β) :
    alt merge (bind p q) (bind p r) =
      bind (mapError (fun e => merge e e) p) (fun a => alt merge (q a) (r a)) := by
  funext s
  cases h : p s with
  | error e => simp [alt, bind, mapError, h]
  | ok t b a =>
    cases hq : q a t <;> cases hr : r a t <;> simp [alt, bind, mapError, h, hq, hr, Reply.advance]

end Full

/-- The implementation and its proof can have separate producers.
    Error types need not occur at all in the residual program. -/
def Represents (p : Full σ ε α) (x : Slim σ α) : Prop :=
  ∀ s, (p s).erase = x s

namespace Represents

variable {p : Full σ ε α} {x : Slim σ α}

theorem bind {k : α → Full σ ε β} {f : α → Slim σ β}
    (h : Represents p x) (next : ∀ a, Represents (k a) (f a)) :
    Represents (Full.bind p k) (Parser.bind x f) := by
  intro s
  unfold Full.bind Parser.bind
  rw [← h s]
  cases p s with
  | error => rfl
  | ok t b a =>
    change ((k a t).advance b).erase = f a t
    rw [← next a t]
    cases k a t <;> rfl

theorem alt {q : Full σ ε α} {y : Slim σ α}
    (h : Represents p x) (other : Represents q y) (merge : ε → ε → ε) :
    Represents (Full.alt merge p q) (Parser.alt x y) := by
  intro s
  unfold Full.alt Parser.alt
  rw [← h s, ← other s]
  cases p s <;> cases q s <;> rfl

/-- A handler can forget diagnostics exactly when the fallback agrees
    at every actual failed entry. Recovery runs from the entry cursor. -/
theorem recover_iff (h : Represents p x) (rescue : ε → Full σ ε α) (fallback : Slim σ α) :
    Represents (Full.recover p rescue) (Parser.alt x fallback) ↔
      ∀ s e, p s = .error e → (rescue e s).erase = fallback s := by
  unfold Represents Full.recover Parser.alt
  constructor
  · intro agree s e failed
    specialize agree s
    rw [← h s, failed] at agree
    exact agree
  · intro agree s
    rw [← h s]
    cases hp : p s with
    | ok => rfl
    | error e => exact agree s e hp

theorem project (h : Represents p x) (yes : α → R) (no : R) (s : σ) :
    (p s).observe (fun _ => yes) no = Parser.project yes no (x s) := by
  rw [← h s]
  cases p s <;> rfl

/-- Complete bridge from three opaque parser contracts to a direct
    answer. The merger, diagnostic values, progress bits and final
    cursor all disappear from the target. -/
theorem emit {q r : Full σ ε α} {next : Slim σ α} {first l right : α → Bool}
    (h : Represents p (sat next first)) (hq : Represents q (sat next l))
    (hr : Represents r (sat next right)) (merge : ε → ε → ε)
    (yes : α → R) (no : R) (s : σ) :
    (Full.alt merge (Full.bind p fun _ => q) (Full.bind p fun _ => r) s).observe
        (fun _ => yes) no =
      Parser.emit next first l right yes no s :=
  (((h.bind fun _ => hq).alt (h.bind fun _ => hr) merge).project yes no s).trans
    (project_fuse next first l right yes no s)

end Represents

/-- A bounds-checked read at a byte index. -/
def readByte (s : String) (n : Nat) : Option UInt8 :=
  if h : n < s.utf8ByteSize then some (s.getUTF8Byte ⟨n⟩ h) else none

/-- Specialization for an ASCII token followed by either of two ASCII
    tokens. The input may be any valid UTF-8 string. Correctness requires
    the three expected characters to have UTF-8 size one. See the bridge
    and negative cases in tests/observations/parseit/Ascii.lean. -/
def twoBytes {R : Type} (a b c : Char) (yes : Char → R) (no : R) (s : String) : R :=
  match readByte s 0 with
  | some x =>
    if x.toNat == a.toNat then
      match readByte s 1 with
      | some y =>
        if y.toNat == b.toNat then yes b
        else if y.toNat == c.toNat then yes c else no
      | none => no
    else no
  | none => no

end Sinter.Core.Observation.Parser
