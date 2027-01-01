-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationParser
import Sinter.Elab.ObservationAbduction

set_option autoImplicit false
namespace Sinter.Core.Observation.Parser.Tests

abbrev Input := List Char
abbrev Errors := List Char
abbrev P := Full Input Errors Char

def next : Slim Input Char
  | [] => none
  | a :: rest => some (rest, a)

-- Comparing code points avoids a dependency on the default Char
-- order instance in this constructive client.
def same (a b : Char) := a.toNat == b.toNat
def accepts (c a : Char) := same a c

def token (c : Char) : P
  | [] => .error [c]
  | a :: rest => if same a c then .ok rest true a else .error [c]

theorem token_contract (c : Char) : Represents (token c) (sat next (accepts c)) := by
  intro s
  cases s with
  | nil => rfl
  | cons a rest =>
    cases h : same a c <;> simp [token, sat, next, accepts, h, Option.filter, Reply.erase]

def merge (xs ys : Errors) := xs ++ ys
def pair (c : Char) : P := Full.bind (token 'a') (fun _ => token c)
def key := Full.alt merge (pair 'b') (pair 'c')
def factored := Full.bind (token 'a') (fun _ => Full.alt merge (token 'b') (token 'c'))
def exactKey :=
  Full.bind (Full.mapError (fun e => merge e e) (token 'a'))
    (fun _ => Full.alt merge (token 'b') (token 'c'))

-- A failed second token must roll back far enough to retry the whole
-- alternative. The cursor for a subsequent parser is the successful rest.
#guard key ['a','c','d'] == .ok ['d'] true 'c'
#guard key ['a','d'] == .error ['b','c']
#guard key ['a'] == .error ['b','c']
#guard key [] == .error ['a','a']

-- Merging a repeated failure can change the result of a recovery.
def rescue (es : Errors) : P := fun s =>
  .ok s false (if es.length == 2 then 'y' else 'n')
#guard Full.recover key rescue ['x'] == .ok ['x'] false 'y'
#guard Full.recover factored rescue ['x'] == .ok ['x'] false 'n'
example : key ≠ factored := by
  intro h
  have := congrFun h []
  contradiction

-- Rebuild the missing diagnostic at the prefix only. Correct for every
-- input, whether the caller recovers or inspects diagnostics directly.
theorem repaired : key = exactKey :=
  Full.factor_exact merge (token 'a') (fun _ => token 'b') (fun _ => token 'c')

-- A much cheaper client never asks for the diagnostics at all.
def fast : Input → Nat := emit next (accepts 'a') (accepts 'b') (accepts 'c') Char.toNat 1
theorem key_fused (s : Input) :
    (key s).observe (fun _ => Char.toNat) 1 = fast s :=
  (token_contract 'a').emit (token_contract 'b') (token_contract 'c') merge Char.toNat 1 s

#guard fast ['a','b'] == 98 && fast ['a','c','x'] == 99 && fast ['a','d'] == 1
#guard fast [] == 1 && fast ['a'] == 1 && fast ['x','b'] == 1

-- Handler varies with error data, but agrees with a constant recovery
-- at every failure this particular parser can produce.
def fallback : Slim Input Char := fun s => some (s, 'y')
def slimKey : Slim Input Char := fun s => (key s).erase
theorem can_recover : Represents (Full.recover key rescue) (alt slimKey fallback) := by
  have h : Represents key slimKey := fun _ => rfl
  apply (h.recover_iff rescue fallback).mpr
  intro s e bad
  cases s with
  | nil =>
    change Reply.error ['a','a'] = _ at bad
    cases bad
    rfl
  | cons a rest =>
    cases rest with
    | nil =>
      cases ha : same a 'a' <;>
        simp [key, Full.alt, pair, Full.bind, token, ha, merge, Reply.advance] at bad <;> subst e <;> rfl
    | cons b tail =>
      cases ha : same a 'a' <;> cases hb : same b 'b' <;> cases hc : same b 'c' <;>
        simp [key, Full.alt, pair, Full.bind, token, ha, hb, hc, merge, Reply.advance] at bad <;>
        subst e <;> rfl

-- Erasing the successful cursor at a final projection is legal.
-- Doing so before a later token read loses a distinguishing input.
def peekA : Slim Input Char := fun s =>
  (sat next (accepts 'a') s).map fun x => (s, x.2)
def readA := sat next (accepts 'a')
example (s : Input) :
    project Char.toNat 1 (peekA s) = project Char.toNat 1 (readA s) := by
  unfold peekA readA
  cases sat next (accepts 'a') s <;> rfl
#guard thenP peekA next ['a','b'] == some (['b'], 'a')
#guard thenP readA next ['a','b'] == some ([], 'b')


-- The matcher must recognize one reused prefix and two reads of the
-- same stream. The closure parameters to the rule remain symbolic.
attribute [local sinter_offer] project_fuse

def query (first l r : Char → Bool) (cost : Char → Nat) (s : Input) :=
  project cost 1 (alt (thenP (sat next first) (sat next l))
    (thenP (sat next first) (sat next r)) s)

synthesize_abductively query as direct
example : query = direct := direct_correct
example (first l r : Char → Bool) (cost : Char → Nat) (s : Input) :
    direct first l r cost s = emit next first l r cost 1 s := rfl

#print axioms direct_correct
#print axioms Full.factor_exact
#print axioms Represents.emit
#print axioms key_fused
#print axioms can_recover
#print axioms Full.factor_iff
#print axioms Reply.erase_iff
end Sinter.Core.Observation.Parser.Tests
