-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenResume

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Jit.OpenResumeTest
open Frontend Term OpenNbe NatPrefix

private def suffix := KName.mkSimple "suffix"
private def unknown := KExpr.fvar suffix
private def suffixVal := Neutral.head (.fvar suffix)
private def listTy := KExpr.app (.const (.mkSimple "List") [.zero]) ty
private def boolTy := KExpr.const (.mkSimple "Bool") []
private def openAll := all .zero ty unknown (predicate 1)

private def see (fuel : Nat) (e : KExpr) : Option KExpr :=
  (inspect {} fuel e).map Task.residual

-- A successful NatPrefix specialization consumes the entire prefix and
-- keeps precisely the unknown suffix and its predicate.
theorem staged :
    see 1 (source [4,5,6] 1 suffixVal) = some openAll ∧
    see 1 (source [4,0,6] 1 suffixVal) = none := by decide +kernel

#guard (inspect {} 1 (source (List.range' 1 1024) 1 suffixVal)).any fun t =>
  match t.head,t.frames,t.offers with
  | .fvar n,[.all ..],[o] =>
    n == suffix && o.need == unknown && o.expected == nil .zero ty &&
    o.answer == bool true && (o.try? 32).isNone &&
    reifyNbe (t.resume 0).val == openAll &&
    (t.resume 1).task?.any fun r =>
      match r.head,r.frames with
      | .fvar k,[.all ..] => n == k && r.residual == openAll
      | _,_ => false
  | _,_,_ => false

-- Two new clients can ask different conditional questions about the
-- same normalized prefix. The suffix alone remains in their obligations.
#guard (inspect {} 1 (source [3,4] 1 suffixVal)).any fun t =>
  let yes := t.extend [.andThen (bool true)]
  let no := t.extend [.andThen (bool false)]
  match yes.offers 1,no.offers 1 with
  | [_,a],[_,b] =>
    a.need == openAll && b.need == openAll &&
    a.answer == bool true && b.answer == bool false && (b.try? 8).isNone
  | _,_ => false

-- At depth zero even a transparent term is blocked. A blocked head is
-- not a proof of falsity, nor is a rigid head a metavariable.
private def rigid : Head → Bool
  | .fvar _ => true
  | _ => false

#guard (inspect {} 0 unknown).any fun t => !rigid t.head
#guard (inspect {} 1 unknown).any fun t => rigid t.head
#guard (inspect {} 0 (andThen (bool true) unknown)).any fun t =>
  reifyNbe (t.resume 4).val == unknown

private def delayedFalse : KExpr := .app (.lam .anonymous boolTy (.bvar 0)) (bool false)
private def delayedEmpty : KExpr := .app (.lam .anonymous listTy (.bvar 0)) (nil .zero ty)
private def blockedAnd := andThen delayedFalse unknown
private def first? (fuel skip : Nat) (e : KExpr) : Option KExpr := do
  let t ← inspect {} fuel e
  let o ← (t.offers skip).head?
  return reifyNbe (← o.try? 4).val

theorem turn :
    first? 1 0 blockedAnd = some (bool false) ∧
    first? 1 0 (append .zero ty delayedEmpty unknown) = some unknown ∧
    first? 1 0 (all .zero ty delayedEmpty (predicate 1)) = some (bool true) := by
  decide +kernel

-- An external proof (here beta) can discharge the condition even at
-- zero additional fuel. The false cut discards the suspended RHS.
private def certified : Result {} blockedAnd :=
  let t := (inspect {} 1 blockedAnd).get (by decide +kernel)
  let o := t.offers.head (by decide +kernel)
  o.activate 0 (CicDefEq.beta (n := .anonymous) (a := boolTy) (b := .bvar 0) (x := bool false))

theorem short :
    CicDefEq {} blockedAnd (bool false) := certified.sound

private def viaHead : Result {} blockedAnd :=
  let t := (inspect {} 1 blockedAnd).get (by decide +kernel)
  t.resumeWith 3 (bool false)
    (CicDefEq.beta (n := .anonymous) (a := boolTy) (b := .bvar 0) (x := bool false))

theorem sameAnswer :
    reifyNbe viaHead.val = reifyNbe certified.val := by decide +kernel

private def motive := KExpr.lam .anonymous boolTy ty
private def composed :=
  bin .add (cases .casesBool (.succ .zero) motive blockedAnd (nat 5) (nat 9)) (nat 3)
-- Here the inner offer concerns delayedFalse, and the next one the
-- entire guard. Either sufficient proof can advance the enclosing sum.
#guard (inspect {} 3 composed).any fun t =>
  match t.frames,t.offers,t.offers 1 with
  | [.andThen _,.cases ..,.left .add _], [f,y], [u,v] =>
    f.need == delayedFalse && f.answer == bool false && y.answer == unknown &&
    u.need == blockedAnd && u.answer == nat 5 && v.answer == nat 9 &&
    (t.offers 7).isEmpty && (y.try? 4).isNone && (v.try? 4).isNone
  | _,_,_ => false
#guard first? 3 0 composed == some (nat 8)
#guard first? 3 1 composed == some (nat 8)

-- A delayed RHS might itself be a syntactic redex. Do not evaluate it
-- to form a candidate or choose a branch for an open guard.
private def pending := andThen unknown delayedFalse
#guard (inspect {} 16 pending).any fun t =>
  match t.offers with
  | [no,yes] => no.answer == bool false && yes.answer == delayedFalse &&
      (no.try? 16).isNone && (yes.try? 16).isNone
  | _ => false

#print axioms short
#print axioms Task.agrees
end Sinter.Jit.OpenResumeTest
