-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationNarrow
import Sinter.Perceus.AlphaHygiene

/-!
Look for immediate method reads from closed nullary dictionaries. Index the
declarations once and budget individual rows, including temporary expansion.
No global demand graph is needed. A syntactic match can only request a
trial. The checked occurrence inliner and specializer supply its proof.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationDictionary

private abbrev Env := List (Nat × AnfRhs)
private structure Builder where
  env : Env
  root : Nat
  cost : Nat
  deriving Inhabited

private def builder? (ds : Array AnfFunDecl) (d : AnfFunDecl) : Option Builder := do
  guard (d.params.isEmpty && d.signature.returns.isNone)
  let rec scan (n : Nat) (env : Env) (e : AnfExp) : Option Builder := do
    let n+1 := n | none
    match e with
    | .letVal x r b (.scannedPtr 0) =>
      guard ((env.lookup x).isNone)
      let args ← match r with
        | .mkPap j ar xs => do
          guard (xs.length < ar && ds[j]?.any (fun f => f.params.length == ar))
          pure xs
        | .ctorBox _ xs => pure xs
        | _ => none
      guard (args.length ≤ 32 && args.all fun
        | .scalar _ => true
        | .var v => (env.lookup v).isSome)
      scan n ((x,r)::env) b
    | .ret (.var x) =>
      let some (.ctorBox ..) := env.lookup x | none
      guard (d.layout.isEmpty)
      return ⟨env,x,env.length+4⟩
    | _ => none
  scan 33 [] d.body

/-- Follow a projection or a matching singleton case. Restrict the
    initial search to uncaptured methods. Never erase a case directly. -/
private def method (env : Env) : Nat → Nat → Nat → AnfExp → Bool
  | 0,_,_,_ => false
  | n+1,src,x,b =>
    match env.lookup src with
    | some (.mkPap _ _ []) => expMentionsVar x b
    | some (.ctorBox tag xs) =>
      match b with
      | .cases y [.mk t false vs k] none =>
        x == y && t == tag && vs.length == xs.length && !expMentionsVar x k &&
          match (vs.zip xs).filter (fun p => expMentionsVar p.1 k) with
          | [(v,.var i)] => method env n i v k
          | _ => false
      | .letVal v (.projField y j) k (.scannedPtr 0) =>
        x == y && !expMentionsVar x k &&
          match xs[j]? with
          | some (.var i) => method env n i v k
          | _ => false
      | _ => false
    | _ => false

private abbrev Index := Array (Option Builder)

private def calls (targets : Index) : Nat → AnfExp → List (Nat × Nat)
  | 0,_ => []
  | n+1,e =>
    let go := calls targets n
    match e with
    | .letVal x (.directCall f args) b rep =>
      let cost := match targets[f]?.join with
        | some t => if args.isEmpty && rep == .scannedPtr 0 &&
            method t.env 8 t.root x b then t.cost else 0
        | none => 0
      (f,cost)::go b
    | .tailCall f _ => [(f,0)]
    | .letVal _ _ b _ => go b
    | .jp _ _ a b | .ifScalar _ a b => go a ++ go b
    | .cases _ arms other => arms.flatMap (fun (.mk _ _ _ b) => go b) ++ other.toList.flatMap go
    | _ => []

private structure Hint where
  caller : Nat
  name : String
  size : Nat
  mask : ObservationNarrow.AtCall.Mask
  chosen : List Nat

private def hint? (targets : Index) (i : Nat) (d : AnfFunDecl) : Option Hint := do
  guard d.signature.returns.isNone
  let size := Inline.size d.body
  guard (size < Inline.bodyLimit)
  let cs := calls targets Inline.bodyLimit d.body
  guard (cs.any (·.2 > 0) && NoShadowDecl d)
  let mut room := min 120 (Inline.bodyLimit - size)
  let mut chosen := []
  let mut mask := []
  for (g,n) in cs do
    let take := n > 0 && n ≤ room
    if take then
      room := room - n
      chosen := g::chosen
    mask := (g,take)::mask
  guard (!chosen.isEmpty)
  return ⟨i,d.name,size,mask.reverse,chosen⟩

private def useful (before after : Array AnfFunDecl) (h : Hint) : Bool := Id.run do
  let some a := before[h.caller]? | return false
  let some b := after[h.caller]? | return false
  if Inline.size b.body > h.size+16 then return false
  let prior := Inline.edges a.body
  let now := Inline.edges b.body
  if !h.chosen.eraseDups.all (fun f => prior.count f == now.count f + h.chosen.count f) then
    return false
  let old := Specialize.count ⟨[a],0⟩
  let new := Specialize.count ⟨[b],0⟩
  -- Budget one materialized method per deleted dictionary. Intermediate
  -- products and the other closures must disappear.
  return new.box ≤ old.box && new.pap ≤ old.pap + h.chosen.length

structure Plan (m : AnfModule) where
  out : AnfModule
  proposed : List Nat
  accepted : List Nat
  removed : Nat
  sound : ∀ xs v, (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j out xs = some v)

private def skip (m : AnfModule) (tried : List Nat := []) : Plan m :=
  ⟨m,tried,[],0,fun _ _ => Iff.rfl⟩

private def expose (m : AnfModule) (hs : List Hint) : Specialize.Bundle m :=
  let a := ObservationNarrow.AtCall.stepClosed m (hs.map fun h => (h.name,h.mask))
  let b := ObservationVirtual.step a.out (hs.map fun h => (h.caller,h.size,[]))
  ⟨ObservationVirtual.close b.out,[],fun xs v =>
    (a.sound xs v).trans ((b.sound xs v).trans (ObservationVirtual.close_sound _ xs v))⟩

/-- Split selected occurrences, preserving the original call order,
    including unrelated calls and tail calls. Never split the row itself. -/
private def half (front : Bool) (h : Hint) : Hint := Id.run do
  let cut := (h.chosen.length+1)/2
  let mut i := 0
  let mut chosen := []
  let mut mask := []
  for (g,edit) in h.mask do
    let take := edit && (decide (i < cut) == front)
    if edit then i := i+1
    if take then chosen := g::chosen
    mask := (g,take)::mask
  return {h with chosen,mask := mask.reverse}

/-- Batch all failed rows together. A smaller edit can preserve a shared
    continuation which disappeared when every call was exposed. Try the
    larger half first, then the other half only on a miss. This costs at
    most two extra probes per wave, independent of the number of sites. -/
private def salvage (m : AnfModule) (failed : List Hint) : List Hint := Id.run do
  let many := failed.filter (·.chosen.length > 1)
  if many.isEmpty then return []
  let ds := m.funcs.toArray
  let left := many.map (half true)
  let preview := (expose m left).out.funcs.toArray
  let (ok,miss) := (many.zip left).partition fun (_,h) => useful ds preview h
  let paid := ok.map Prod.snd
  if miss.isEmpty then return paid
  let right := miss.map fun (h,_) => half false h
  let fallback := expose m right
  return paid ++ right.filter (useful ds fallback.out.funcs.toArray)

/-- Probes only nominate masks. Recheck the final batch against the
    source and drop any newly unproductive rows before committing. -/
private def trial (m : AnfModule) (tried : List Nat) (hs : List Hint) :
    Nat → Plan m
  | 0 => skip m tried
  | k+1 =>
    if hs.isEmpty then skip m tried else
    let a := expose m hs
    let (paid,failed) := hs.partition (useful m.funcs.toArray a.out.funcs.toArray)
    if failed.isEmpty then
      ⟨a.out,tried,hs.map Hint.caller,(hs.map (·.chosen.length)).sum,a.sound⟩
    else
      let extra := if k == 2 then salvage m failed else []
      trial m tried (paid ++ extra) k

/-- Large users can contain many reads of the same dictionary. Each
    wave stays below the checked inliner's original growth limit. Rebuild
    every occurrence mask from the current row before the next wave. -/
private def waves (targets : Index) (m : AnfModule) (ids : List Nat) : Nat → Plan m
  | 0 => skip m
  | k+1 =>
    let ds := m.funcs.toArray
    let hs := ids.filterMap fun i => ds[i]?.bind (hint? targets i)
    let a := trial m (hs.map Hint.caller) hs 3
    if a.accepted.isEmpty then a else
    let b := waves targets a.out a.accepted k
    ⟨b.out,a.proposed,a.accepted,a.removed+b.removed,fun xs v => (a.sound xs v).trans (b.sound xs v)⟩

def plan (m : AnfModule) : Plan m := Id.run do
  let ds := m.funcs.toArray
  let targets := ds.map (builder? ds)
  if !targets.any Option.isSome then return skip m
  let mut names : Std.HashMap String Nat := {}
  for d in ds do names := names.insert d.name (names.getD d.name 0 + 1)
  let mut ids := []
  for h : i in [:ds.size] do
    let d := ds[i]
    if names[d.name]? == some 1 && (Inline.edges d.body).any (fun j => targets[j]?.join.isSome) then
      ids := i::ids
    if ids.length ≥ 256 then break
  return waves targets m ids.reverse 8

def run (m : AnfModule) := (plan m).out
theorem sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (run m) xs = some v) :=
  (plan m).sound xs v
end Sinter.Perceus.ObservationDictionary
