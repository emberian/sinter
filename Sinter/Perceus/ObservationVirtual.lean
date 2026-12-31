-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Optimize

set_option autoImplicit false

/-! A proposal never dictates which fields disappear. Trace each potentially
interesting consumer including jumps and aliases, expose only those callees,
and let the checked Specialize emitter decide whether a slot is known.
The emitter can materialize a physical object at an unknown use. -/
namespace Sinter.Perceus.ObservationVirtual

structure Source where
  binder : Nat
  producer : Option Nat
  viaJoin : Option Nat := none
  deriving Repr, DecidableEq

inductive Demand where
  | split
  | field (index : Nat)
  | apply
  | pass (callee : Nat)
  deriving Repr, DecidableEq

/-- Relative to one caller and one concrete table revision. Multiple routes
with the same source binder request observations of one execution. -/
structure Route where
  source : Source
  useVar : Nat
  demand : Demand
  deriving Repr, DecidableEq

def Route.targets (r : Route) : List Nat :=
  r.source.producer.toList ++ (match r.demand with | .pass g => [g] | _ => [])

private def produces : AnfExp → Bool
  | .letVal x (.ctorBox ..) (.ret (.var y)) _
  | .letVal x (.mkPap ..) (.ret (.var y)) _ => x == y
  | .letVal _ _ k _ => produces k
  | _ => false

private def readsArg (x : Nat) : Nat → AnfExp → Bool
  | 0,_ => false
  | k+1,e =>
    let go := readsArg x k
    match e with
    | .cases y as d => x == y || as.any (fun (.mk _ _ _ e) => go e) || d.any go
    | .letVal _ (.projField y _) u _ | .letVal _ (.applyN (.var y) _) u _ => x == y || go u
    | .letVal _ _ u _ => go u
    | .jp _ _ u b | .ifScalar _ u b => go u || go b
    | _ => false

private def observer (ds : Array AnfFunDecl) (x : Nat) (g : Nat)
    (xs : List AnfAtom) : Bool :=
  ds[g]?.any fun d =>
    (d.params.zip xs).any fun ((a,_),b) =>
      b == .var x && readsArg a 16 d.body

private def scan (ds : Array AnfFunDecl) (env : List (Nat × Source))
    (joins : List (Nat × List Nat × AnfExp)) (follow : Bool) : Nat → AnfExp → List Route
  | 0, _ => []
  | n+1, e =>
    let go := scan ds env joins follow n
    let src := fun y q => (env.lookup y).toList.map fun f => Route.mk f y q
    let call := fun g xs => env.filterMap fun (x,f) =>
      if observer ds x g xs then some (Route.mk f x (.pass g)) else none
    match e with
    | .letVal x r k _ =>
      let env' : List (Nat × Source) := match r with
        | .ctorBox .. | .mkPap .. => (x,⟨x,none,none⟩) :: env
        | .directCall f _ => if ds[f]?.any (fun d => produces d.body) then (x,⟨x,some f,none⟩)::env else env
        | .atom (.var y) => match env.lookup y with | some f => (x,f)::env | _ => env
        | _ => env
      let obs := match r with
        | .projField y i => src y (.field i)
        | .applyN (.var y) _ => src y .apply
        | .directCall g xs => call g xs
        | _ => []
      obs ++ scan ds env' joins follow n k
    | .tailCall g xs => call g xs
    | .cases x as d => src x .split ++ as.flatMap (fun (.mk _ _ _ k) => go k) ++ d.toList.flatMap go
    | .jp j ps u b => go u ++ scan ds env ((j,ps,u)::joins) follow n b
    | .ifScalar _ a b => go a ++ go b
    | .jmp j xs =>
      match joins.lookup j with
      | some (ps,u) =>
        let added := (ps.zip xs).filterMap fun (p,z) => do
          let .var x := z | none
          let supply ← env.lookup x
          return (p,{supply with viaJoin := some j})
        if !follow || added.isEmpty then [] else scan ds added [] false n u
      | _ => []
    | _ => []

/-- Recompute after each rewrite. Following one join per individual
route bounds analysis even for recursively nested lexical continuations. -/
def routes (ds : Array AnfFunDecl) (body : AnfExp) : List Route :=
  scan ds [] [] true 200 body

abbrev Site := Nat × Nat × List Nat

def sites (m : AnfModule) : List Site :=
  let ds := m.funcs.toArray
  m.funcs.zipIdx.filterMap fun (d,i) => do
    let size := Inline.size d.body
    guard (size < 200)
    let ts := (((routes ds d.body).flatMap Route.targets).eraseDups).erase i
    let ts := ts.filter fun j => ds[j]?.any fun t =>
      t.signature.returns.isNone &&
      Inline.size t.body + t.params.length ≤ 40 + Inline.moves t.body
    guard (!ts.isEmpty)
    return (i,size,ts)

open CallArity Specialize

private theorem values (xs : List PureVal) :
    (inputs xs.length).map (Sym.val (store xs)) = xs := by
  apply List.ext_getElem
  · simp [inputs]
  · intro i hi hj
    simp [inputs, Sym.val, store, hj]

/-- Restrict the simplifier proof to selected declarations. A selection
collision can cause an extra simplification but cannot justify a rewrite. -/
private def chosen (pick : String → Bool) (ds : Table) (l : Limits) (d : AnfFunDecl) :=
  if pick d.name then simplifyDecl ds l d else d

section
variable (pick : String → Bool)
private theorem simplifyChosenCorrect (ds : Table) (l : Limits) :
    Inline.Correct ds (ds.map (chosen pick ds l)) := by
  intro n h b f vs
  unfold C evalPureModule
  rw [List.getElem?_map]
  cases ds[f]? with
  | none => exact Rel.const _ _
  | some d =>
    simp only [Option.map_some,chosen]
    by_cases selected : pick d.name = true
    case neg =>
      by_cases hl : d.params.length = vs.length
      · simp [selected,hl]; exact b _ _ _
      · simp [selected,hl]; exact Rel.const _ _
    simp only [selected,ite_true,simplifyDecl]
    cases worker ds true l d (plain 0 d.params.length) with
    | none =>
      by_cases hl : d.params.length = vs.length
      · simp [hl]; exact b _ _ _
      · simp [hl]; exact Rel.const _ _
    | some a =>
      by_cases hk : a.keys.isEmpty = true
      · have ar : (a.out Key.fn).params.length = d.params.length := a.arity _
        by_cases hl : d.params.length = vs.length
        · simp only [hk,ite_true,ar,hl,beq_self_eq_true]
          have run := a.ok (src := ds) (idx := Key.fn) (os := ds.map (chosen pick ds l)) (i := n)
            ⟨fun _ => h,fun _ _ h => h,by rw [List.isEmpty_iff.mp hk]; simp⟩ vs hl
          have he : (plain 0 d.params.length).actual vs = vs := by
            change (inputs d.params.length).map _ = _
            rw [hl,values]
          rw [he] at run
          exact run
        · simp [hk,ar,hl]; exact Rel.const _ _
      · by_cases hl : d.params.length = vs.length
        · simp [hk,hl]; exact b _ _ _
        · simp [hk,hl]; exact Rel.const _ _

private theorem simplifyChosen_sound (m : AnfModule) (l : Limits) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
      (∃ j, evalPureModule j ⟨m.funcs.map (chosen pick m.funcs l),m.entryFunc⟩ args = some v) :=
  Inline.equivalent (fun n => (Inline.simulation (simplifyChosenCorrect pick m.funcs l) n).2.1 m.entryFunc args) v

end

def step (m : AnfModule) (active : List Site) : Specialize.Bundle m :=
  let todo : List (Nat × Inline.Plan) := active.map fun (i,_,ts) =>
    (i,{hot := false,growth := 128,cost := fun _ j => if ts.contains j then 40 else 0})
  let out : AnfModule := ⟨Inline.sweep m.funcs todo,m.entryFunc⟩
  let l : Specialize.Limits := {fuseCases := true, depth := 10}
  let ds := out.funcs.toArray
  let names := active.filterMap fun (i,_,_) => ds[i]?.map (·.name)
  let pick := names.contains
  -- A first exposure can turn a case into a jump of a nested product.
  -- Resume that jump before testing whether this frontier has stopped.
  let once : AnfModule := ⟨out.funcs.map (chosen pick out.funcs l),out.entryFunc⟩
  ⟨⟨once.funcs.map (chosen pick once.funcs l),out.entryFunc⟩,[],fun xs v =>
    Iff.trans (b := ∃ i, evalPureModule i out xs = some v)
      (by exact Inline.sweep_sound todo m.funcs m.entryFunc xs v)
      ((simplifyChosen_sound pick out l xs v).trans (simplifyChosen_sound pick once l xs v))⟩

private def size (m : AnfModule) : Nat :=
  m.funcs.foldl (fun n d => n + 1 + Inline.size d.body) 0

/-- A repeated frontier is a search cutoff. Charge each full analysis by
the current size of the table, each selected row by one unit. Reject any
residual more than 1024 nodes larger than the original module. -/
private def grow (m : AnfModule) (prev : List Site) (limit visits rows : Nat) :
    Nat → Specialize.Bundle m
  | 0 => ⟨m,[],fun _ _ => Iff.rfl⟩
  | n+1 =>
    let cost := size m
    if visits < cost || rows == 0 then ⟨m,[],fun _ _ => Iff.rfl⟩ else
      let active := (sites m).take rows
      if active.isEmpty || active == prev then ⟨m,[],fun _ _ => Iff.rfl⟩ else
        let s := step m active
        if size s.out > limit then ⟨m,[],fun _ _ => Iff.rfl⟩ else
          let t := grow s.out active limit (visits-cost) (rows-active.length) n
          ⟨t.out,[],fun xs v => (s.sound xs v).trans (t.sound xs v)⟩

private def compile (m : AnfModule) : Specialize.Bundle m :=
  grow m [] (size m + 1024) 131072 512 32

/-- Recover slot representations before ownership and physical lowering. -/
def close (m : AnfModule) : AnfModule :=
  {m with funcs := m.funcs.map AnfFunDecl.closeSlots}

theorem close_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (close m) xs = some v) := by
  simp only [close,evalPureModule_closeSlots]

def run (m : AnfModule) : AnfModule := close (compile m).out

theorem sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (run m) xs = some v) :=
  ((compile m).sound xs v).trans (close_sound _ xs v)

end Sinter.Perceus.ObservationVirtual
