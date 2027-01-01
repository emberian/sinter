-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationVirtual
import Sinter.Perceus.SpecConstr

/-!
# Specialize a recursive transition on the shape of its state

A one-field wrapper can hide a tuple, which in turn can contain more
wrappers. A recursive client can know their shape on the back edge even
when its first call accepts a fully materialized input. Expose a small
step function and ask the ordinary checked hybrid specializer to flatten
that edge. Keep the original ABI and require a closed table before
appending workers. Only commit when a direct, constructor-free recursive
worker is actually obtained.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationState

mutual
private def constructs (wrapper : Bool) : AnfExp → Bool
  | .letVal _ (.ctorBox _ xs) b _ => !wrapper || xs.length == 1 || constructs wrapper b
  | .letVal _ _ b _ => constructs wrapper b
  | .jp _ _ t e | .ifScalar _ t e => constructs wrapper t || constructs wrapper e
  | .cases _ as d =>
    inArm wrapper as || (match d with | some b => constructs wrapper b | none => false)
  | _ => false
private def inArm (wrapper : Bool) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => constructs wrapper b || inArm wrapper as
end

private def firstOrder (d : AnfFunDecl) :=
  d.signature.returns.isNone && SpecConstr.eligible d && d.params.length ≤ 5

/-- The caller and its helper must both expose a constructor. Do not
    unfold the recursive transition itself or any helper in its SCC. -/
private def candidates (ds : Array AnfFunDecl) : List (Nat × Inline.Plan) := Id.run do
  let graph := ds.map fun d => Inline.edges d.body
  let mut plans := []
  for group in Inline.components graph do
    let [i] := group | continue
    if plans.length ≥ 8 then break
    let d := ds[i]!
    unless graph[i]!.contains i && firstOrder d && constructs true d.body &&
        Inline.size d.body ≤ 96 do continue
    let small := graph[i]!.eraseDups.filter fun j =>
      i != j && ds[j]?.any fun f =>
        firstOrder f && Inline.size f.body ≤ 48 && constructs false f.body &&
          !(graph[j]!.contains j)
    if small.isEmpty then continue
    let plan : Inline.Plan := {hot := true, growth := 256, cost := fun _ j => if small.contains j then 64 else 0}
    plans := (i,plan) :: plans
  return plans

private def select (targets : List Nat) (k : Specialize.Key) :=
  targets.contains k.fn && k.pattern.any fun
    | .box _ xs => xs.any (· matches .box ..)
    | _ => false

/-- A self tail edge with an unboxed transition. Exclude adapters,
    mutual recursion, and any residual calls on this path. -/
private def scalarLoop (i : Nat) : AnfExp → Bool
  | .ret _ => true
  | .tailCall g _ => g == i
  | .ifScalar _ a b => scalarLoop i a && scalarLoop i b
  | .letVal _ (.atom ..) b _ | .letVal _ (.prim ..) b _
  | .letVal _ (.runtimeCall (.numeric _) _) b _ => scalarLoop i b
  | _ => false

private def productive (n : Nat) (m : AnfModule) :=
  m.funcs.zipIdx.any fun (d,i) =>
    i ≥ n && scalarLoop i d.body && (Inline.edges d.body).contains i

private def limits : Specialize.Limits :=
  {depth := 10, fuseCases := true, budget := 768, maxWorkers := 16, onlyRedirects := true}

abbrev ClosedProof := ∀ (m : AnfModule), m.entryFunc < m.funcs.length →
    SpecConstr.ClosedTable m.funcs → Specialize.Hybrid.Independent m

def plan? (independent : ClosedProof) (stackFits : AnfModule → Bool)
    (m : AnfModule) : Option (Specialize.Bundle m) := do
  let n := m.funcs.length
  guard (n ≤ 512 && m.funcs.all (fun d => TailModMonoid.closed n d.body))
  let todo := candidates m.funcs.toArray
  guard (!todo.isEmpty)
  let exposed : AnfModule := ⟨Inline.sweep m.funcs todo, m.entryFunc⟩
  let once := Specialize.simplify exposed limits
  let ready := Specialize.simplify once limits
  if h : ready.entryFunc < ready.funcs.length ∧
      ready.funcs.all (fun d => TailModMonoid.closed ready.funcs.length d.body) = true then
    let b ← Specialize.Hybrid.buildUsing? ready limits (select (todo.map Prod.fst)) 5
      (independent ready h.1 h.2)
    let out := ObservationVirtual.close b.out
    guard (productive n out && stackFits out)
    return ⟨out,b.keys,fun xs v =>
      Iff.trans (b := ∃ i, evalPureModule i exposed xs = some v)
        (by exact Inline.sweep_sound todo m.funcs m.entryFunc xs v)
        ((Specialize.simplify_sound exposed limits xs v).trans
          ((Specialize.simplify_sound once limits xs v).trans
            ((b.sound xs v).trans (ObservationVirtual.close_sound _ xs v))))⟩
  else none

def run (independent : ClosedProof) (stackFits : AnfModule → Bool)
    (m : AnfModule) : AnfModule :=
  ((plan? independent stackFits m).map Specialize.Bundle.out).getD m

theorem sound (independent : ClosedProof) (stackFits : AnfModule → Bool)
    (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    ∃ j, evalPureModule j (run independent stackFits m) xs = some v := by
  unfold run
  cases plan? independent stackFits m with
  | none => exact Iff.rfl
  | some b => exact b.sound xs v

end Sinter.Perceus.ObservationState
