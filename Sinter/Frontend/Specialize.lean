/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Optimize

/-!
The shared kernel frontend stage after erasure. Specialize before overflow
packing, since the worker's flattened argument list can change its ABI.
Keep all exports as roots when compiling a bundle.
-/
set_option autoImplicit false
namespace Sinter.Frontend.Specialize

open Sinter.Ir Sinter.Perceus Sinter.Perceus.Specialize

abbrev Exports := List (String × Nat)

/-- Resolve each public function through its own checked entry. A private
specialization of that same function may have a different calling convention. -/
def optimizeEntries (m : AnfModule) (exports : Exports) (l : Limits := {}) :
    AnfModule × Exports := Id.run do
  let roots := m.entryFunc :: exports.map Prod.snd
  let some (out,ws) := specializeRoots? m roots l | return (m,exports)
  if !checkAnfSpecialize m out ws l then return (m,exports)
  let remapped := exports.mapM fun (name,i) => do
    let d ← m.funcs[i]?
    let j := ws.idxOf (plain i d.params.length)
    if checkAnfSpecialize {m with entryFunc := i} {out with entryFunc := j} ws l then
      some (name,j)
    else none
  match remapped with
  | none => return (m,exports)
  | some es => return (out,es)

/-- The first component is precisely the pre-packing pure program used for RC. -/
def compileAnf (m : AnfModule) (l : Limits := {}) : AnfModule × AnfModule :=
  let opt := optimizeAnf m l
  (opt, perceusCompileModule (packOverflowArityModule opt))

def compileSsa (m : AnfModule) (rt : Array SinterFunc := #[]) (l : Limits := {}) : SinterModule :=
  Scalar.lower (compileAnf m l).2 rt

set_option maxRecDepth 16384 in
example : evalPureModule 32 (compileAnf dictBench).1 [.scalar 15] = some (.scalar 42) := rfl

theorem compileAnf_pure_sound (m : AnfModule) (l : Limits) (xs : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m xs = some v) ↔
    (∃ g, evalPureModule g (compileAnf m l).1 xs = some v) :=
  optimizeAnf_sound m l xs v

#trjitt_verify_axioms compileAnf_pure_sound

def twoExports := optimizeEntries dictBench [("twice",0),("add",2)]

set_option maxRecDepth 16384 in
example : evalPureModule 32 {dictBench with entryFunc := 2} [.scalar 10,.scalar 32] =
    some (.scalar 42) := rfl

set_option maxRecDepth 16384 in
theorem public_method_retained :
    twoExports.2 = [("twice",0),("add",1)] ∧
    evalPureModule 32 twoExports.1 [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 {twoExports.1 with entryFunc := 1} [.scalar 10,.scalar 32] =
      some (.scalar 42) :=
  ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms public_method_retained

set_option maxRecDepth 16384 in
example : Scalar.runWord (compileSsa dictBench) 15 = some (tagScalar 42) := by decide +kernel

set_option maxRecDepth 32768 in
theorem specialized_ssa :
    checkModuleWf (compileSsa dictBench) = true ∧
    Scalar.runWord (compileSsa dictBench) 15 = some (tagScalar 42) ∧
    checkModuleWf (compileSsa foldBench) = true ∧
    Scalar.runWord (compileSsa foldBench) 10 = some (tagScalar 42) := by decide +kernel

#trjitt_verify_axioms specialized_ssa

end Sinter.Frontend.Specialize

