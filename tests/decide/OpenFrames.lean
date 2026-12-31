-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.KernelBinary
import Sinter.Jit.OpenDecision

open Sinter.Frontend Sinter.Jit

namespace OpenFrames

def localId (n : Nat) : KExpr := .fvar (.num (.mkSimple "local") n)
def u := KName.mkSimple "u"
def v := KName.mkSimple "v"
def aliasName := KName.mkSimple "Alias"
def aliasDecl : KDecl := .defn aliasName [u] (.sort (.succ (.param u))) (.sort (.param u)) none
def instantiate (n : KName) : KExpr := .const aliasName [.param n]
def badName := KName.mkSimple "assumption"
def bad : KDecl := .axiomDecl badName [] (.sort .zero)
def hidden : KExpr := .letE .anonymous (.sort .zero) (.const badName []) (localId 0)

-- A hypothetical slab entry, never installed as a Lean declaration.
theorem discarded_assumption :
  (OpenDecision.extend {} [bad] hidden (localId 0)).toOption.isSome = false := by decide +kernel
theorem loose_root :
  (OpenDecision.extend {} [] (.bvar 0) (.bvar 0)).toOption.isSome = false := by decide +kernel
theorem escaped_local :
  (OpenDecision.extend {} [.defn aliasName [] (.sort .zero) (localId 0) none]
    (localId 0) (localId 0)).toOption.isSome = false := by decide +kernel

def two (u : KLevel) : KEnv :=
  let t := KName.mkSimple "Two"
  let cs := [KName.mkSimple "left", KName.mkSimple "right"]
  let ctors := cs.zipIdx.map fun (n,i) => KCtorVal.mk n [] (.const t []) t i 0 0
  {decls := [.indBlock [⟨t, [], .sort u, [t], cs, 0, 0, false, 0⟩] ctors []]}

def compareHeads (u : KLevel) (fuel : Nat) :=
  OpenDecision.compareValues (two u) fuel (.const (.mkSimple "left") []) (.const (.mkSimple "right") [])

theorem different_data : compareHeads (.succ .zero) 8 = some false := by decide +kernel
theorem proof_constructors : compareHeads (.imax (.succ .zero) .zero) 8 = none := by decide +kernel
theorem exhausted : compareHeads (.succ .zero) 0 = none := by decide +kernel
theorem distinct_locals : OpenDecision.compareValues {} 8 (localId 1) (localId 2) = none := by decide +kernel

def someNat (n : KExpr) : KExpr :=
  .app (.app (.const (.mkStr2 "Option" "some") [.zero]) OpenNbe.NatPrefix.ty) n

theorem suspended_arg : OpenDecision.compareValues {} 8
  (someNat (Term.bin .mul (Term.nat 3) (Term.nat 4))) (someNat (Term.nat 12)) = some true := by decide +kernel
theorem suspended_distinct : OpenDecision.compareValues {} 8
  (someNat (localId 1)) (someNat (localId 2)) = none := by decide +kernel
theorem suspended_no_fuel : OpenDecision.compareValues {} 0
  (someNat (Term.bin .mul (Term.nat 3) (Term.nat 4))) (someNat (Term.nat 12)) = none := by decide +kernel

def write (dir : System.FilePath) (file : String) (lhs rhs : KExpr)
    (ds : List KDecl := []) (tag : String := "_sinterKernelOpen") : IO Unit := do
  let root := KDecl.defn (.mkSimple tag) [] lhs rhs none
  IO.FS.writeBinFile (dir / file) (encodeKEnvBin {decls := root :: ds})

end OpenFrames
open OpenFrames

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  write dir "first" (instantiate v) (.sort (.param v)) [aliasDecl]
  write dir "delta" (instantiate u) (.sort (.param u))
  write dir "mismatch" (instantiate u) (.sort (.param v))
  write dir "missing" (instantiate u) (instantiate u)
  write dir "local" (.app (.lam .anonymous (.sort .zero) (.bvar 0)) (localId (2^80))) (localId (2^80))
  write dir "distinct" (.lit (.natVal 123)) (.lit (.natVal 456))
  write dir "other" (localId (2^80)) (localId 0)
  write dir "loose" (.bvar 0) (.bvar 0)
  write dir "bad" hidden (localId 0) [bad]
  write dir "closed" (.const (.mkSimple "Bool") []) (.const (.mkStr2 "Bool" "true") [])
    [] "_sinterKernelGraph"
