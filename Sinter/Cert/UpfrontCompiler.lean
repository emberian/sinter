/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.CicErasureSim
import Sinter.Perceus.UnboxContify
import Sinter.Perceus.TailModMonoid
import Sinter.Perceus.UpfrontLower
import Sinter.Cert.CheckNative
import Sinter.Cert.UpfrontObjects

set_option autoImplicit false

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Sinter.Perceus.Upfront.Kernel
open Sinter.Ir Sinter.Backend Sinter.Cert

theorem supportsX64 (p : Kernel) : X64.supportedModule p.ssa = true := by
  cases p <;> decide +kernel

theorem supportsArm64 (p : Kernel) : Arm64.supportedModule p.ssa = true := by
  cases p <;> decide +kernel

def emitVerifiedX64 (p : Kernel) := X64.emitSupported p.ssa p.wf p.supportsX64
def emitVerifiedArm64 (p : Kernel) := Arm64.emitSupported p.ssa p.wf p.supportsArm64

end Sinter.Perceus.Upfront.Kernel

namespace Sinter.Cert

open Sinter.Ir Sinter.Frontend Sinter.Perceus Sinter.Backend
open Perceus.Upfront CheckPerceusSim Frontend.CicErasureSim

structure VerifiedNativeBundle where
  arity : Nat
  erased : AnfModule
  optimized : AnfModule
  pureAnf : AnfModule
  rcAnf : AnfModule
  ssa : SinterModule
  x64 : ByteArray
  arm64 : ByteArray
  xWitness : X64.X64ModWitness
  aWitness : Arm64.Arm64ModWitness
  elf64So : ByteArray
  machO64Dylib : ByteArray

namespace UpfrontCompiler

/-- Resolve once. Read arity from the resolved entry, before constructing
    the worker table. This interface exports only live scalar arguments. -/
def eraseEntry (env : KEnv) (entry : KName) : Except String (Nat × AnfModule) :=
  if checkRules env then
    match resolveAt env (rewritten env) (env.decls.length + 2) entry [] with
    | .error why => .error s!"CIC erasure refused {reprStr why}"
    | .ok fn =>
      let n := fn.mask.length
      if fn.mask == List.replicate n false then
        .ok (n,⟨emit fn.mask.reverse 0 (wrapper fn 0 n).term,0⟩)
      else .error "the verified ABI requires live scalar arguments"
  else .error "unverified @[csimp] rule"

theorem eraseEntry_eq {env : KEnv} {entry : KName} {n : Nat} {m : AnfModule}
    (h : eraseEntry env entry = .ok (n,m)) :
    eraseCicToAnf env (List.replicate n false) entry = .ok m := by
  unfold eraseEntry at h
  split at h <;> try contradiction
  rename_i rules
  split at h <;> try contradiction
  rename_i fn resolved
  dsimp only at h
  split at h <;> try contradiction
  rename_i mask
  cases h
  rw [← beq_iff_eq.mp mask]
  simp only [eraseCicToAnf,eraseAtLevels,rules,↓reduceIte,resolved,compileSource,
    List.take_length,beq_self_eq_true]

def optimize (m : AnfModule) := tailModMonoid (UnboxContify.unboxContify m)

theorem optimize_sound (m : AnfModule) (a : List PureVal) (v : PureVal) :
    (∃ k, evalPureModule k m a = some v) ↔ (∃ k, evalPureModule k (optimize m) a = some v) :=
  (UnboxContify.unboxContify_sound _ _ _).trans (tailModMonoid_sound _ _ _)

def assemble (n : Nat) (erased optimized : AnfModule) (p : Upfront.Kernel) : VerifiedNativeBundle :=
  let ssa := p.ssa
  let (x,wx) := p.emitVerifiedX64
  let (a,wa) := p.emitVerifiedArm64
  let pureAnf := p.anf
  { arity := n, erased, optimized, pureAnf, rcAnf := elabPerceusSafe pureAnf, ssa
    x64 := x, arm64 := a, xWitness := wx, aWitness := wa
    elf64So := UpfrontObjects.elf x, machO64Dylib := UpfrontObjects.macho a }

end UpfrontCompiler

open UpfrontCompiler

/-- Compile one scalar entry with the Sinter view-table ABI, including
    multiplication, bitwise operations, two-way branches and counted successor loops. -/
def compileVerified (env : KEnv) (entry : KName) : Except String VerifiedNativeBundle :=
  match eraseEntry env entry with
  | .error e => .error e
  | .ok (n,m) =>
    let opt := optimize m
    match lower opt with
    | .error e => .error e
    | .ok p => .ok (assemble n m opt p)

end Sinter.Cert
