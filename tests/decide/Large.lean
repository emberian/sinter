/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.KernelBinary

open Sinter.Frontend
namespace LargeDecision

def bool := KName.mkSimple "Bool"
def ty := KExpr.const bool []
def ctor (b : Bool) := KName.mkStr2 "Bool" (if b then "true" else "false")

def boolBlock : KDecl :=
  .indBlock [{name := bool, levelParams := [], type := .sort (.succ .zero), all := [bool],
              ctors := [ctor false,ctor true], numParams := 0, numIndices := 0}]
    ([false,true].map fun b =>
      {name := ctor b, levelParams := [], type := ty, induct := bool,
       cidx := b.toNat, numParams := 0, numFields := 0}) []

def name (i : Nat) := KName.mkSimple s!"bit{i}"
def library := boolBlock :: (List.range 4096).map fun i =>
  KDecl.defn (name i) [] ty (.const (ctor (i % 2 == 1)) []) none

def rule (b : Bool) : KRecRule :=
  let lam := KExpr.lam .anonymous (.sort .zero)
  ⟨ctor b,0,lam (lam (lam (.bvar (if b then 0 else 1))))⟩

def recName := KName.mkStr2 "Bool" "rec"
def boolRec := KDecl.auxRec {
  name := recName, levelParams := [], type := .sort .zero
  all := [bool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
  rules := [rule false,rule true]}

-- Force two continuation windows. Entering the other arm must refuse.
def chain (b : Bool) (n : Nat) : KExpr :=
  let trap := KExpr.const (.mkSimple "panicCore") []
  (List.range n).foldl (fun inner _ =>
    KExpr.mkApps (.const recName []) [.sort .zero, trap, inner, .const (ctor true) []])
    (.const (name b.toNat) [])

def write (out : System.FilePath) (file : String) (compact : Bool) (e : KExpr)
    (ds : List KDecl) : IO Unit := do
  let goal := KName.mkSimple (if compact then "_sinterKernelGraph" else "_sinterKernelGoal")
  let root := KDecl.defn goal [] ty e none
  IO.FS.writeBinFile (out / (file ++ ".sinterkv")) (encodeKEnvBin {decls := root :: ds})

end LargeDecision
open LargeDecision

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  write dir "full" false (.const (name 4095) []) library
  write dir "delta" false (.const (name 0) []) []
  write dir "compact" true (chain false 11) (boolRec :: library)
  write dir "again" true (chain true 1) []
  -- Even a declined query can introduce a valid dependency.
  write dir "bad" true (.const (.mkSimple "panicCore") [])
    [.defn (name 4096) [] ty (.const (name 0) []) none]
  write dir "retained" true (.const (name 4096) []) []
  write dir "duplicate" true (.const (name 0) []) [boolBlock]
