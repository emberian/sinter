/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Term
import Lean.Util.CollectAxioms
import Sinter.Refine.Ssa

/-! Regression checks for representation slack, word boundaries, infinity
and the constructive carrier proof boundary. No production imports. -/
set_option autoImplicit false
namespace Sinter.Refine.Tests
open Sinter.Ir Sinter.Opt

-- Fail the build if a library or implementation change introduces choice,
-- compiler trust or any other axiom into the carrier laws.
run_elab do
  for decl in #[``Arrow.comp, ``Word.Portable.ops, ``Word.bit_blsr,
      ``BitSet.mem, ``BitSet.insert, ``BitSet.erase, ``BitSet.unionChanged,
      ``BitSet.inter, ``BitSet.sdiff, ``BitSet.foldSetBits, ``BitSet.foldSetBitsDesc,
      ``BitSet.mem_empty, ``BitSet.mem_insert, ``BitSet.mem_erase, ``BitSet.mem_union,
      ``BitSet.mem_inter, ``BitSet.mem_sdiff, ``BitSet.unionChanged_false,
      ``BitSet.foldSetBits_mem, ``BitSet.ext_mem, ``BitSet.pack_eq,
      ``U32Table.lookup_empty, ``U32Table.lookup_set, ``map_empty, ``map_insert] do
    for ax in ← Lean.collectAxioms decl do
      unless #[`propext, `Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

set_option maxRecDepth 65536 in
theorem boundaries :
    let a := BitSet.pack 3 [127,63,64,0,63,192]
    let b := BitSet.pack 3 [128,0,127]
    let (u,changed) := a.unionChanged b
    changed && !(u.unionChanged a).2 &&
      u.foldSetBits Array.push #[] == #[0,63,64,127,128] &&
      u.foldSetBitsDesc Array.push #[] == #[128,127,64,63,0] &&
      (a.inter b).foldSetBits Array.push #[] == #[0,127] &&
      ((a.sdiff b).erase 64).foldSetBits Array.push #[] == #[63] &&
      !(BitSet.empty 0).mem 0 := by decide +kernel

-- A full word at the end of the register domain exercises every
-- trailing-zero position and the conversion of the last base offset.
#guard
  let xs := (Array.range 64).map fun i => (65472 + i).toUInt16
  let a := BitSet.pack 1024 xs.toList
  a.foldSetBits Array.push #[] == xs && a.foldSetBitsDesc Array.push #[] == xs.reverse

theorem finiteEscape :
    let a := (Min.Table.empty 3).put 0 0xfffffffd
    let b := (a.put 1 0xfffffffe).put 1 0xffffffff
    let c := (b.put 1 0x100000000).put 0 0
    a.get 0 = some 0xfffffffd ∧ b.get 1 = some 0xffffffff ∧
      c.get 1 = some 0x100000000 ∧ c.get 0 = some 0 ∧ c.get 2 = none ∧ c.get 3 = none :=
  by decide +kernel

theorem sparseCosts :
    let a := (Min.Table.empty 1000000000).put 0 0xfffffffd
    let b := (a.put 999999999 0xffffffff).put 12345 0x100000000
    let c := b.put 0 0
    a.get 0 = some 0xfffffffd ∧ b.get 0 = a.get 0 ∧ c.get 0 = some 0 ∧
      c.get 12345 = some 0x100000000 ∧ c.get 999999999 = some 0xffffffff ∧
      c.get 12346 = none ∧ c.get 1000000000 = none :=
  by decide +kernel

end Sinter.Refine.Tests
