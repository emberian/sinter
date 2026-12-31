/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.StructuredRegion

/-! Optional compiler profiling. Count the emitted definitions once per
tree, including substitutions that have moved into linear plans. -/
set_option autoImplicit false
namespace Sinter.Core

structure Stats where
  loops : Nat := 0
  multi : Nat := 0
  moved : Nat := 0
  movedMulti : Nat := 0
  hoists : Nat := 0
  saved : Nat := 0
  cse : Nat := 0
  loopsCSE : Nat := 0
  nestedCSE : Nat := 0
  collapsed : Nat := 0
  nested : Nat := 0
  branches : Nat := 0
  switches : Nat := 0
  slpPairs : Nat := 0
  vectorLoops : Nat := 0

def Stats.add (x y : Stats) : Stats :=
  ⟨x.loops+y.loops,x.multi+y.multi,x.moved+y.moved,x.movedMulti+y.movedMulti,
    x.hoists+y.hoists,x.saved+y.saved,x.cse+y.cse,x.loopsCSE+y.loopsCSE,
    x.nestedCSE+y.nestedCSE,x.collapsed+y.collapsed,
    x.nested+y.nested,x.branches+y.branches,x.switches+y.switches,
    x.slpPairs+y.slpPairs,x.vectorLoops+y.vectorLoops⟩

def atomStats : Atom → Stats
  | .set ⟨_,_,.saved⟩ => {saved := 1}
  | .set ⟨_,_,.low _⟩ => {cse := 1}
  | _ => {}

def linearStats (inside : Bool) : Linear → Stats
  | .atom a => atomStats a
  | .append a b =>
    (linearStats inside a).add (linearStats inside b)
  | .select _ a b =>
    let s := (linearStats true a).add (linearStats true b)
    {s with
      collapsed := s.collapsed+1, nested := s.nested + inside.toNat
      nestedCSE := s.nestedCSE + (inside && s.cse > 0).toNat}

private def endsBlock : SRegion → Bool
  | .linear p => (RegionIfConvert.plan.linearTarget p).isSome
  | r => (port r).isSome

/-- Count a multi-block loop only when a backedge to this header
follows an internal edge. A separate exit block does not count. -/
def multiBlock (h : UInt16) (crossed : Bool) : SRegion → Bool
  | .step (.edge e) => crossed && e.target == h
  | .linear p => (RegionIfConvert.plan.linearTarget p == some h) &&
      (crossed || internal p)
  | .seq a b => multiBlock h (crossed || endsBlock a) b
  | .branch _ a b _ => multiBlock h crossed a || multiBlock h crossed b
  | .join _ a b => multiBlock h crossed a || multiBlock h true b
  | .loop _ _ _ b _ | .letVal _ b => multiBlock h crossed b
  | .switch _ xs d _ => (xs.map fun x => multiBlock h crossed x).toList.any id ||
      multiBlock h crossed d
  | _ => false
termination_by r => sizeOf r
where
  internal : Linear → Bool
    | .atom _ => false
    | .append a b => (RegionIfConvert.plan.linearTarget a).isSome || internal b
    | .select _ a b => internal a || internal b

def stats (inside := false) (pre := false) : SRegion → Stats
  | .step a => atomStats a
  | .linear c => linearStats inside c
  | .effect _ | .cfg => {}
  | .packed _ => {slpPairs := 1}
  | .counted l => {loops := 1, hoists := l.hoisted.toNat, vectorLoops := l.packed.toNat}
  | .letVal _ b =>
    let s := stats inside true b
    {s with hoists := s.hoists+1}
  | .seq a b | .join _ a b => (stats inside false a).add (stats inside false b)
  | .branch _ y z _ =>
    let s := (stats true false y).add (stats true false z)
    {s with branches := s.branches+1, nestedCSE := s.nestedCSE + (inside && s.cse > 0).toNat}
  | .switch _ xs d _ =>
    let s := (xs.map fun a => stats inside false a).toList.foldl Stats.add (stats inside false d)
    {s with switches := s.switches+1}
  | .loop h _ _ b _ =>
    let multi := multiBlock h false b
    let s := stats inside false b
    {s with
      loops := s.loops+1, multi := s.multi+multi.toNat
      loopsCSE := s.loopsCSE + (multi && s.cse > 0).toNat
      moved := s.moved+pre.toNat, movedMulti := s.movedMulti+(pre && multi).toNat}
termination_by r => sizeOf r

def Stats.line (s : Stats) :=
  s!"loops={s.loops} multi={s.multi} moved={s.moved} movedMulti={s.movedMulti} " ++
  s!"hoists={s.hoists} saved={s.saved} cse={s.cse} collapsed={s.collapsed} " ++
  s!"loopsCSE={s.loopsCSE} nestedCSE={s.nestedCSE} " ++
  s!"nested={s.nested} branches={s.branches} switches={s.switches} " ++
  s!"slpPairs={s.slpPairs} vectorLoops={s.vectorLoops}"

end Sinter.Core
