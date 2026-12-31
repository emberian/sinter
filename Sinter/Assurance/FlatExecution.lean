/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FlatReserve
import Sinter.Assurance.FlatRows

/-! Symbolic execution through allocation, initialization, a checked
row projection, and the final lazy release. -/
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000
namespace Sinter.Assurance.HeapSim.Projection
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (rd wr depth hasSpace enqueue skip eq32 observe)

structure Table where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  fallback : UInt64

def Table.rows (s : Table) : List AbiWords := [[s.a,s.b],[s.c,s.d]]

def source (s : Table) (j : Nat) : AnfModule :=
  let body : AnfExp :=
    .letVal 1 (.runtimeCall (.flat 2 .literal) (s.rows.flatten.map AnfAtom.scalar))
      (.letVal 2 (.runtimeCall (.flat 2 (.read j (some s.fallback))) [.var 1,.var 0]) (.ret (.var 2)))
  ⟨[{name := "project",params := [(0,.borrowed)],body}],0⟩

def code (s : Table) (j : Nat) := linked (perceusCompileModule (source s j))

def fill (p : UInt64) (s : Table) (v : ArenaView) :=
  wr (wr (wr (wr (wr v p s.a 24) p s.b 32) p s.c 40) p s.d 48) p 2 8

def index (x : UInt64) := if (x &&& 1) != 0 then x >>> 1 else 0xffffffffffffffff
def field (v : ArenaView) (p i : UInt64) (j : Nat) :=
  rd v (p + (i <<< 4)) (ArrayLayout.dataOff + (8*j).toUInt32)

def ptr (v u : ArenaView) := Flat.pointer v u 2 2
def slab (v u : ArenaView) (s : Table) := fill (ptr v u) s (Flat.output v u 2 2)

def release (v u : ArenaView) (p : UInt64) :=
  let h := rd v p
  ((p &&& 1) != 0) = false ∧ (evalCmp .ult false p 128 != 0) = false ∧
  (evalCmp .ugt true h 1 != 0) = false ∧ eq32 h 1 = true ∧
  skip p = false ∧ eq32 h 0 = false ∧ eq32 h 1 = true ∧ hasSpace v u = true ∧
  (evalCmp .ult false (((h >>> 48) &&& 255) - 1) 3 != 0) = false ∧ True

/-- The two columns differ only by a displacement. Check the compiler's
output once per displacement before unfolding the execution path. -/
private def caller (s : Table) (j : Nat) := SinterFunc.ofSlots "project" 1 .i64
  #[.i64, .tok, .i64, .i64, .i64, .tok, .tok, .i64, .i64, .i64, .tok,
    .i64, .tok, .tok, .i64, .i64, .i64, .i64, .tok, .tok, .tok, .tok,
    .tok, .i64, .i64, .i64, .i64, .i64, .i64, .tok, .tok, .i64, .tok,
    .i64, .i64, .i64, .i64, .i64, .i64, .tok, .tok, .tok, .i64, .i64,
    .i64, .i64, .i64, .tok, .tok, .tok, .i64, .i64, .tok, .i64, .i64,
    .tok, .i64, .i64, .tok, .i64, .i64, .i64, .i64, .tok]
  #[⟨0,5,0,1,1⟩, ⟨5,6,1,0,6⟩, ⟨6,28,1,0,5⟩, ⟨28,30,2,0,30⟩,
    ⟨30,36,2,0,29⟩, ⟨36,38,2,1,32⟩, ⟨38,41,5,0,40⟩, ⟨41,45,5,0,41⟩,
    ⟨45,48,5,0,47⟩, ⟨48,50,5,0,48⟩, ⟨50,57,5,0,49⟩, ⟨57,59,6,0,58⟩,
    ⟨59,60,5,0,39⟩]
  #[.observePt 100 1, .const64 .i64 2 2,
    .const64 .i64 3 1152921504606846975, .cmp .ule false 4 2 3,
    .brCond 4 2 0 0 1 0 0 1, .trap 10,
    .const64 .i64 7 2, .alu .mul64 8 2 7,
    .call .i64 9 10 ArrayLayout.alloc 1 1 5, .const64 .i64 11 (rawArrayHeader 2),
    .sliceStore .w64 12 0 9 11 10 0, .sliceStore .w64 13 0 9 2 12 16,
    .const64 .i64 14 s.a, .const64 .i64 15 s.b,
    .const64 .i64 16 s.c, .const64 .i64 17 s.d,
    .sliceStore .w64 18 0 9 14 13 24, .sliceStore .w64 19 0 9 15 18 32,
    .sliceStore .w64 20 0 9 16 19 40, .sliceStore .w64 21 0 9 17 20 48,
    .sliceStore .w64 22 0 9 2 21 8, .aluImm .lshr64 23 0 1,
    .aluImm .and64 25 0 1, .const64 .i64 26 18446744073709551615,
    .select .i64 24 25 23 26, .sliceLoad .w64 true 27 0 9 22 8,
    .cmp .ult false 28 24 27, .brCond 28 4 0 0 3 0 0 22,
    .const64 .i64 33 (tagScalar s.fallback), .br 5 3 1 30,
    .aluImm .shl64 34 24 4, .alu .add64 35 9 34,
    .sliceLoad .w64 true 36 0 35 29 (ArrayLayout.dataOff + (8*j).toUInt32), .aluImm .shl64 37 36 1,
    .aluImm .or64 38 37 1, .br 5 4 1 29,
    .aluImm .and64 42 9 1, .brCond 42 12 0 0 6 0 0 32,
    .const64 .i64 43 128, .cmp .ult false 44 9 43,
    .brCond 44 12 0 0 7 0 0 40, .sliceLoad .w64 true 45 0 9 41 0,
    .const64 .i64 46 1, .cmp .ugt true 50 45 46,
    .brCond 50 8 0 0 9 0 0 41, .aluImm .sub64 51 45 1,
    .sliceStore .w64 52 0 9 51 47 0, .br 12 5 0 52,
    .cmp .eq true 53 45 46, .brCond 53 10 0 0 12 0 0 48,
    .call .i64 54 55 procDropLazyIdx 5 1 49, .aluImm .lshr64 56 45 48,
    .aluImm .and64 57 56 255, .aluImm .sub64 59 57 1,
    .const64 .i64 60 3, .cmp .ult false 61 59 60,
    .brCond 61 11 0 0 12 0 0 55, .call .i64 62 63 6 6 1 58,
    .br 12 7 0 63, .ret .i64 31 39]
  #[0,8,31,33,38,9,46]

private def image (s : Table) (j : Nat) : SinterModule :=
  {funcs := runtimeFuncs.push (caller s j), entryFunc := runtimeFuncs.size.toUInt16}

private theorem emitted (s : Table) (j : Fin 2) : code s j.val = image s j.val := by
  obtain ⟨n,lt⟩ := j
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl|rfl <;> path_refl

/-- Checkpoints after the allocator returns and after the size store.
Each equality includes registers, stack, heap and observation log. -/
private def beginAt (m : SinterModule) (x : UInt64) (vs : Arenas) :=
  (start (CompositionalLink.closedEnv m) m.entryFunc [x] #[] vs).getD default
private def mid (s : Table) (x p : UInt64) (v u : ArenaView) (sn : List ObserveSnap) : ExecState :=
  {funcId := runtimeFuncs.size.toUInt16, blkId := 2, pc := 21, frames := [],
   regs := #[x,0,2,0xfffffffffffffff,1,0,0,2,4,p,0,rawArrayHeader 2,0,0,s.a,s.b,s.c,s.d] ++
      Array.replicate 46 0, regsHi := Array.replicate 64 0, arenas := #[v,u], snaps := sn}
private def firstPath := [true,true,true,true,true,false]
private def pre (v u : ArenaView) :=
  (evalCmp .ule false 2 (0x1fffffffffffffff / 2) != 0) = true ∧ Reserve.small v u 4 .array

private def post (p x : UInt64) (v u : ArenaView) (hit : Bool) :=
  (evalCmp .ult false (index x) (rd v p 8) != 0) = hit ∧ release v u p
private def restPath (hit : Bool) := [hit,false,false,false,true,false,false,true,true,false]

private def startRegs (x p : UInt64) :=
  #[x,0,2,0xfffffffffffffff,1,0,0,2,4,p] ++ Array.replicate 54 0
private def routed (x p : UInt64) (v u : ArenaView) (sn : List ObserveSnap) : ExecState :=
  {funcId := runtimeFuncs.size.toUInt16, blkId := 2, pc := 9, frames := [],
   regs := startRegs x p, regsHi := Array.replicate 64 0, arenas := #[v,u], snaps := sn}
private def reserved (v u : ArenaView) :=
  Reserve.init (Reserve.base v u .array 4) (ptr v u) 4
private theorem stores (v u : ArenaView) (s : Table) (x p : UInt64) (j : Nat) (sn : List ObserveSnap) :
    prefixSteps 12 (image s j) (routed x p v u sn) [] =
      (True,some (mid s x p (fill p s (Flat.finish 2 2 p v)) u sn)) := by path_refl
private theorem initial (v u : ArenaView) (s : Table) (x : UInt64) (j : Nat) :
    let m := image s j
    let st := beginAt m x #[v,u]
    ∃ sn, prefixSteps 84 m st firstPath =
      (pre v u,some (routed x (ptr v u) (reserved v u) u sn)) := by
  intro m st
  exact ⟨((prefixSteps 84 m st firstPath).2.getD default).snaps,by path_refl⟩

private theorem hit (v u : ArenaView) (s : Table) (x p : UInt64) (j : Nat) (sn : List ObserveSnap) :
    Path.walk 160 (image s j) (mid s x p v u sn) (restPath true) =
      (post p x v u true,some (.returned (tagScalar (field v p (index x) j)) (enqueue v u p) sn)) :=
  by path_refl

private theorem miss (v u : ArenaView) (s : Table) (x p : UInt64) (j : Nat) (sn : List ObserveSnap) :
    Path.walk 160 (image s j) (mid s x p v u sn) (restPath false) =
      (post p x v u false,some (.returned (tagScalar s.fallback) (enqueue v u p) sn)) :=
  by path_refl

def selected (v : ArenaView) (p x : UInt64) (s : Table) (j : Nat) :=
  if index x < rd v p 8 then field v p (index x) j else s.fallback

/-- No hypothesis about the SSA trace. The two sides use the same
concrete memory at the release call regardless of the selected branch. -/
theorem execute {v u : ArenaView} (s : Table) (x : UInt64) (j : Fin 2)
    (iso : Isolated #[v,u]) (ready : Flat.Ready v u 2 2)
    (drop : release (slab v u s) u (ptr v u)) :
    ∃ log, evalModule 256 (code s j.val) [x] #[v,u] =
      some (.returned (tagScalar (selected (slab v u s) (ptr v u) x s j.val))
        (enqueue (slab v u s) u (ptr v u)) log) := by
  rw [emitted]
  let m := image s j.val
  let a := beginAt m x #[v,u]
  let p := ptr v u
  let z := slab v u s
  obtain ⟨sn,route⟩ := initial v u s x j.val
  let b := routed x p (reserved v u) u sn
  let c := mid s x p z u sn
  have enter : start (CompositionalLink.closedEnv m) m.entryFunc [x] #[] #[v,u] = some a :=
    by path_refl
  have startVs : a.arenas = #[v,u] := by path_refl
  have next : prefixSteps 84 m a firstPath = (pre v u,some b) := route
  have first : SafeSteps m a.arenas 84 a b :=
    prefix_sound (bs := firstPath) (by rw [startVs]; exact iso)
      (by rw [next]; exact ⟨rfl,rfl,ready.lease⟩) (by rw [next])
  have save : prefixSteps 12 m b [] = (True,some c) :=
    stores (reserved v u) u s x p j.val sn
  have second : SafeSteps m b.arenas 12 b c :=
    prefix_sound (bs := []) first.last.1 (by rw [save]; exact trivial) (by rw [save])
  refine ⟨sn,?_⟩
  rw [Run.entered enter,(first.append second).run (by decide)]
  change runSteps 160 m c = _
  by_cases bound : index x < rd z p 8
  · have pathEq := hit z u s x p j.val sn
    rw [Path.walk_ok 160 m c (restPath true) (by
      change (Path.walk 160 (image s j.val) (mid s x p z u sn) _).1
      rw [pathEq]; exact ⟨by simp [evalCmp,bound],drop⟩)]
    simp only [m,c,pathEq,selected,show slab v u s = z from rfl,
      show ptr v u = p from rfl,bound,↓reduceIte]
  · have pathEq := miss z u s x p j.val sn
    rw [Path.walk_ok 160 m c (restPath false) (by
      change (Path.walk 160 (image s j.val) (mid s x p z u sn) _).1
      rw [pathEq]; exact ⟨by simp [evalCmp,bound],drop⟩)]
    simp only [m,c,pathEq,selected,show slab v u s = z from rfl,
      show ptr v u = p from rfl,bound,↓reduceIte]

end Sinter.Assurance.HeapSim.Projection
