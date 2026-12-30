/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.SuperblockSched

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Sinter.Core.ScopedAeGraphTest
open Sinter.Ir ScopedAeGraph SuperblockSched

def ret (x : VReg) : SRegion := .effect (.ret .i64 x 0)
def add : Expr := .bin .add64 0 1
def edge (l : UInt16) : SRegion := .step (.edge ⟨l,0,#[],#[]⟩)

def diamond : SRegion :=
  .seq (scalar 2 add) (.join 7
    (.branch 1 (.seq (scalar 3 (.bin .add64 1 0)) (edge 7))
      (.seq (scalar 4 add) (edge 7)) #[])
    (.seq (scalar 5 add) (ret 5)))

def low (r : VReg) : Assign → Bool
  | ⟨_,_,.low x⟩ => r == x
  | _ => false

def reused (r : VReg) : SRegion → Bool
  | .seq (.step (.set a)) _ => low r a
  | _ => false

def diamondGood : SRegion → Bool
  | .seq _ (.join 7 (.branch _ a b _) c) => reused 2 a && reused 2 b && reused 2 c
  | _ => false

theorem diamond_gvn : diamondGood (elaborateRegion 8 diamond) = true := by decide +kernel

def sibling : SRegion := .branch 0 (scalar 2 add) (scalar 3 add) #[]

/-- #tooth The first arm's binding cannot reach its sibling. -/
theorem tooth_no_sibling :
    (match elaborateRegion 8 sibling with
     | .branch _ _ (.step (.set ⟨_,_,.compute⟩)) _ => true
     | _ => false) = true := by decide +kernel

def stale : SRegion :=
  .seq (scalar 2 add) (.seq (scalar 0 (.lit .i64 7)) (.seq (scalar 3 add) (ret 3)))

/-- #tooth Changing a source expires a previously valid expression. -/
theorem tooth_overwrite :
    (match elaborateRegion 8 stale with
     | .seq _ (.seq _ x) => reused 2 x
     | _ => true) = false := by decide +kernel

def nested : SRegion :=
  .loop 1 #[] #[] (.seq (scalar 4 add)
    (.seq (edge 2) (.loop 2 #[] #[]
      (.branch 1 (.seq (scalar 5 (.imm .and64 4 255)) (edge 2))
        (.seq (scalar 6 (.imm .xor64 0 7)) (edge 1)) #[]) #[]))) #[]

def saved : SRegion → Bool
  | .seq (.step (.set ⟨_,_,.saved⟩)) _ => true
  | _ => false

def nestedGood : SRegion → Bool
  | .letVal _ (.letVal (.imm .xor64 0 7) (.loop _ _ _ (.seq (.step (.set ⟨_,_,.saved⟩))
      (.seq _ (.letVal (.imm .and64 4 255) (.loop _ _ _ (.branch _ x y _) _)))) _)) =>
    saved x && saved y
  | _ => false

theorem nested_licm : nestedGood (elaborateRegion 8 nested) = true := by decide +kernel

def dead : SRegion := .seq (scalar 5 add)
  (.seq (scalar 6 (.imm .mul64 5 7)) (ret 1))

theorem dead_chain :
    (match elaborateRegion 8 dead with
     | .seq (.step (.set a)) (.seq (.step (.set b)) _) => low 5 a && low 6 b
     | _ => false) = true := by decide +kernel

def deadDiv := SRegion.seq (scalar 4 (.bin .udiv64 0 1)) (ret 0)

/-- #tooth An unused quotient must still trap on a zero divisor. -/
theorem tooth_dead_div :
    (match elaborateRegion 8 deadDiv with
     | .seq (.step (.set ⟨_,.bin .udiv64 ..,.compute⟩)) _ => true
     | _ => false) = true := by decide +kernel

def pressureTree : SRegion :=
  .seq (scalar 3 (.lit .i64 42))
    (.seq (scalar 4 (.bin .mul64 1 2))
      (.seq (scalar 5 (.mux .i64 0 3 4)) (ret 5)))

theorem heavy_first :
    (match elaborateRegion 8 pressureTree with
     | .seq (.step (.set a)) (.seq (.step (.set b)) _) => a.dst == 4 && b.dst == 3
     | _ => false) = true := by decide +kernel

def callPair (e : Expr) : SRegion :=
  .seq (scalar 3 e) (.seq (.effect (.call .i64 6 0 0 0 0 0))
    (.seq (scalar 4 e) (ret 4)))

def afterCall : SRegion → Bool
  | .seq _ (.seq _ r) => reused 3 r
  | _ => false

theorem remat_policy :
    afterCall (elaborateRegion 8 (callPair (.imm .add64 1 7))) = false ∧
    afterCall (elaborateRegion 8 (callPair (.bin .mul64 0 1))) = true := by decide +kernel

def chain (op : AluOp) (j k : UInt32) : Choice :=
  let g := initial 8
  let a := create g emptySea (.imm op 0 j)
  create (g.record 2 a.expr a.id) a.sea (.imm op 2 k)

theorem associations :
    (chain .and64 255 15).expr = .imm .and64 0 15 ∧
    (chain .add64 16 24).expr = .imm .add64 0 40 ∧
    (chain .shl64 7 12).expr = .imm .shl64 0 19 ∧
    (chain .lshr64 5 8).expr = .imm .lshr64 0 13 ∧
    (chain .ashr64 4 1).expr = .imm .ashr64 0 5 := by decide +kernel

/-- #tooth The ISA masks each shift separately. A sum of 64 cannot wrap. -/
theorem tooth_shift_wrap : (chain .shl64 63 1).expr = .imm .shl64 2 1 := by decide +kernel


def dependentLoop : SRegion :=
  .loop 1 #[] #[] (.seq (scalar 3 add)
    (.seq (scalar 4 (.bin .mul64 2 3))
      (.branch 4 (edge 1) (edge 2) #[]))) #[]

theorem transitive_preheader :
    (match elaborateRegion 8 dependentLoop with
     | .letVal _ (.seq (.step (.set ⟨3,_,.saved⟩))
         (.seq (.step (.set ⟨4,.bin .mul64 ..,.compute⟩))
           (.loop 1 _ _ (.join 1 (.join 1 (.branch ..) _) _) _))) => true
     | _ => false) = true := by decide +kernel

/-- #tooth The edge changes one of the leaves of the dependent tree. -/
theorem tooth_reentry :
    (match elaborateRegion 8 (.loop 1 #[] #[] (.seq (scalar 3 add)
       (.seq (scalar 4 (.bin .mul64 2 3)) (.step (.edge ⟨1,0,#[0],#[4]⟩)))) #[]) with
     | .loop _ _ _ (.seq (.step (.set ⟨3,_,.compute⟩)) _) _ => true
     | _ => false) = true := by decide +kernel

theorem no_dead_preheader :
    (match elaborateRegion 8 (.loop 1 #[] #[] dead #[]) with
     | .loop _ _ _ (.seq (.step (.set a)) _) _ => low 5 a
     | _ => false) = true := by decide +kernel

def viaSwitch : SRegion :=
  .seq (scalar 6 add)
    (.switch 2 #[.seq (.step (.edge ⟨3,0,#[5],#[0]⟩)) (ret 5)]
      (.seq (.effect (.sliceStore .w64 0 0 0 1 0 8)) (ret 1)) #[])

theorem switch_demand : reused 6 (elaborateRegion 8 viaSwitch) = true := by decide +kernel

theorem edge_uses_source :
    reused 6 (elaborateRegion 8 (.seq (scalar 6 add)
      (.seq (.step (.edge ⟨3,0,#[5],#[6]⟩)) (ret 5)))) = false := by decide +kernel

theorem load_kills_both :
    reused 6 (elaborateRegion 8 (.seq (scalar 6 add)
      (.seq (.effect (.sliceLoad .w64 true 6 0 0 0 0)) (ret 6)))) = true := by decide +kernel

def valueDiamond : SRegion :=
  .seq (scalar 2 add) (.seq (scalar 3 add)
    (.seq (scalar 4 (.bin .mul64 2 1))
      (.seq (scalar 5 (.bin .mul64 3 1)) (ret 5))))

theorem gvn_parents :
    (match elaborateRegion 8 valueDiamond with
     | .seq _ (.seq _ (.seq _ tail)) => reused 4 tail
     | _ => false) = true := by decide +kernel

theorem actual_union :
    (chain .add64 1 2).sea.nodes.size = 4 ∧
    (match (chain .add64 1 2).sea.nodes[3]? with
     | some ⟨.union 1 2,_,_,2⟩ => true
     | _ => false) = true := by decide +kernel

theorem constant_and_strength :
    (rewrite ((initial 8).record 0 (.lit .i64 5) 0) (.imm .mul64 0 7)) = .imm .add64 0 30 ∧
    rewrite (initial 8) (.imm .mul64 1 2) = .imm .shl64 1 1 ∧
    rewrite (initial 8) (.mux .i64 0 2 2) = .mov .i64 2 := by decide +kernel

def litPair (call : Bool) : SRegion :=
  let tail := SRegion.seq (scalar 4 (.lit .i64 17)) (ret 4)
  .seq (scalar 3 (.lit .i64 17))
    (if call then .seq (.effect (.call .i64 6 0 0 0 0 0)) tail else tail)

theorem literal_remat :
    (match elaborateRegion 8 (litPair true) with
     | .seq _ (.seq _ (.seq (.step (.set ⟨4,.lit _ 17,.compute⟩)) _)) => true
     | _ => false) = true ∧
    (match elaborateRegion 8 (litPair false) with
     | .seq _ (.seq (.step (.set ⟨4,.mov _ 3,.compute⟩)) _) => true
     | _ => false) = true := by decide +kernel


def seed : ExecState :=
  {funcId := 0, blkId := 0, pc := 0, regs := #[12,19,0,0,0,0,0,0]
   regsHi := #[1,2,3,4,5,6,7,8], frames := [], arenas := #[], snaps := []}

def observe (n : Nat) (r : SRegion) :=
  match evalRegion sampleTailLoopModule emptyCache r n seed with
  | some (_, .next s) => some (rdReg s.regs 4,rdReg s.regsHi 4)
  | some (_, .returned x ..) => some (x,0)
  | _ => none

/-- #tooth Deleting the slots outright would make the first run succeed. -/
theorem tooth_fuel :
    observe 2 (elaborateRegion 8 dead) = none ∧
    observe 3 (elaborateRegion 8 dead) = some (19,0) := by decide +kernel

def highBank : SRegion :=
  .seq (scalar 2 (.lit .i64 3)) (scalar 4 (.imm .mul64 2 7))

/-- #tooth Emitting a literal 21 for the product would destroy high word 5. -/
theorem tooth_high_bank :
    observe 2 (elaborateRegion 8 highBank) = some (21,5) ∧
    observe 2 (.seq (scalar 2 (.lit .i64 3)) (scalar 4 (.lit .i64 21))) = some (21,0) := by
  decide +kernel

def growSea : Nat → PureSea
  | 0 => emptySea
  | n+1 => ((growSea n).intern (.pure (.lit .i64 n.toUInt64) [])).1

theorem rehash_hit :
    (growSea 19).slots.size = 64 ∧
    ((growSea 19).intern (.pure (.lit .i64 7) [])).2 = 7 ∧
    ((growSea 19).intern (.union 2 19)).2 = nullId := by decide +kernel

def layout : Layout :=
  ⟨⟨0,63,64,ByteArray.mk (Array.replicate 80 0)⟩,#[0,32],32,by decide⟩

def p0 : TypedPtr layout := ⟨1,0,.fresh,by decide,rfl,by decide,by decide,by decide⟩
def p8 : TypedPtr layout := ⟨1,8,.fresh,by decide,rfl,by decide,by decide,by decide⟩
def p4 : TypedPtr layout := ⟨1,4,.fresh,by decide,rfl,by decide,by decide,by decide⟩
def input : TypedPtr layout := ⟨0,0,.input,by decide,rfl,by decide,by decide,by decide⟩

abbrev Inst := Op layout
def guardOp : Inst := .guard 2 3 17
def get0 : Inst := .set 4 (.typed p0)
def get8 : Inst := .set 5 (.typed p8)
def put0 : Inst := .write p0 3 (by decide)
def put8 : Inst := .write p8 3 (by decide)
def guest : Inst := .set 4 (.guest 1 0 0)
def div : Inst := .set 4 (.alu .udiv64 2 0)
def mul : Inst := .set 6 (.alu .mul64 4 3)
def plus : Inst := .set 7 (.alu .add64 6 2)
def other : Inst := .set 8 (.alu .add64 2 3)

def entry : SuperblockSched.Exit layout :=
  .next ⟨#[0,32,0,99,0,0,0,0,0],⟨layout.zero.bytes,rfl⟩,#[]⟩

def firstLoad : List Inst → Bool
  | .set 4 (.typed _) :: _ => true
  | _ => false

def hot := [guardOp,other,get0,mul,plus]

theorem typed_hoist :
    firstLoad (scheduleSuperblock hot) = true ∧ firstLoad (scheduleLinear hot) = false := by
  decide +kernel

theorem alias_classes :
    canCross put0 get8 = true ∧ canCross put0 (.set 7 (.typed input)) = true ∧
    canCross put0 (.set 4 (.typed p4)) = false ∧ canCross put0 put8 = true := by decide +kernel

def paired : List Inst → Bool
  | a::b::_ => pair a b
  | _ => false

theorem group_pairs :
    paired (scheduleSuperblock [get0,other,get8]) = true ∧
    paired (scheduleSuperblock [put0,other,put8]) = true := by decide +kernel


/-- #tooth A guard needs the incoming condition and the live cold value. -/
theorem tooth_guard_hazards :
    canCross guardOp (.set 2 (.typed p0)) = false ∧
    canCross guardOp (.set 3 (.typed p0)) = false ∧
    canCross guardOp put0 = false ∧ canCross get0 mul = false := by decide +kernel

theorem nonempty_crossing :
    Cut 5 (hot,entry) (scheduleSuperblock hot,entry) ∧
    (skew layout 5).ObservesWithin (fun k => k.val ≤ 5)
      (Trjitt.SkewSpan.steps tick).of :=
  ⟨⟨by decide,rfl⟩,schedule_skew_ok ..⟩

def result : SuperblockSched.Exit layout → UInt64
  | .trap _ _ => 0
  | .cold _ x _ => x
  | .next s => rdReg s.regs 4

/-- #tooth Bypassing the guard exposes a missing guest arena. -/
theorem tooth_guest :
    canCross guardOp guest = false ∧ canCross guardOp div = false ∧
    result (execute (scheduleSuperblock [guardOp,guest]) entry) = 99 ∧
    result (execute [guest,guardOp] entry) = 0 := by decide +kernel

/-- #tooth A mutated load observes the pre-store bytes. -/
theorem tooth_store_load :
    canCross put0 get0 = false ∧
    result (execute (scheduleSuperblock [put0,get0]) entry) = 99 ∧
    result (execute [get0,put0] entry) = 0 := by decide +kernel

end Sinter.Core.ScopedAeGraphTest

namespace Sinter.Core.ScopedAeGraphTest
open Sinter.Ir

def synthetic (i : Nat) : SRegion :=
  .seq (scalar 7 (.imm .add64 0 i.toUInt32))
    (match i % 4 with
     | 0 => diamond
     | 1 => pressureTree
     | 2 => nested
     | _ => .seq (scalar 5 (.imm .and64 7 255))
          (.seq (scalar 6 (.imm .and64 5 15)) (ret 6)))

def digest : SRegion → Nat
  | .step (.set a) => a.dst.toNat + (match a.src with | .low x => x.toNat | .saved => 11 | _ => 13)
  | .seq a b | .join _ a b | .branch _ a b _ => digest a + digest b
  | .loop _ _ _ b _ | .letVal _ b => 1 + digest b
  | _ => 1

def benchmark : IO Unit := do
  let inputs := (Array.range 1000).map synthetic
  let before ← IO.monoNanosNow
  let mut sum := 0
  for r in inputs do
    sum := sum + digest (elaborateRegion 8 r)
  let dt := (← IO.monoNanosNow) - before
  IO.println s!"{inputs.size} functions, {dt} ns, {dt / inputs.size} ns/function, checksum {sum}"

end Sinter.Core.ScopedAeGraphTest
