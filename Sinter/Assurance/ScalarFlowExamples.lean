/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarFlow

/-! Instantiations on the production ownership pass and linker. The
recursive join transports two words on every backedge. Its accumulator
survives arbitrarily many updates and is the actual return value. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace Sinter.Assurance.Lowering.ScalarFlow
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation

private def binary (body : AnfExp) : AnfModule := ⟨[{
  name := "scalar",params := [(0,.owned),(1,.owned)],
  signature := .scalars [0,1,2,3,4,5] true,body}],0⟩

private theorem fits {e : RcEnv} {a : AnfAtom} {x : UInt64}
    (read : e.peekAtom a = .ok (.scalar x)) (bound : x.toNat < 2^63) : FitsAtom e a := by
  intro y h
  rw [read] at h
  cases h
  exact .inl bound

private theorem pair {e : RcEnv} {a b : AnfAtom}
    (ha : FitsAtom e a) (hb : FitsAtom e b) : FitsAtoms e [a,b] := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact ha
  · exact hb

/-- The two stages on a concrete source and argument family. The
physical execution is derived for every formatted world with any number
of guest arenas. No evaluation or successful validation is assumed. -/
def Verified (p : AnfModule) (xs : List UInt64) (v : UInt64) :=
  let rc := perceusCompileModule p
  let inputs := xs.map PureVal.scalar
  PureWf p ∧ TableFits rc ∧ checkModuleWf (linked rc) = true ∧
    (∃ n, evalPureModule n p inputs = some (.scalar v)) ∧ ScalarSteps rc inputs ∧
    Owned rc inputs (.scalar v) (.scalar v) {} ∧
    ∀ w, HeapOK w → HeapLimit w →
      ScalarArgs inputs (xs.map tagScalar) w ∧
      ∃ r : Run, r.args = xs.map tagScalar ∧ r.initial = w ∧ r.result = .answer (tagScalar v) ∧
        r.final = w.views ∧ r.exec (linked rc) ∧ r.exec (optimized rc) ∧
        r.safe (linked rc) ∧ r.decoded (.scalar v) {}

private theorem verified {p : AnfModule} {xs : List UInt64} {v : UInt64}
    (cert : Entry (perceusCompileModule p) xs v)
    (wf : PureWf p) (check : checkModuleWf (image p) = true)
    (pure : ∃ n, evalPureModule n p (xs.map PureVal.scalar) = some (.scalar v)) :
    Verified p xs v := by
  refine ⟨wf,TableFits.of_wf check,check,pure,cert.source.1,cert.owned,?_⟩
  intro w ok limit
  have packed := (scalar_args ok limit xs cert.1 _).mpr rfl
  exact ⟨packed,cert.returns packed⟩

namespace Transfer

private def step := AnfExp.ifScalar (.var 2)
    (.letVal 4 (.prim .sub64 (.var 2) (.scalar 1))
      (.letVal 5 (.prim .add (.var 3) (.scalar 1)) (.jmp 5 [.var 4,.var 5])))
    (.ret (.var 3))

def source := binary (.jp 5 [2,3] step (.jmp 5 [.var 0,.var 1]))

def rc := perceusCompileModule source

private def body := AnfExp.ifScalar (.var 2)
  (.letVal 4 (.prim .sub64 (.var 2) (.scalar 1)) (.drop 2
    (.letVal 5 (.prim .add (.var 3) (.scalar 1)) (.drop 3 (.jmp 5 [.var 4,.var 5])))))
  (.drop 2 (.ret (.var 3)))

private def loop : RcJp := ⟨5,[2,3],body⟩
private def env (x y : UInt64) : RcEnv := {owned := [(3,.scalar y),(2,.scalar x)]}

private def ops : List SinterSlot := [
  .observePt 100 2,.br 1 4 2 2,.observePt 101 5,.aluImm .lshr64 6 3 1,
  .brCond 6 2 6 0 3 6 0 5,.aluImm .lshr64 9 3 1,.const64 .i64 10 1,.alu .sub64 11 9 10,
  .aluImm .lshr64 12 4 1,.aluImm .add64 13 12 1,
  .aluImm .shl64 14 13 1,.aluImm .or64 15 14 1,
  .aluImm .shl64 16 11 1,.aluImm .or64 17 16 1,.br 1 6 2 7,.ret .i64 4 8]

private structure Layout (f : SinterFunc) : Prop where
  decode : f.decodeAllSlots = some ops
  head : f.blocks[1]? = some ⟨2,5,2,2,5⟩
  step : f.blocks[2]? = some ⟨5,15,6,0,7⟩
  done : f.blocks[3]? = some ⟨15,16,6,0,8⟩
  empty : f.getArgs 6 0 = some []
  formal : f.getArgs 2 2 = some [3,4]
  first : f.getArgs 4 2 = some [0,1]
  back : f.getArgs 6 2 = some [17,15]

private structure Scratch where
  a : UInt64 := 0
  b : UInt64 := 0
  cond : UInt64 := 0
  prev : UInt64 := 0
  one : UInt64 := 0
  dec : UInt64 := 0
  acc : UInt64 := 0
  inc : UInt64 := 0
  yi : UInt64 := 0
  yt : UInt64 := 0
  xi : UInt64 := 0
  xt : UInt64 := 0

private def head (x y : UInt64) (s : Scratch) : Cursor :=
  ⟨1,2,#[s.a,s.b,0,tagScalar x,tagScalar y,0,s.cond,0,0,s.prev,s.one,s.dec,s.acc,s.inc,
    s.yi,s.yt,s.xi,s.xt]⟩

private theorem iterate {f : SinterFunc} (layout : Layout f)
    (x y : UInt64) (small : x.toNat + y.toNat < 2^63) (s : Scratch) :
    Plan f (x+y) (env x y) [loop] body (head x y s) := by
  induction hx : x.toNat generalizing x y s with
  | zero =>
    have z : x = 0 := UInt64.toNat_inj.mp hx
    subst x
    rw [UInt64.zero_add]
    have sy : y.toNat < 2^63 := by omega
    refine .emit (i := .observePt 101 5) (Slot.of_decode layout.decode rfl) .observe ?_
    refine .emit (i := .aluImm .lshr64 6 3 1) (Slot.of_decode layout.decode rfl)
      (.imm (x := 0) (congrArg some (untagScalar_tagScalar _ (by decide)))) ?_
    refine .branch (x := 0) (r := 6) (tok := 5) rfl (fits (x := 0) rfl (by decide))
      (Slot.of_decode layout.decode rfl) Iff.rfl
      (.bind layout.step layout.empty layout.empty) (.bind layout.done layout.empty layout.empty)
      (fun nz => (nz rfl).elim) (fun _ => ?_)
    exact .drop (u := 0) (rest := {owned := [(3,.scalar y)]}) rfl
      (.ret (ty := .i64) (r := 4) (tok := 8) (rest := {}) rfl (fits rfl sy) (.inl sy)
        (Slot.of_decode layout.decode rfl) rfl)
  | succ n ih =>
    have sx : x.toNat < 2^63 := by omega
    have sy : y.toNat < 2^63 := by omega
    have nz : x ≠ 0 := by intro h; subst x; simp at hx
    have dec : (x-1).toNat = n := by
      rw [UInt64.toNat_sub_of_le x 1 (by change 1 ≤ x.toNat; omega)]
      change x.toNat - 1 = n
      omega
    have inc : (y+1).toNat = y.toNat + 1 := by
      rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by change y.toNat + 1 < 2^64; omega)]
      rfl
    have sd : (x-1).toNat < 2^63 := by omega
    have si : (y+1).toNat < 2^63 := by omega
    have sum : x+y = (x-1)+(y+1) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add,UInt64.toNat_add,dec,inc,hx]
      congr 1; omega
    have shift := congrArg some (untagScalar_tagScalar x sx)
    refine .emit (i := .observePt 101 5) (Slot.of_decode layout.decode rfl) .observe ?_
    refine .emit (i := .aluImm .lshr64 6 3 1) (Slot.of_decode layout.decode rfl) (.imm (x := x) shift) ?_
    refine .branch (x := x) (r := 6) (tok := 5) rfl (fits rfl sx)
      (Slot.of_decode layout.decode rfl) Iff.rfl
      (.bind layout.step layout.empty layout.empty) (.bind layout.done layout.empty layout.empty)
      (fun _ => ?_) (fun z => (nz z).elim)
    refine .prim (x := x) (y := 1) rfl rfl (fun _ => ⟨sx,by decide,sd⟩) ?_
    refine .drop (u := x) (rest := {owned := [(4,.scalar (x-1)),(3,.scalar y)]}) rfl ?_
    refine .prim (x := y) (y := 1) rfl rfl (fun _ => ⟨sy,by decide,si⟩) ?_
    refine .drop (u := y) (rest := {owned := [(5,.scalar (y+1)),(4,.scalar (x-1))]}) rfl ?_
    refine .jump (jp := loop) (xs := [.scalar (x-1),.scalar (y+1)]) (rest := {})
      rfl rfl (pair (fits rfl sd) (fits rfl si)) rfl ?_
    refine Plan.cut ⟨2,5,#[s.a,s.b,0,tagScalar x,tagScalar y,0,x,0,0,s.prev,s.one,s.dec,s.acc,s.inc,
      s.yi,s.yt,s.xi,s.xt]⟩ (by witness_refl) ?_
    refine .emit (i := .aluImm .lshr64 9 3 1) (Slot.of_decode layout.decode rfl) (.imm (x := x) shift) ?_
    refine .emit (i := .const64 .i64 10 1) (Slot.of_decode layout.decode rfl) .const ?_
    refine .emit (i := .alu .sub64 11 9 10) (Slot.of_decode layout.decode rfl) (.alu (x := x-1) rfl) ?_
    refine Plan.cut ⟨2,8,#[s.a,s.b,0,tagScalar x,tagScalar y,0,x,0,0,x,1,x-1,s.acc,s.inc,
      s.yi,s.yt,s.xi,s.xt]⟩ (by witness_refl) ?_
    refine .emit (i := .aluImm .lshr64 12 4 1) (Slot.of_decode layout.decode rfl)
      (.imm (x := y) (congrArg some (untagScalar_tagScalar y sy))) ?_
    refine .emit (i := .aluImm .add64 13 12 1) (Slot.of_decode layout.decode rfl) (.imm (x := y+1) rfl) ?_
    refine Plan.cut ⟨2,10,#[s.a,s.b,0,tagScalar x,tagScalar y,0,x,0,0,x,1,x-1,y,y+1,
      s.yi,s.yt,s.xi,s.xt]⟩ (by witness_refl) ?_
    refine .emit (i := .aluImm .shl64 14 13 1) (Slot.of_decode layout.decode rfl) (.imm (x := (y+1) <<< 1) rfl) ?_
    refine .emit (i := .aluImm .or64 15 14 1) (Slot.of_decode layout.decode rfl) (.imm (x := tagScalar (y+1)) rfl) ?_
    refine Plan.cut ⟨2,12,#[s.a,s.b,0,tagScalar x,tagScalar y,0,x,0,0,x,1,x-1,y,y+1,
      (y+1) <<< 1,tagScalar (y+1),s.xi,s.xt]⟩ (by witness_refl) ?_
    refine .emit (i := .aluImm .shl64 16 11 1) (Slot.of_decode layout.decode rfl) (.imm (x := (x-1) <<< 1) rfl) ?_
    refine .emit (i := .aluImm .or64 17 16 1) (Slot.of_decode layout.decode rfl) (.imm (x := tagScalar (x-1)) rfl) ?_
    refine .emit (i := .br 1 6 2 7) (Slot.of_decode layout.decode rfl)
      (.jump (.bind layout.head layout.back layout.formal)) ?_
    refine Plan.cut (head (x-1) (y+1) ⟨s.a,s.b,x,x,1,x-1,y,y+1,(y+1) <<< 1,tagScalar (y+1),
      (x-1) <<< 1,tagScalar (x-1)⟩) (by witness_refl) ?_
    rw [sum]
    exact ih (x-1) (y+1) (by omega) _ dec

private def fn := (linked rc).funcs[(linked rc).entryFunc.toNat]!

private theorem layout : Layout fn := by
  constructor <;> witness_refl

theorem entry (x y : UInt64) (small : x.toNat + y.toNat < 2^63) :
    Entry rc [x,y] (x+y) := by
  let d := rc.funcs[0]!
  have sx : x.toNat < 2^63 := by omega
  have sy : y.toNat < 2^63 := by omega
  refine ⟨?_,d,fn,⟨0,2,0,2,2⟩,[0,1],rfl,rfl,by witness_refl,by witness_refl,by witness_refl,rfl,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact .inl sx
    · exact .inl sy
  have size : fn.numRegs = 18 := by witness_refl
  rw [size]
  refine .join ?_
  refine .jump (jp := loop) (rest := {}) (xs := [.scalar x,.scalar y]) rfl rfl
    (pair (fits rfl sx) (fits rfl sy)) rfl ?_
  refine .emit (i := .observePt 100 2) (Slot.of_decode layout.decode rfl) .observe ?_
  refine .emit (i := .br 1 4 2 2) (Slot.of_decode layout.decode rfl)
    (.jump (.bind layout.head layout.first layout.formal)) ?_
  exact iterate layout x y small {a := tagScalar x,b := tagScalar y}

private def startEnv (binders : PureEnv) (x y : UInt64) :=
  binders.bindMany [2,3] [.scalar x,.scalar y]

private theorem pure_loop (binders : PureEnv) (x y : UInt64) :
    ∃ k, evalPureExp k source.funcs (startEnv binders x y)
      [⟨5,[2,3],binders,step⟩] step = some (.scalar (x+y)) := by
  induction hx : x.toNat generalizing x y with
  | zero =>
    have z : x = 0 := UInt64.toNat_inj.mp hx
    subst x
    rw [UInt64.zero_add]
    exact ⟨2,rfl⟩
  | succ n ih =>
    have nz : x ≠ 0 := by intro h; subst x; simp at hx
    have dec : (x-1).toNat = n := by
      rw [UInt64.toNat_sub_of_le x 1 (by change 1 ≤ x.toNat; omega)]
      change x.toNat - 1 = n
      omega
    obtain ⟨k,run⟩ := ih (x-1) (y+1) dec
    have sum : x+y = (x-1)+(y+1) := by
      rw [UInt64.add_comm y 1,← UInt64.add_assoc,UInt64.sub_add_cancel]
    refine ⟨k+4,?_⟩
    rw [sum]
    unfold step
    rw [evalPureExp]
    simp only [show evalPureAtom (startEnv binders x y) (.var 2) = some (.scalar x) from rfl,
      bne_iff_ne]
    rw [ite_eq_left nz]
    exact run

theorem verified (x y : UInt64) (small : x.toNat + y.toNat < 2^63) :
    Verified source [x,y] (x+y) := by
  refine ScalarFlow.verified (entry x y small) ?_ ?_ ?_
  · refine ⟨⟨Nat.zero_lt_succ _,?_⟩,rfl⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,source,binary,step,AlphaHygiene.markAll,AlphaHygiene.scan,
      AlphaHygiene.mark,BitSet.contains_empty,BitSet.contains_insert]
  · rw [image,linked_wf_suffix]; witness_refl
  · obtain ⟨k,run⟩ := pure_loop [(1,.scalar y),(0,.scalar x)] x y
    exact ⟨k+2,run⟩

/-- The program works at any entry ordinal, with arbitrary other
declarations. The table may require generated auxiliary functions. -/
theorem in_table {p : AnfModule} (atEntry : p.funcs[p.entryFunc]? = some source.funcs[0]!)
    (fit : TableFits (perceusCompileModule p)) (x y : UInt64)
    (small : x.toNat + y.toNat < 2^63) :
    Entry (perceusCompileModule p) [x,y] (x+y) := by
  apply (entry x y small).relocate fit
  · simp only [perceusCompileModule,compileDeclsIndexed_eq,List.getElem?_map,atEntry]
    witness_refl
  · intro d get
    obtain rfl := Option.some.inj get
    rfl
  · intro d f get em
    obtain rfl := Option.some.inj get
    obtain ⟨⟨enabled,table,size,fuel,one,self,two,three,drop⟩,base,_,budget,rfl⟩ := em
    dsimp only at base budget
    subst size fuel
    witness_refl

end Transfer

namespace Product

/-- The fallback may even be outside the immediate domain provided the
product is nonzero. The dead arm is validated but never materialized. -/
def source (fallback : UInt64) := binary (
  .letVal 2 (.prim .mul (.var 0) (.var 1))
    (.ifScalar (.var 2)
      (.letVal 3 (.prim .add (.var 2) (.scalar 3)) (.ret (.var 3)))
      (.ret (.scalar fallback))))

def result (x y fallback : UInt64) := if x*y != 0 then x*y+3 else fallback

private def ops (fallback : UInt64) : List SinterSlot := [
  .observePt 100 2,.aluImm .lshr64 3 0 1,.aluImm .lshr64 4 1 1,.alu .mul64 5 3 4,
  .const64 .i64 6 0x7fffffffffffffff,.alu .and64 7 5 6,
  .aluImm .shl64 8 5 1,.aluImm .or64 9 8 1,.brCond 7 1 2 0 2 2 0 2,
  .aluImm .lshr64 12 9 1,.aluImm .add64 13 12 3,.aluImm .shl64 14 13 1,
  .aluImm .or64 15 14 1,.ret .i64 15 10,.const64 .i64 16 (tagScalar fallback),.ret .i64 16 11]

private def fn (fallback : UInt64) :=
  let m := image (source fallback)
  m.funcs[m.entryFunc.toNat]!

private theorem decode (z : UInt64) : (fn z).decodeAllSlots = some (ops z) := by witness_refl

theorem entry (x y z : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63)
    (room : (x*y).toNat + 3 < 2^63) (fallback : x*y = 0 → Taggable z) :
    Entry (perceusCompileModule (source z)) [x,y] (result x y z) := by
  let d := (perceusCompileModule (source z)).funcs[0]!
  have sp : (x*y).toNat < 2^63 := by omega
  have sa : (x*y+3).toNat < 2^63 := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by change (x*y).toNat + 3 < 2^64; omega)]
    exact room
  have shift := congrArg some (untagScalar_tagScalar (x*y) sp)
  have mask : (x*y &&& 0x7fffffffffffffff) = x*y :=
    (Scalar.untag_tag_mask _).symm.trans (untagScalar_tagScalar _ sp)
  refine ⟨?_,d,fn z,⟨0,9,0,2,2⟩,[0,1],rfl,rfl,by witness_refl,by witness_refl,by witness_refl,rfl,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact .inl sx
    · exact .inl sy
  have size : (fn z).numRegs = 17 := by witness_refl
  have left : (fn z).blocks[1]? = some ⟨9,14,2,0,10⟩ := by witness_refl
  have right : (fn z).blocks[2]? = some ⟨14,16,2,0,11⟩ := by witness_refl
  have empty : (fn z).getArgs 2 0 = some [] := by witness_refl
  have code := decode z
  rw [size]
  refine .prim (x := x) (y := y) rfl rfl (fun _ => ⟨sx,sy,sp⟩) ?_
  refine .drop (u := x) (rest := {owned := [(2,.scalar (x*y)),(1,.scalar y)]}) rfl ?_
  refine .drop (u := y) (rest := {owned := [(2,.scalar (x*y))]}) rfl ?_
  refine .emit (i := .observePt 100 2) (Slot.of_decode code rfl) .observe ?_
  refine .emit (i := .aluImm .lshr64 3 0 1) (Slot.of_decode code rfl)
    (.imm (x := x) (congrArg some (untagScalar_tagScalar x sx))) ?_
  refine .emit (i := .aluImm .lshr64 4 1 1) (Slot.of_decode code rfl)
    (.imm (x := y) (congrArg some (untagScalar_tagScalar y sy))) ?_
  refine Plan.cut ⟨0,3,#[tagScalar x,tagScalar y,0,x,y,0,0,0,0,0,0,0,0,0,0,0,0]⟩ (by witness_refl) ?_
  refine .emit (i := .alu .mul64 5 3 4) (Slot.of_decode code rfl) (.alu (x := x*y) rfl) ?_
  refine .emit (i := .const64 .i64 6 0x7fffffffffffffff) (Slot.of_decode code rfl) .const ?_
  refine .emit (i := .alu .and64 7 5 6) (Slot.of_decode code rfl) (.alu (x := x*y) (congrArg some mask)) ?_
  refine Plan.cut ⟨0,6,#[tagScalar x,tagScalar y,0,x,y,x*y,0x7fffffffffffffff,x*y,
    0,0,0,0,0,0,0,0,0]⟩ (by witness_refl) ?_
  refine .emit (i := .aluImm .shl64 8 5 1) (Slot.of_decode code rfl) (.imm (x := (x*y) <<< 1) rfl) ?_
  refine .emit (i := .aluImm .or64 9 8 1) (Slot.of_decode code rfl) (.imm (x := tagScalar (x*y)) rfl) ?_
  refine .branch (x := x*y) (r := 7) (tok := 2) rfl (fits rfl sp)
    (Slot.of_decode code rfl) Iff.rfl (.bind left empty empty) (.bind right empty empty) ?_ ?_
  · intro nz
    rw [result,ite_eq_left (by simpa using nz : (x*y != 0) = true)]
    refine .prim (x := x*y) (y := 3) rfl rfl (fun _ => ⟨sp,by decide,sa⟩) ?_
    refine .drop (u := x*y) (rest := {owned := [(3,.scalar (x*y+3))]}) rfl ?_
    refine Plan.cut ⟨1,9,#[tagScalar x,tagScalar y,0,x,y,x*y,0x7fffffffffffffff,x*y,
      (x*y) <<< 1,tagScalar (x*y),0,0,0,0,0,0,0]⟩ (by witness_refl) ?_
    refine .emit (i := .aluImm .lshr64 12 9 1) (Slot.of_decode code rfl) (.imm (x := x*y) shift) ?_
    refine .emit (i := .aluImm .add64 13 12 3) (Slot.of_decode code rfl) (.imm (x := x*y+3) rfl) ?_
    refine .emit (i := .aluImm .shl64 14 13 1) (Slot.of_decode code rfl) (.imm (x := (x*y+3) <<< 1) rfl) ?_
    refine .emit (i := .aluImm .or64 15 14 1) (Slot.of_decode code rfl)
      (.imm (x := tagScalar (x*y+3)) rfl) ?_
    refine Plan.cut ⟨1,13,#[tagScalar x,tagScalar y,0,x,y,x*y,0x7fffffffffffffff,x*y,
      (x*y) <<< 1,tagScalar (x*y),0,0,x*y,x*y+3,(x*y+3) <<< 1,tagScalar (x*y+3),0]⟩
      (by witness_refl) ?_
    exact .ret (ty := .i64) (r := 15) (tok := 10) (rest := {}) rfl (fits rfl sa)
      (.inl sa) (Slot.of_decode code rfl) rfl
  · intro zero
    rw [result,ite_eq_right (by simp [zero] : ¬ (x*y != 0) = true)]
    refine .drop (u := x*y) (rest := {}) rfl ?_
    refine .emit (i := .const64 .i64 16 (tagScalar z)) (Slot.of_decode code rfl) .const ?_
    exact .ret (ty := .i64) (r := 16) (tok := 11) (rest := {}) rfl
      (FitsAtom.literal (fallback zero)) (fallback zero) (Slot.of_decode code rfl) rfl

theorem verified (x y z : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63)
    (room : (x*y).toNat + 3 < 2^63) (fallback : x*y = 0 → Taggable z) :
    Verified (source z) [x,y] (result x y z) := by
  refine ScalarFlow.verified (entry x y z sx sy room fallback) ?_ ?_ ?_
  · refine ⟨⟨Nat.zero_lt_succ _,?_⟩,rfl⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,source,binary,AlphaHygiene.markAll,AlphaHygiene.scan,
      AlphaHygiene.mark,BitSet.contains_empty,BitSet.contains_insert]
  · rw [image,linked_wf_suffix]; witness_refl
  · refine ⟨4,?_⟩
    change evalPureExp 2 (source z).funcs [(2,.scalar (x*y)),(1,.scalar y),(0,.scalar x)] []
      (if x*y != 0 then .letVal 3 (.prim .add (.var 2) (.scalar 3)) (.ret (.var 3))
       else .ret (.scalar z)) = some (.scalar (result x y z))
    unfold result
    split <;> rfl

/-- The fallback needs a valid representation precisely on the zero arm. -/
theorem entry_iff (x y z : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63)
    (room : (x*y).toNat + 3 < 2^63) :
    Entry (perceusCompileModule (source z)) [x,y] (result x y z) ↔ (x*y = 0 → Taggable z) := by
  refine ⟨fun cert zero => ?_,entry x y z sx sy room⟩
  simpa [result,zero] using cert.taggable

end Product

end Sinter.Assurance.Lowering.ScalarFlow
