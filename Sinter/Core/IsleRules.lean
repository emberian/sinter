/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionIR

/-! Rule composition and operand forms shared by native selection and inversion. -/
set_option autoImplicit false
namespace Sinter.Core
open Sinter.Ir

/-- A rule refines a specification indexed by an arbitrary observation.
    In the native instance an observation is the final emitted window. -/
structure IsleRule {A B O : Type} (fromSpec : A → O → Prop) (toSpec : B → O → Prop) where
  apply? : A → Option B
  sound : ∀ {a b}, apply? a = some b → ∀ o, toSpec b o → fromSpec a o

section
variable {A B C O : Type} {f : A → O → Prop} {g : B → O → Prop} {h : C → O → Prop}

def chainRules (first : IsleRule f g) (second : IsleRule g h) : IsleRule f h where
  apply? a := (first.apply? a).bind second.apply?
  sound := by
    intro a c ok o v
    obtain ⟨b,l,r⟩ := Option.bind_eq_some_iff.mp ok
    exact first.sound l o (second.sound r o v)

theorem chainRules_sound (l : IsleRule f g) (r : IsleRule g h) {a c}
    (ok : (chainRules l r).apply? a = some c) {o} (v : h c o) : f a o :=
  (chainRules l r).sound ok _ v
end

namespace Isle

inductive AmodeX64 where
  | baseDisp (base : Fin 16) (d : Int32)
  | sib (base index : Fin 16) (logScale : Fin 4) (d : Int32)
  | heap (index : Fin 16) (d : Int8)
  deriving DecidableEq

inductive AmodeArm64 where
  | uimm12 (base : Fin 31) (words : Fin 4096)
  | baseIndex (base index : Fin 31)
  | scaled (base index : Fin 31)
  | pair (base : Fin 31) (simm7 : BitVec 7)
  deriving DecidableEq

def pairMode (base : Fin 31) (d : Int) : Option AmodeArm64 :=
  if d % 8 = 0 ∧ -512 ≤ d ∧ d < 512 then some (.pair base (.ofInt 7 (d/8))) else none

inductive CondCode where
  | ult | eq | ne
  deriving DecidableEq, Repr

def CondCode.ir : CondCode → CmpCond
  | .ult => .ult | .eq => .eq | .ne => .ne

def cmpExpr (c : CondCode) := Expr.cmp c.ir false 0 1
def muxExpr := Expr.mux .i64 4 2 3
def divExpr (rem : Bool) := Expr.imm (if rem then .urem64 else .udiv64) 0 3
def indexExpr := Expr.imm .shl64 1 3
def tagExpr := Expr.imm .and64 0 1

def factor64 : UInt64 := 0xaaaaaaaaaaaaaaab
inductive Op where
  | header (store : Bool)
  | field (store : Bool)
  | array (store : Bool)
  | pair (store : Bool)
  | select (c : CondCode)
  | branch (c : CondCode)
  | tagBranch | zeroBranch
  | divide (rem : Bool)
  deriving DecidableEq, Repr

/-- Values V0..V3 are inputs. A select or branch reads the V4 computed
    by the immediately preceding producer. V5 holds the literal zero. -/
inductive ExprDAG where
  | heap (store : Bool) (d : UInt32)
  | indexed (store : Bool) (scaled address : Expr) (d : UInt32)
  | adjacent (store : Bool) (first second : Int)
  | select (pred value : Expr)
  | branch (pred : Expr)
  | compute (e : Expr)
  deriving DecidableEq

def zeroExpr := Expr.cmp .eq false 0 5

def Op.dag : Op → ExprDAG
  | .header w => .heap w 0
  | .field w => .heap w 8
  | .array w => .indexed w indexExpr (.bin .add64 0 4) 24
  | .pair w => .adjacent w 8 16
  | .select c => .select (cmpExpr c) muxExpr
  | .branch c => .branch (cmpExpr c)
  | .tagBranch => .branch tagExpr
  | .zeroBranch => .branch zeroExpr
  | .divide w => .compute (divExpr w)

def assign (d : VReg) (e : Expr) : SRegion := .step (.set {dst := d,expr := e})

def ExprDAG.region? : ExprDAG → Option SRegion
  | .select pred value => some (.seq (assign 4 pred) (assign 3 value))
  | .branch pred => some (.seq (assign 4 pred)
      (.branch 4 (assign 3 (.lit .i64 1)) (assign 3 (.lit .i64 0)) #[3]))
  | .compute e => some (assign 3 e)
  | .indexed _ scale addr _ => some (.seq (assign 4 scale) (assign 3 addr))
  | _ => none

inductive Arch where
  | x64 | arm64
  deriving DecidableEq

/-- Inspect the root, then the producer and its operands. The exact replay
    test also checks register binding, displacement and immediate width. -/
def pred? : Expr → Option CondCode
  | .cmp .eq false 0 1 => some .eq
  | .cmp .ne false 0 1 => some .ne
  | .cmp .ult false 0 1 => some .ult
  | _ => none

def candidate : ExprDAG → Option Op
  | .heap w 0 => some (.header w)
  | .heap w _ => some (.field w)
  | .indexed w (.imm .shl64 _ 3) (.bin .add64 ..) _ => some (.array w)
  | .adjacent w d e => if e == d+8 && (pairMode 1 d).isSome then some (.pair w) else none
  | .select p (.mux ..) => (pred? p).map .select
  | .branch (.imm .and64 _ 1) => some .tagBranch
  | .branch (.cmp .eq false _ 5) => some .zeroBranch
  | .branch p => (pred? p).map .branch
  | .compute (.imm .udiv64 _ 3) => some (.divide false)
  | .compute (.imm .urem64 _ 3) => some (.divide true)
  | _ => none

def recognize (dag : ExprDAG) : Option Op :=
  (candidate dag).filter fun op => decide (op.dag = dag)

/-- Linear flag use is part of the intermediate syntax. There is no
    insertion point between producer and consumer. -/
inductive Form where
  | xmem (store : Bool) (addr : AmodeX64)
  | amem (store : Bool) (first : AmodeArm64) (second : Option AmodeArm64)
  | compare (select : Bool) (cc : CondCode)
  | bit0 | eqZero
  | reciprocal (rem : Bool) (factor : UInt64) (shift : Nat)
  deriving DecidableEq

def form (arch : Arch) : Op → Form
  | .header w => match arch with
    | .x64 => .xmem w (.heap 3 0)
    | .arm64 => .amem w (.baseIndex 16 1) (some (.uimm12 13 0))
  | .field w => match arch with
    | .x64 => .xmem w (.heap 3 8)
    | .arm64 => .amem w (.baseIndex 16 1) (some (.uimm12 13 1))
  | .array w => match arch with
    | .x64 => .xmem w (.sib 3 6 3 24)
    | .arm64 => .amem w (.scaled 1 3) (some (.uimm12 13 3))
  | .pair w => .amem w (.pair 1 1) none
  | .select c => .compare true c
  | .branch c => .compare false c
  | .tagBranch => .bit0
  | .zeroBranch => .eqZero
  | .divide w => match arch with
    | .x64 => .reciprocal w factor64 65
    | .arm64 => .reciprocal w 0xaaaaaaab 33

def Form.operation : Form → Op
  | .xmem w (.heap _ 0) | .amem w (.baseIndex ..) (some (.uimm12 _ 0)) => .header w
  | .xmem w (.heap ..) | .amem w (.baseIndex ..) _ => .field w
  | .amem w (.pair ..) _ => .pair w
  | .xmem w _ | .amem w _ _ => .array w
  | .compare true c => .select c
  | .compare false c => .branch c
  | .bit0 => .tagBranch
  | .eqZero => .zeroBranch
  | .reciprocal w .. => .divide w

theorem form_operation (arch : Arch) (op : Op) : (form arch op).operation = op := by
  cases op <;> cases arch <;> rfl

/-- Rebinding a tile must preserve the complete producer and operand DAG.
    The downstream ISA proof strengthens this observation to machine effects. -/
def operandRule : IsleRule (fun d op => Op.dag op = d) (fun p op => p = op) where
  apply? := recognize
  sound := by
    rintro d op h _ rfl
    unfold recognize at h
    cases e : candidate d with
    | none => simp [e] at h
    | some p =>
      simp [e,Option.filter] at h
      obtain ⟨hp,rfl⟩ := h
      exact hp

def modeRule (a : Arch) : IsleRule (fun p op => p = op) (fun f op => Form.operation f = op) where
  apply? op := some (form a op)
  sound := by
    rintro op f h o eq
    cases h
    exact (form_operation a op).symm.trans eq

def selectForm (a : Arch) := chainRules operandRule (modeRule a)

theorem selected_dag {a d f} (h : (selectForm a).apply? d = some f) :
    f.operation.dag = d := (selectForm a).sound h _ rfl

/-- The memory part of an indexed or field DAG, after evaluating the
    address expression. V0 holds the arena-relative byte offset, V1 the
    data word. The store consumes V2 and produces V3. -/
def access (store : Bool) (d : UInt32) : SRegion := .effect
  (if store then .sliceStore .w64 3 0 0 1 2 d else .sliceLoad .w64 true 1 0 0 2 d)

end Isle
end Sinter.Core
