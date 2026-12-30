/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionIR

/-! A two-level calculus for structured register programs. A meta binder
can compute a continuation in Lean. An object binder supplies a register
name, never the word living in that register. There is no unquote from
words to static indices. Closed code can be spliced even under loops. -/
set_option autoImplicit false
namespace Sinter.Foundry
open Ir Core

/-- Object primitives. In particular there is no arbitrary slot escape. -/
inductive Op where
  | set (d : VReg) (e : Expr)
  | simd (op : UInt8) (d x y z : VReg) (imm : UInt32)
  | observe (id : UInt32) (tok : VReg)
  | edge (e : Edge)
  | ret (value tok : VReg)

def Op.code : Op → SRegion
  | .set d e => .step (.set ⟨d,e,.compute⟩)
  | .simd op d x y z k => .effect (.fpSimd op d x y z k)
  | .observe i t => .effect (.observePt i t)
  | .edge e => .step (.edge e)
  | .ret x t => .effect (.ret .i64 x t)

/-- A positive grammar on the *actual* backend IR. No CFG fallback,
indirect switch, call, heap access, closure or environment lookup. -/
inductive Pure : SRegion → Prop
  | primitive (op : Op) : Pure op.code
  | seq {a b} : Pure a → Pure b → Pure (.seq a b)
  | branch {a b} (x : VReg) : Pure a → Pure b → Pure (.branch x a b #[])
  | join {a b} (h : UInt16) : Pure a → Pure b → Pure (.join h a b)
  | loop {b} (h : UInt16) (ps : Array VReg) : Pure b → Pure (.loop h ps ps b #[])

abbrev Object := {r : SRegion // Pure r}

/-- The parameter is the signature being interpreted. At the bottom of
a tower it is Op. A dictionary/function passed to metaLet is static. -/
inductive Staged (α : Type) where
  | quote (a : α)
  | metaLet (v : UInt64) (body : UInt64 → Staged α)
  | metaIf (test : Bool) (yes no : Staged α)
  | seq (a b : Staged α)
  | branch (x : VReg) (yes no : Staged α)
  | join (label : UInt16) (env : List UInt64) (head tail : Staged α)
  | loop (label : UInt16) (ps : Array VReg) (body : Staged α)

abbrev Meta := Staged Op

variable {α : Type}

def Staged.run (interpret : α → Run) : Staged α → Run
  | .quote a => interpret a
  | .metaLet v f => (f v).run interpret
  | .metaIf b y n => if b then y.run interpret else n.run interpret
  | .seq a b => fun k s => thenRun (a.run interpret k s) (b.run interpret)
  | .branch x y n => fun k s =>
    if rdReg s.regs x != 0 then y.run interpret k s else n.run interpret k s
  | .join h _ a b => fun k s => thenRun (a.run interpret k s) fun j t =>
    if t.blkId == h then b.run interpret j t else some (j,.next t)
  | .loop h _ b => fun k s => iterate h (b.run interpret) k k s

def Op.run (m : SinterModule) : Op → Run
  | .set d e => atomRun emptyCache (.set ⟨d,e,.compute⟩)
  | .simd op d x y z k => effectRun m (.fpSimd op d x y z k)
  | .observe i t => effectRun m (.observePt i t)
  | .edge e => atomRun emptyCache (.edge e)
  | .ret x t => effectRun m (.ret .i64 x t)

theorem Op.code_sound (m : SinterModule) (op : Op) :
    evalRegion m emptyCache op.code = Op.run m op := by
  cases op <;> simp only [code,evalRegion,Op.run]

def erase : Meta → Object
  | .quote op => ⟨op.code,.primitive op⟩
  | .metaLet v f => erase (f v)
  | .metaIf b y n => if b then erase y else erase n
  | .seq a b => ⟨.seq (erase a).val (erase b).val,.seq (erase a).property (erase b).property⟩
  | .branch x a b => ⟨.branch x (erase a).val (erase b).val #[],
      .branch x (erase a).property (erase b).property⟩
  | .join h _ a b => ⟨.join h (erase a).val (erase b).val,
      .join h (erase a).property (erase b).property⟩
  | .loop h ps b => ⟨.loop h ps ps (erase b).val #[],.loop h ps (erase b).property⟩

/-- Erasure is conservative even at zero fuel, for arbitrary inputs,
traps, internal exits and observation traces. -/
theorem strongConservativity (t : Meta) :
    Pure (erase t).val ∧ ∀ m, evalRegion m emptyCache (erase t).val = t.run (Op.run m) := by
  refine ⟨(erase t).property,?_⟩
  intro m
  induction t with
  | metaIf b a c ia ic => cases b <;> simp [erase,Staged.run,ia,ic]
  | _ => simp only [erase,Staged.run,evalRegion,Op.code_sound, *]

/-- The image is exactly the object grammar, including open exits.
Introducing staging does not force even one extra primitive or test. -/
theorem retraction {r : SRegion} (hr : Pure r) : ∃ t : Meta, (erase t).val = r := by
  induction hr with
  | primitive op => exact ⟨.quote op,rfl⟩
  | seq _ _ ia ib =>
    obtain ⟨a,rfl⟩ := ia
    obtain ⟨b,rfl⟩ := ib
    exact ⟨.seq a b,rfl⟩
  | branch x _ _ ia ib =>
    obtain ⟨a,rfl⟩ := ia
    obtain ⟨b,rfl⟩ := ib
    exact ⟨.branch x a b,rfl⟩
  | join h _ _ ia ib =>
    obtain ⟨a,rfl⟩ := ia
    obtain ⟨b,rfl⟩ := ib
    exact ⟨.join h [] a b,rfl⟩
  | loop h ps _ ih =>
    obtain ⟨b,rfl⟩ := ih
    exact ⟨.loop h ps b,rfl⟩

/-! Surface elaboration. Resolve names from the innermost binding out.
Report both the declaration site and the lexical distance (zero based).
Check even the untaken arm. -/
inductive Binding where
  | staticWord (value : UInt64)
  | object (x : VReg)

structure Binder where
  name : String
  site : Nat
  value : Binding

inductive Blame where
  | unbound (name : String) (useSite : Nat)
  | leak (name : String) (bindingSite distance useSite : Nat) (reg : VReg)
  deriving Repr, DecidableEq

inductive Raw where
  | quote (op : Op)
  | bind (b : Binder) (body : Raw)
  | metaIf (name : String) (site : Nat) (yes no : Raw)
  | objectIf (name : String) (site : Nat) (yes no : Raw)
  | seq (a b : Raw)

def resolve (ctx : List Binder) (name : String) (site : Nat) : Except Blame (Binder × Nat) :=
  match ctx.zipIdx.find? (fun p => p.1.name == name) with
  | some p => .ok p
  | none => .error (.unbound name site)

def checkStaging (ctx : List Binder) : Raw → Except Blame Meta
  | .quote op => .ok (.quote op)
  | .bind b body => checkStaging (b::ctx) body
  | .seq a b => do return .seq (← checkStaging ctx a) (← checkStaging ctx b)
  | .metaIf x site y n => do
    let (b,d) ← resolve ctx x site
    match b.value with
    | .object r => throw (.leak x b.site d site r)
    | .staticWord k => return .metaIf (k != 0) (← checkStaging ctx y) (← checkStaging ctx n)
  | .objectIf x site y n => do
    let (b,_) ← resolve ctx x site
    let a ← checkStaging ctx y
    let c ← checkStaging ctx n
    match b.value with
    | .object r => return .branch r a c
    | .staticWord k => return .metaIf (k != 0) a c

theorem blame_exact {ctx : List Binder} {name : String} {decl d site : Nat} {r : VReg}
    (hit : resolve ctx name site = .ok (⟨name,decl,.object r⟩,d)) (y n : Raw) :
    checkStaging ctx (.metaIf name site y n) = .error (.leak name decl d site r) := by
  rw [checkStaging,hit]; rfl

/-- #tooth A shadowing dynamic binder underneath another let. -/
theorem tooth_dynamic_meta_branch :
    let arm := Raw.quote (.ret 0 1)
    checkStaging [] (.bind ⟨"pc",2,.staticWord 1⟩ (.bind ⟨"pc",7,.object 4⟩
      (.bind ⟨"key",8,.staticWord 0⟩ (.metaIf "pc" 12 arm arm)))) =
      .error (.leak "pc" 7 1 12 4) := by rfl

end Sinter.Foundry
