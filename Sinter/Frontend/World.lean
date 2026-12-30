-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

/-! The effect token orders primitive calls in SSA. At the ANF boundary
    a successful action and a failed one each pass exactly one field.
    In particular this tag order is opposite to Except's. -/
set_option autoImplicit false
namespace Sinter.Frontend.World

open Sinter.Perceus

/-- Saturated filesystem primitives. Standard streams use the same port
    as open handles, but borrow their descriptor for the process lifetime. -/
def fileOp? (name : String) (arity : Nat) : Option ProcessOp := do
  match name, arity with
  | "IO.FS.Handle.mk", 2 | "IO.Prim.Handle.mk", 2 => some .openHandle
  | "IO.FS.Handle.read", 2 | "IO.Prim.Handle.read", 2 | "IO.FS.Stream.read", 2 => some .readHandle
  | "IO.FS.Handle.write", 2 | "IO.Prim.Handle.write", 2 | "IO.FS.Stream.write", 2 => some .writeBytes
  | "IO.FS.Handle.putStr", 2 | "IO.Prim.Handle.putStr", 2 | "IO.FS.Stream.putStr", 2 => some .write
  | "IO.FS.Handle.getLine", 1 | "IO.Prim.Handle.getLine", 1 | "IO.FS.Stream.getLine", 1 => some .getLine
  | "IO.FS.Handle.isEof", 1 | "IO.Prim.Handle.isEof", 1 => some .isEof
  | "IO.FS.readFile", 1 => some .readFile
  | "IO.FS.writeFile", 2 => some .writeFile
  | "IO.FS.readBinFile", 1 => some .readBinFile
  | "IO.FS.writeBinFile", 2 => some .writeBinFile
  | "IO.FS.createDir", 1 => some .createDir
  | "IO.FS.createDirAll", 1 => some .createDirAll
  | "IO.FS.rename", 2 => some .rename
  | "IO.Prim.setAccessRights", 2 => some .chmod
  | "IO.FS.removeFile", 1 => some .removeFile
  | "System.FilePath.metadata", 1 => some .metadata
  | "System.FilePath.symlinkMetadata", 1 => some .symlinkMetadata
  | "System.FilePath.pathExists", 1 => some .pathExists
  | "System.FilePath.isDir", 1 => some .isDir
  | "System.FilePath.readDir", 1 => some .readDir
  | _, _ => none

/-- These constructors can occur without a library olean in a process
    input. Use their declaration order, including exclusive creation. -/
def fileScalar? : String → Option UInt64
  | "IO.getStdin" | "IO.FS.Mode.read" | "IO.FS.FileType.dir" => some 0
  | "IO.getStdout" | "IO.FS.Mode.write" | "IO.FS.FileType.file" => some 1
  | "IO.getStderr" | "IO.FS.Mode.writeNew" | "IO.FS.FileType.symlink" => some 2
  | "IO.FS.Mode.readWrite" | "IO.FS.FileType.other" => some 3
  | "IO.FS.Mode.append" => some 4
  | _ => none

/-- Physical slots in the port's constructors. Metadata has two scanned
    SystemTimes followed by three raw fields. The type tag is narrow. -/
def fileField? : String → Option (Nat × Option String)
  | "IO.FS.DirEntry.root" | "IO.FS.Metadata.accessed" | "IO.FS.SystemTime.sec" => some (0,none)
  | "IO.FS.DirEntry.fileName" | "IO.FS.Metadata.modified" => some (1,none)
  | "IO.FS.SystemTime.nsec" => some (1,some "UInt32")
  | "IO.FS.Metadata.byteSize" => some (2,some "UInt64")
  | "IO.FS.Metadata.type" => some (3,some "UInt32")
  | "IO.FS.Metadata.numLinks" => some (4,some "UInt64")
  | _ => none

theorem tooth_file_dispatch :
    fileOp? "IO.FS.Handle.read" 2 = some .readHandle ∧
    fileOp? "IO.FS.Handle.read" 1 = none ∧
    fileOp? "IO.Prim.Handle.mk" 2 = some .openHandle ∧
    ProcessOp.metadata.fallible = true ∧ ProcessOp.isDir.fallible = false ∧
    ProcessOp.symlinkMetadata.code ≠ ProcessOp.metadata.code := by decide +kernel

def pack (failed : Bool) (v : AnfAtom) : AnfRhs :=
  .ctorBox (if failed then 1 else 0) [v]

def arms (x y : AnfVar) (yes no : AnfExp) : List AnfAlt :=
  [.mk 0 false [x] yes, .mk 1 false [y] no]

/-- A construction followed by bind or catch dispatch, with an arbitrary
    environment, enclosing join points, and both continuation bodies. -/
theorem dispatch (fuel : Nat) (ds : List AnfFunDecl) (env : PureEnv) (jps : List PureJp)
    (dst x y : AnfVar) (yes no : AnfExp) (failed : Bool) (a : AnfAtom) (v : PureVal)
    (h : evalPureAtom env a = some v) :
    evalPureExp (fuel+2) ds env jps
      (.letVal dst (pack failed a) (.cases dst (arms x y yes no) none)) =
    evalPureExp fuel ds
      ((env.bind dst (.ctor (if failed then 1 else 0) [v])).bind (if failed then y else x) v)
      jps (if failed then no else yes) := by
  cases failed <;>
    simp [pack, arms, evalPureExp, evalPureRhs, evalPureAtoms, h, PureEnv.lookup?,
      PureEnv.bind, PureEnv.bindMany, findMatchingPureAlt]

/-- Only erase the returned state after it has been threaded through
    the next action. No equality between different world tokens is assumed. -/
def observe {ε σ α : Type} : EST.Out ε σ α → Except ε α
  | .ok x _ => .ok x
  | .error e _ => .error e

theorem bind_est {ε σ α β : Type} (a : EST ε σ α) (f : α → EST ε σ β)
    (w : ST.Internal.Void σ) :
    observe (EST.bind a f w) =
      match a w with
      | .ok x next => observe (f x next)
      | .error e _ => Except.error e := by
  unfold EST.bind
  cases a w <;> rfl

theorem catch_est {ε σ α : Type} (a : EST ε σ α) (h : ε → EST ε σ α)
    (w : ST.Internal.Void σ) :
    observe (EST.tryCatch a h w) =
      match a w with
      | .ok x _ => Except.ok x
      | .error e next => observe (h e next) := by
  unfold EST.tryCatch
  cases a w <;> rfl

theorem lift_base {ε α : Type} (a : BaseIO α) (w : ST.Internal.Void IO.RealWorld) :
    observe (BaseIO.toEIO (ε := ε) a w) = Except.ok (a w).val := by
  unfold BaseIO.toEIO
  cases a w
  rfl

def encode {σ : Type} : EStateM.Result PureVal σ PureVal → PureVal
  | .ok x _ => .ctor 0 [x]
  | .error e _ => .ctor 1 [e]

theorem result_cases {σ : Type} (r : EStateM.Result PureVal σ PureVal)
    (x y : AnfVar) (yes no : AnfExp) :
    findMatchingPureAlt (encode r) (arms x y yes no) =
      match r with
      | .ok v _ => some ([x],[v],yes)
      | .error e _ => some ([y],[e],no) := by
  cases r <;> rfl

/-- #tooth. Success enters the continuation, failure enters the handler,
    and an extra state field or an unknown tag cannot match either arm. -/
theorem tooth_dispatch :
    let alts := arms 2 3 (.ret (.var 2)) (.ret (.scalar 8))
    let run := fun v => evalPureExp 2 [] [(1,v)] [] (.cases 1 alts none)
    run (.ctor 0 [.scalar 7]) = some (.scalar 7) ∧
    run (.ctor 1 [.scalar 7]) = some (.scalar 8) ∧
    run (.ctor 0 [.scalar 7,.scalar 0]) = none ∧
    run (.ctor 2 [.scalar 7]) = none := ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth. An exception skips the success continuation. A success
    skips the handler, even when both callbacks have the same type. -/
theorem tooth_sequence :
    let w := ST.Internal.Void.mk ()
    let pass : EST Nat Unit Nat := EST.pure 6
    let fail : EST Nat Unit Nat := EST.throw 4
    let next := fun n : Nat => EST.pure (σ := Unit) (ε := Nat) (n+1)
    observe (EST.bind pass next w) = .ok 7 ∧
    observe (EST.bind fail next w) = .error 4 ∧
    observe (EST.tryCatch fail next w) = .ok 5 ∧
    observe (EST.tryCatch pass next w) = .ok 6 ∧
    observe (EST.tryCatch fail next w) ≠ .ok 7 :=
  ⟨rfl,rfl,rfl,rfl,by intro h; cases h⟩

/-- #tooth. The BaseIO payload crosses the lift unchanged. An error
    tag or an extra state slot disagrees with this calling convention. -/
theorem tooth_lift :
    let x : BaseIO Nat := ST.pure 17
    let act : EIO Nat Nat := BaseIO.toEIO x
    (∀ w, observe (act w) = .ok 17 ∧ observe (act w) ≠ .error 17) ∧
    encode (.ok (.scalar 17) ()) = .ctor 0 [.scalar 17] ∧
    encode (.error (.scalar 17) ()) ≠ .ctor 0 [.scalar 17] :=
  ⟨fun _ => ⟨rfl,by intro h; cases h⟩, rfl, by intro h; cases h⟩


end Sinter.Frontend.World
