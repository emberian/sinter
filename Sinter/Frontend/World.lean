-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.IntrinsicTable

/-! The effect token orders primitive calls in SSA. At the ANF boundary
    a successful action and a failed one each pass exactly one field.
    In particular this tag order is opposite to Except's. -/
set_option autoImplicit false
namespace Sinter.Frontend.World

open Sinter.Perceus

inductive BindOp where
  | pureCall
  | bindCall
  | seqRight
  | tryCatch
  | tryCatchOf
  | throwError
  | throwErrorOf
  | liftM
  | liftT
  | asTask | taskPure | taskGet | eioToBase
  | baseToIO
  | baseToEIO
  | earlyReturn
  | earlyPure
  | runEarly
  | stepYield
  | stepDone
  | newIORef
  | newPrimRef
  | newRef
  | makeOut
  | outValue
  | stateOk
  | stateError
  | estOk
  | estError
  | estCases
  | stateCases
  deriving DecidableEq

inductive FileOp where
  | erased
  | voidMk
  | userError
  | pathMk
  | pathString
  | pid
  | millis
  | nanos
  | ofHandle
  | flush
  | dirEntryPath
  | joinPath
  | hDiv
  | fileTypeCases
  | beq
  | listHead
  | optionGetD
  | putStrLn
  | process (arity : Nat) (op : ProcessOp)
  | scalar (n : UInt64)
  | field (slot : Nat) (raw : Option String)
  deriving DecidableEq

inductive ValueOp where
  | stringEmpty
  | print
  | println
  | eprint
  | eprintln
  | toStringCall
  | splitOn
  | toIntOpt
  | toNatOpt
  | toNatBang
  | length
  | natMax
  | hPow
  | ref (prim : Bool) (name : String)
  deriving DecidableEq

inductive Action where
  | bind (op : BindOp)
  | file (op : FileOp)
  | value (op : ValueOp)

private def actions : Core.IntrinsicTable.Static Action := ⟨#[
  [("IO.FS.DirEntry.path",.file .dirEntryPath)],
  [("IO.monoNanosNow",.file .nanos)],
  [("EarlyReturnT.return",.bind .earlyReturn)],
  [("ForInStep.yield",.bind .stepYield),
   ("IO.FS.Stream.ofHandle",.file .ofHandle),
   ("System.FilePath.metadata",.file (.process 1 .metadata))],
  [("IO.FS.SystemTime.sec",.file (.field 0 none)),
   ("ST.Internal.Void.mk",.file .voidMk),
   ("String.length",.value .length)],
  [("IO.FS.Stream.read",.file (.process 2 .readHandle))],
  [("Pure.pure",.bind .pureCall),
   ("IO.initializing",.file (.scalar 0))],
  [("System.FilePath.isDir",.file (.process 1 .isDir)),
   ("Task.pure",.bind .taskPure)],
  [("BEq.beq",.file .beq)],
  [("IO.FS.Stream.write",.file (.process 2 .writeBytes)),
   ("IO.Prim.Handle.write",.file (.process 2 .writeBytes)),
   ("Lean.lcErased",.file .erased)],
  [("IO.getEnv",.file (.process 1 .getEnv))],
  [("EarlyReturn.runK",.bind .runEarly)],
  [("IO.getStdout",.file (.scalar 1))],
  [("IO.FS.Stream.flush",.file .flush),
   ("IO.Prim.Handle.flush",.file .flush)],
  [("IO.FS.Handle.isEof",.file (.process 1 .isEof)),
   ("System.FilePath.symlinkMetadata",.file (.process 1 .symlinkMetadata))],
  [("IO.FS.removeFile",.file (.process 1 .removeFile)), ("ST.mkRef",.bind .newRef)],
  [("IO.FS.Metadata.byteSize",.file (.field 2 (some "UInt64"))),
   ("IO.eprintln",.value .eprintln),
   ("ST.Prim.mkRef",.bind .newPrimRef)],
  [("IO.FS.FileType.dir",.file (.scalar 0)),
   ("IO.FS.Mode.readWrite",.file (.scalar 3)),
   ("List.head?",.file .listHead)],
  [("EarlyReturnT.pure",.bind .earlyPure),
   ("IO.FS.Mode.write",.file (.scalar 1)),
   ("IO.FS.Stream.getLine",.file (.process 1 .getLine)),
   ("String.toNat?",.value .toNatOpt)],
  [("IO.FS.readFile",.file (.process 1 .readFile)),
   ("IO.Prim.Handle.read",.file (.process 2 .readHandle)),
   ("MonadLiftT.monadLift",.bind .liftT)],
  [],
  [("EStateM.Result.ok",.bind .stateOk), ("IO.Process.getPID",.file .pid)],
  [("IO.FS.FileType.casesOn",.file .fileTypeCases),
   ("MonadExceptOf.tryCatch",.bind .tryCatchOf),
   ("IO.FS.realPath",.file (.process 1 .realPath))],
  [],
  [("IO.FS.FileType.symlink",.file (.scalar 2)), ("IO.getStdin",.file (.scalar 0))],
  [("IO.FS.SystemTime.nsec",.file (.field 1 (some "UInt32"))),
   ("EIO.toBaseIO",.bind .eioToBase)],
  [("IO.FS.readBinFile",.file (.process 1 .readBinFile))],
  [("IO.FS.createDir",.file (.process 1 .createDir)),
   ("IO.FS.createDirAll",.file (.process 1 .createDirAll))],
  [("BaseIO.toEIO",.bind .baseToEIO),
   ("IO.FS.FileType.file",.file (.scalar 1)),
   ("IO.FS.Stream.putStrLn",.file .putStrLn)],
  [("Bind.bind",.bind .bindCall), ("System.FilePath.join",.file .joinPath)],
  [("IO.Prim.Handle.getLine",.file (.process 1 .getLine)), ("ST.Out.mk",.bind .makeOut)],
  [("EStateM.Result.error",.bind .stateError),
   ("IO.Prim.Handle.isEof",.file (.process 1 .isEof)),
   ("IO.monoMsNow",.file .millis)],
  [("EST.Out.casesOn",.bind .estCases),
   ("ForInStep.done",.bind .stepDone),
   ("ToString.toString",.value .toStringCall)],
  [("EST.Out.ok",.bind .estOk),
   ("IO.userError",.file .userError),
   ("MonadExceptOf.throw",.bind .throwErrorOf)],
  [("IO.Error.userError",.file .userError),
   ("IO.FS.Handle.getLine",.file (.process 1 .getLine)),
   ("IO.FS.Mode.append",.file (.scalar 4))],
  [("EST.Out.error",.bind .estError),
   ("IO.FS.Handle.putStr",.file (.process 2 .write)),
   ("String.isEmpty",.value .stringEmpty),
   ("IO.wait",.bind .taskGet)],
  [("Option.getD",.file .optionGetD), ("SeqRight.seqRight",.bind .seqRight)],
  [("IO.FS.Mode.read",.file (.scalar 0)), ("IO.FS.Mode.writeNew",.file (.scalar 2))],
  [("IO.Prim.setAccessRights",.file (.process 2 .chmod))],
  [("IO.FS.DirEntry.fileName",.file (.field 1 none)), ("IO.getStderr",.file (.scalar 2))],
  [("IO.Prim.Handle.putStrLn",.file .putStrLn),
   ("Task.get",.bind .taskGet)],
  [("IO.mkRef",.bind .newIORef),
   ("BaseIO.asTask",.bind .asTask)],
  [("HDiv.hDiv",.file .hDiv), ("String.splitOn",.value .splitOn)],
  [("HPow.hPow",.value .hPow),
   ("IO.FS.Metadata.modified",.file (.field 1 none)),
   ("MonadExcept.throw",.bind .throwError)],
  [("IO.FS.Handle.putStrLn",.file .putStrLn),
   ("String.toInt?",.value .toIntOpt)],
  [("IO.Prim.Handle.mk",.file (.process 2 .openHandle)),
   ("String.toNat!",.value .toNatBang),
   ("lcErased",.file .erased)],
  [("IO.FS.Metadata.type",.file (.field 3 (some "UInt32"))),
   ("System.FilePath.toString",.file .pathString)],
  [("IO.print",.value .print)],
  [("IO.FS.Metadata.numLinks",.file (.field 4 (some "UInt64"))),
   ("IO.println",.value .println),
   ("ST.Out.val",.bind .outValue)],
  [("BaseIO.toIO",.bind .baseToIO), ("IO.FS.Handle.write",.file (.process 2 .writeBytes))],
  [("IO.FS.FileType.other",.file (.scalar 3)),
   ("MonadExcept.tryCatch",.bind .tryCatch)],
  [("IO.FS.Handle.read",.file (.process 2 .readHandle)),
   ("IO.FS.rename",.file (.process 2 .rename)),
   ("IO.FS.writeBinFile",.file (.process 2 .writeBinFile))],
  [("IO.FS.Stream.putStr",.file (.process 2 .write)),
   ("IO.Prim.Handle.putStr",.file (.process 2 .write)),
   ("Nat.max",.value .natMax),
   ("System.FilePath.mk",.file .pathMk)],
  [("IO.FS.Handle.flush",.file .flush),
   ("IO.FS.Handle.mk",.file (.process 2 .openHandle)),
   ("System.FilePath.pathExists",.file (.process 1 .pathExists)),
   ("liftM",.bind .liftM)],
  [("IO.FS.DirEntry.root",.file (.field 0 none)),
   ("IO.FS.Metadata.accessed",.file (.field 0 none))],
  [("EStateM.Result.casesOn",.bind .stateCases)],
  [("IO.FS.writeFile",.file (.process 2 .writeFile)),
   ("IO.eprint",.value .eprint),
   ("System.FilePath.readDir",.file (.process 1 .readDir))]
]⟩

/-- Ref operations form an open family. Unknown methods reach the
same explicit refusal in the eraser as before. -/
def lookup? (s : String) : Option Action := do
  if let some a := actions.find? s then return a
  let prim := s.startsWith "ST.Prim.Ref."
  guard (prim || s.startsWith "ST.Ref.")
  return .value (.ref prim (← (s.splitOn ".").getLast?))

def tableValid := actions.valid

def fileOp? (name : String) (arity : Nat) : Option ProcessOp := do
  let .file (.process n op) ← lookup? name | none
  guard (n == arity)
  return op

def fileScalar? (name : String) : Option UInt64 := do
  let .file (.scalar n) ← lookup? name | none
  return n

def fileField? (name : String) : Option (Nat × Option String) := do
  let .file (.field i ty) ← lookup? name | none
  return (i,ty)

theorem tooth_file_dispatch :
    fileOp? "IO.FS.Handle.read" 2 = some .readHandle ∧
    fileOp? "IO.FS.Handle.read" 1 = none ∧
    fileOp? "IO.Prim.Handle.mk" 2 = some .openHandle ∧
    fileOp? "IO.getEnv" 1 = some .getEnv ∧ ProcessOp.getEnv.fallible = false ∧
    fileOp? "IO.FS.realPath" 1 = some .realPath ∧ ProcessOp.realPath.fallible = true ∧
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
