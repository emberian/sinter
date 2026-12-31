-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.BidirFlow
import Sinter.Frontend.BuiltinTable
import Sinter.Frontend.World

set_option autoImplicit false
namespace Sinter.Core.ArenaBidirTest
open Perceus Perceus.CallArity Frontend Intrinsic

def escape : AnfExp := .letVal 0 (.ctorBox 1 [.scalar 17]) (.ret (.var 0))

/-- #tooth Returning a whole object is observably different from
returning an unbound register after eliding its producer. -/
theorem tooth_escape :
    ¬ Same (E [] [] [] escape) (E [] [] [] (.ret (.var 0))) := by
  intro bad
  obtain ⟨k,h⟩ := (bad 3).1 2 (by decide) (.ctor 1 [.scalar 17]) rfl
  specialize h (k+1) (by omega)
  contradiction

def rebound (stale : Bool) : AnfExp :=
  .letVal 0 (.ctorBox 1 [.scalar 11]) <|
  .jp 3 [0] (if stale then .ret (.scalar 11)
    else .letVal 1 (.projField 0 0) (.ret (.var 1)))
    (.letVal 2 (.ctorBox 2 [.scalar 42]) (.jmp 3 [.var 2]))

/-- #tooth The old value of register 0 is killed at join entry. -/
theorem tooth_rebound :
    ¬ Same (E [] [] [] (rebound false)) (E [] [] [] (rebound true)) := by
  intro bad
  obtain ⟨k,h⟩ := (bad 11).1 10 (by decide) (.scalar 42) rfl
  specialize h (k+10) (by omega)
  change some (PureVal.scalar 11) = some (PureVal.scalar 42) at h
  simp at h

def dead (i : UInt64) : AnfExp :=
  .letVal 9 (.prim .add (.scalar i) (.scalar 1)) (.ret (.scalar 42))
def project (i : UInt64) : AnfExp :=
  .letVal 1 (.ctorBox 7 [.scalar i,.scalar 42])
    (.letVal 2 (.projField 1 1) (.ret (.var 2)))
def switch (i : UInt64) : AnfExp :=
  .letVal 1 (.ctorBox 7 [.scalar i])
    (.cases 1 [.mk 2 false [3] (.ret (.scalar 11)),.mk 7 false [4] (.ret (.scalar 42))]
      (some (.ret (.scalar 99))))
def product (i : UInt64) : AnfExp :=
  .jp 8 [1] (.letVal 2 (.projField 1 1) (.ret (.var 2)))
    (.letVal 3 (.ctorBox 7 [.scalar i,.scalar 42]) (.jmp 8 [.var 3]))
def pap (i : UInt64) : AnfExp :=
  .letVal 1 (.mkPap 0 2 [.scalar i])
    (.letVal 2 (.applyN (.var 1) [.scalar 42]) (.ret (.var 2)))

def program (i : Nat) :=
  match i%5 with
  | 0 => dead i.toUInt64
  | 1 => project i.toUInt64
  | 2 => switch i.toUInt64
  | 3 => product i.toUInt64
  | _ => pap i.toUInt64

def optimize (e : AnfExp) : Option (NodeId × AnfArena) := do
  let (i,a) ← (packExp e).run {}
  bidirOptimize a i

def tree (e : AnfExp) : Option AnfExp := do
  let (i,a) ← optimize e
  unpackExp a i

private def barrierChecks : Bool := Id.run do
  let mut a := ({} : AnfArena).push {op := .nil}
  a := a.push {op := .jp, x := 5, args := #[0,1000000,0]}
  a := a.push {op := .jp, x := 5}
  a := a.push {op := .reset, args := #[0,3,0,0,4,0]}
  let fields := Array.range 65 |>.flatMap fun j => #[0,(j+10).toUInt32,0]
  a := a.push {op := .arm, args := fields, r := 0}
  let s := Bidir.index a
  unless s.joins.get? 5 == some 0xffffffff && (s.atVar 1000000).fact == some .Top &&
      (s.atVar 3).fact == none && (s.atVar 4).fact == some .Top do return false
  let s := s.note 73 .UsedAsTagOnly false
  let c := (Bidir.caseUse a s 2 a.size 4 0 false).atVar 2
  unless c.demand == .FieldsDemanded 0x8000000000000000 0 && c.borrow do return false
  let escaped := fun a s i => ((Bidir.caseUse a s 2 6 i 0 false).atVar 2).demand == .EscapesWhole
  return escaped a (s.note 74 .UsedAsTagOnly false) 4 &&
    escaped (a.push {op := .arm, args := #[1,2,3]}) s 5 &&
    escaped (a.push {op := .arm, r := 5}) s 5

#guard barrierChecks

def checks : Bool := Id.run do
  -- Exercise the declaration adapter with sparse global worker IDs.
  let body := AnfExp.letVal 1000000 (.ctorBox 7 [.scalar 4,.scalar 42])
    (.letVal 1000001 (.projField 1000000 1) (.ret (.var 1000001)))
  let d : AnfFunDecl := {name := "sparse", params := [], body}
  let .ret (.scalar 42) := bidirPass.edit d | return false
  let huge := AnfExp.ret (.var 4294967296)
  let .ret (.var 4294967296) := bidirPass.edit {d with body := huge} | return false
  for i in [:3] do
    let some (.ret (.scalar 42)) := tree (program i) | return false
  let some (.jp 8 [1,2] (.ret (.var 2)) (.jmp 8 [.scalar 4,.scalar 42])) := tree (product 4)
    | return false
  let some (.tailCall 0 [.scalar 3,.scalar 42]) := tree (pap 3) | return false
  let p := AnfExp.letVal 4 (.ctorBox 2 [.scalar 55,.var 0])
    (.letVal 5 (.projField 4 1) (.ret (.var 5)))
  let some (.ret (.var 0)) := tree p | return false
  let strict := AnfExp.letVal 4 (.ctorBox 2 [.var 0,.var 1])
    (.letVal 5 (.projField 4 1) (.ret (.var 5)))
  let some strict' := tree strict | return false
  if (evalPureExp 20 [] [(1,.scalar 22)] [] strict').isSome then return false
  let many := AnfExp.letVal 1 (.mkPap 5 4 [.var 7,.scalar 2])
    (.letVal 2 (.applyN (.var 1) [.var 8,.scalar 10]) (.ret (.var 2)))
  let some (.tailCall 5 [.var 7,.scalar 2,.var 8,.scalar 10]) := tree many | return false
  let spine := AnfExp.letVal 1 (.atom (.scalar 8)) (.letVal 2 (.ctorBox 3 [.scalar 1])
    (.letVal 3 (.directCall 7 [.var 0]) (.ret (.var 3))))
  let some (.letVal 3 (.directCall 7 _) _ _) := tree spine | return false
  let some (.letVal _ (.ctorBox 1 _) (.ret (.var 0)) _) := tree escape | return false
  let some e := tree (rebound false) | return false
  let some (.scalar 42) := evalPureExp 20 [] [] [] e | return false
  let some (_,a) := (packExp (rebound false)).run {} | return false
  let s := Bidir.analyze a
  if s.changed || (s.atVar 0).fact != some .Top then return false
  let some (_,t) := (packExp (switch 4)).run {} | return false
  if !(Bidir.analyze t |>.atVar 1).borrow then return false
  let some (_,t) := (packExp escape).run {} | return false
  if (Bidir.analyze t |>.atVar 0).borrow then return false
  let some (i,t) := (packDecl (.ret (.var 4294967295)) ⟨0x8010⟩).run {} | return false
  if t.summaries != #[0x8010] || t.roots != #[i] then return false
  let some (.ret (.var 4294967295)) := unpackExp t i | return false
  if ((packExp (.ret (.var 4294967296))).run {}).isSome then return false
  if (unpackExp t 1).isSome then return false
  let some (j,t) := (packDecl (dead 13) ⟨0x4020⟩).run t | return false
  let some (dst,t) := bidirOptimize t j | return false
  if t.roots != #[0,dst] || t.summaries != #[0x8010,0x4020] then return false
  let some (.ret (.scalar 42)) := unpackExp t dst | return false
  return true

def reference (s : String) (f : Utf8.Callback) (seed : UInt64) := Id.run do
  let mut z := seed
  for c in s do
    z := evalAnfPrim f.update z c.val.toUInt64
    if f.stop == some c.val.toUInt64 then break
  return z

def emitted (s : String) (f : Utf8.Callback) (seed : UInt64) : Option UInt64 := do
  let t := IntrinsicTable.foundation ({} : InternTable)
  let id ← t.syms.find? (.mkStr2 "ForIn" "forIn")
  let r ← t.find? id (.stringLoop f)
  let (root,a) ← r.emit.run {}
  guard (!a.ops.any fun op => op == .ctor || op == .pap || op == .array || op == .direct)
  let e ← unpackExp a root
  let .scalar v ← Utf8.execute (Utf8.input (Utf8.octets s) seed) (s.utf8ByteSize+1) e | none
  return v

def text := "Lean: café, λ 東京 🚀"

def utf8Checks : Bool := Id.run do
  let callbacks : Array Utf8.Callback := #[⟨.add,none⟩,⟨.bitXor,none⟩,⟨.add,some 955⟩,⟨.sub64,some 128640⟩]
  for s in #["","ASCII",text,"é","東","🚀","a\x00b"] do
    for f in callbacks do
      if emitted s f 37 != some (reference s f 37) then return false
  return true

def registryChecks : Bool := Id.run do
  if !builtinTablesValid || !World.tableValid then return false
  let some .u64Add := lookupBuiltinByName? (.mkStr2 "USize" "add") | return false
  let some (.narrow 8 .add) := lookupBuiltinByName? (.mkStr2 "UInt8" "add") | return false
  if (lookupBuiltinByName? (.mkSimple "UInt8.add")).isSome then return false
  let some .natAdd := lookupBuiltinExternSym? "lean_nat_add" | return false
  let some .prevChar := lookupBuiltinByName? (.str (.mkStr3 "String" "Pos" "Raw") "prev") | return false
  let some .prevChar := lookupBuiltinExternSym? "lean_string_utf8_prev" | return false
  let some .floatToF32 := lookupBuiltinByName? (.mkStr2 "Float" "toFloat32") | return false
  let some .f32ToFloat := lookupBuiltinExternSym? "lean_float32_to_float" | return false
  if constOp "Int.rec" != .intRec || constOp "Int.recOn" != .intRecOn ||
      constOp "Int.casesOn" != .intCasesOn then return false
  for n in ["8","16","32","64"] do
    if !useLeanBody (.mkStr2 ("Int" ++ n) "ofNat") ("lean_int" ++ n ++ "_of_nat") then return false
  for (op,sym) in [("spawn","lean_task_spawn"),("pure","lean_task_pure"),("get","lean_task_get_own")] do
    if !useLeanBody (.mkStr2 "Task" op) sym then return false
  if useLeanBody (.mkStr2 "Task" "get") "lean_task_spawn" then return false
  let some (.file (.process 2 .readHandle)) := World.lookup? "IO.FS.Handle.read" | return false
  if (World.lookup? "IO.FS.Handle.reader").isSome then return false
  if useLeanBody (.mkStr2 "Thunk" "get") "unrelated_symbol" then return false
  -- Equal hash slots alone must never select an intrinsic.
  let collisions : IntrinsicTable.Static Nat := ⟨#[[("a",1),("b",2)]]⟩
  if collisions.find? "b" != some 2 || (collisions.find? "c").isSome then return false
  let t := IntrinsicTable.foundation ({} : InternTable)
  let app := KExpr.mkApps (.const (.mkStr2 "BitVec" "xor") [])
    [.lit (.natVal 64),.bvar 1,.bvar 0]
  let some (_,#[.bvar 1,.bvar 0]) := t.resolve? app (.bitVec 64) | return false
  if (t.resolve? app .plain).isSome then return false
  let some id := t.syms.find? (.mkStr2 "BitVec" "xor") | return false
  if (t.find? id (.bitVec 128)).isSome then return false
  let some r := t.find? id (.bitVec 64) | return false
  let some (.scalar 5) := Utf8.execute [(0,.scalar 6),(1,.scalar 3)] 0 r.template | return false
  let some id := t.syms.find? (.mkStr2 "UInt64" "add") | return false
  let some r := t.find? id | return false
  let some (.scalar 0) := Utf8.execute [(0,.scalar 0xffffffffffffffff),(1,.scalar 1)] 0 r.template
    | return false
  let some id := t.syms.find? (.mkStr2 "Option" "getD") | return false
  let some r := t.find? id | return false
  let some (.scalar 11) := Utf8.execute [(0,.scalar 0),(1,.scalar 11)] 0 r.template | return false
  let some (.scalar 8) := Utf8.execute [(0,.ctor 1 [.scalar 8]),(1,.scalar 11)] 0 r.template | return false
  let some id := t.syms.find? (.mkStr2 "ByteArray" "get") | return false
  let some r := t.find? id | return false
  let some (.scalar 9) := Utf8.execute [(0,Utf8.bytes [7,9]),(1,.scalar 1)] 0 r.template | return false
  return true

#guard checks
#guard utf8Checks
#guard registryChecks

def bench : IO Unit := do
  let mut sum := 0
  let inputs := (Array.range 1000).map program
  let start ← IO.monoNanosNow
  for e in inputs do
    let some (i,a) := optimize e | throw (IO.userError "arena exhausted")
    sum := sum + i.toNat + a.pool.size
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"1000 functions, {elapsed} ns total, {elapsed.toFloat / 1000000} us/function, checksum {sum}"

def stress (n : Nat) : IO Unit := do
  let mut e := AnfExp.ret (.var n)
  for i in [:n] do
    e := .letVal (n-i) (.prim .add (.var (n-i-1)) (.scalar i.toUInt64)) e
  let start ← IO.monoNanosNow
  let some (i,a) := (packExp e).run {} | throw (IO.userError "pack failed")
  let packed ← IO.monoNanosNow
  IO.println s!"packed {a.size} nodes, root {i}, {packed - start} ns"
  (← IO.getStdout).flush
  let s := Bidir.analyze a
  let solved ← IO.monoNanosNow
  IO.println s!"solved in {s.rounds} rounds, {solved - packed} ns"
  (← IO.getStdout).flush
  let some m := Bidir.materialize a s a.size | throw (IO.userError "rewrite failed")
  let some j := m.ids[i.toNat]? | throw (IO.userError "missing root")
  let b := m.out
  IO.println s!"rewritten {b.size} nodes, root {j}, {(← IO.monoNanosNow) - solved} ns"
  (← IO.getStdout).flush
  if s.changed || j.toNat != n then throw (IO.userError "unexpected fixpoint or root")
  let some (.letVal 1 _ _ _) := unpackExp b j | throw (IO.userError "decode failed")
  IO.println "Deep round trip passed"

end Sinter.Core.ArenaBidirTest

open Sinter.Core.ArenaBidirTest in
def Sinter.Core.ArenaBidirTest.main (args : List String) : IO Unit := do
  unless checks && utf8Checks && registryChecks do throw (IO.userError "equivalence check failed")
  IO.println "Rewrite, registry and UTF-8 checks passed"
  for _ in [:5] do bench
  if let some n := args.head?.bind String.toNat? then stress n
