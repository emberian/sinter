/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanIrToAnf
import Sinter.Cert.CheckNative

set_option autoImplicit false
namespace Sinter.Frontend.LambdaRcIr.Tests
open Sinter.Ir Sinter.Backend Sinter.Cert

private def param (n : Nat) : IrParam := ⟨n,false,.uint64⟩
private def ps := #[param 1,param 2]

-- The two incoming edges reverse the operands of a noncommutative
-- operation. Both the order and the destination of each copy matter.
private def diamond : IrFnBody :=
  .jdecl 7 #[param 4,param 5]
    (.vdecl 6 .uint64 (.fap `UInt64.sub #[.var 4,.var 5]) (.ret (.var 6)))
    (.vdecl 3 .uint8 (.fap `UInt64.decLt #[.var 1,.var 2])
      (.case `Bool 3 .uint8
        [(some {name := `Bool.false,cidx := 0},.jmp 7 #[.var 1,.var 2]),
         (none,.jmp 7 #[.var 2,.var 1])]))

private def lift (b : IrFnBody) := liftIrToSsa (.fdecl `distance ps .uint64 b 6)

private def returns (m : SinterModule) (args : List UInt64) (expected : UInt64) :=
  match evalModule 32 m args #[] with
  | some (.returned v _ []) => v == expected
  | _ => false

private def native (l : Lifted) : Bool := Id.run do
  let m := l.native
  let some (x,wx) := X64.emitModuleX64 m | return false
  let some (a,wa) := Arm64.emitModuleArm64 m | return false
  return x.size > 0 && a.size > 0 && checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa

#guard (lift diamond).any fun l =>
  core 4096 diamond && l.imports.isEmpty && validate l ps diamond &&
  returns l.ir [3,45] 42 && returns l.native [45,3] 42 && returns l.native [1,1] 0 && native l

-- A swapped conditional remains well formed and computes the wrong word.
-- Structural validation must reject it even with the original label map.
#guard (lift diamond).any fun l => Id.run do
  let f := l.ir.funcs[0]!
  let some ss := f.decodeAllSlots | return false
  let swapped := ss.map fun
    | .brCond c t a n e b k tok => SinterSlot.brCond c e b k t a n tok
    | op => op
  let bad : SinterModule := {l.ir with funcs := #[Sinter.Core.RegionLower.pack f swapped]}
  return checkModuleWf bad && !returns bad [3,45] 42 && !validate {l with ir := bad} ps diamond

private def loop : IrFnBody :=
  .case `Bool 1 .uint64
    [(some {name := `Bool.false,cidx := 0},.ret (.var 2)),
     (none,.vdecl 3 .uint64 (.lit (.num 1))
       (.vdecl 4 .uint64 (.fap `UInt64.sub #[.var 1,.var 3])
         (.vdecl 5 .uint64 (.fap `distance #[.var 4,.var 2]) (.ret (.var 5)))))]

#guard (lift loop).any fun l =>
  native l && match evalModule 32 l.native [4,42] #[] with
  | some (.returned v _ snaps) => v == 42 && snaps.length == 4
  | _ => false

private def ownership : IrFnBody :=
  .inc 1 2 true false (.set 1 0 (.var 2) (.dec 1 1 true false (.ret (.var 1))))

#guard (liftIrToSsa (.fdecl `store #[⟨1,false,.object⟩,⟨2,false,.object⟩] .object ownership 2)).any
  fun l => l.imports == #[.rc true 2 true false,.write 8 .object,.rc false 1 true false] &&
    (l.native.funcs[0]!.decodeAllSlots.getD []).filterMap (fun
      | .call _ _ _ i .. => some i
      | _ => none) == [1,2,3] && native l

-- Without a host the cold calls trap. Only a pair of immediate words
-- may reach the continuation. Check both operand orders and both IRs.
#guard Id.run do
  let b := IrFnBody.dec 1 1 true false (.dec 2 2 true true (.ret .erased))
  let ps := #[IrParam.mk 1 false .tobject, ⟨2,false,.tobject⟩]
  let some l := liftIrToSsa (.fdecl `dropBoth ps .tagged b 2) | return false
  return native l && l.imports == #[.rc false 1 true false,.rc false 2 true true] &&
    [l.ir, l.native].all fun m =>
      returns m [1,0xffffffffffffffff] 1 &&
      [[1,8], [8,1], [8,16]].all fun args => match evalModule 32 m args #[] with
        | some (.trapped ..) => true
        | _ => false

private def tagTest (ty : IrType) :=
  liftIrToSsa (.fdecl `tag #[⟨1,true,ty⟩] .tagged
    (.case `T 1 ty [(some {name := `T.a, cidx := 0, size := 1}, .ret .erased),
                     (none, .ret .erased)]) 1)

#guard (tagTest .object).any (·.imports == #[.heapTag])
#guard (tagTest .tobject).any (·.imports == #[.tag])

-- A dead multiply can go away. The reset token and the reuse that
-- consumes it must survive even if a field is itself erased.
#guard (lift (.vdecl 3 .uint64 (.fap `UInt64.mul #[.var 1,.var 2]) (.ret (.var 1)))).any
  fun l => l.native.funcs[0]!.numOps < l.ir.funcs[0]!.numOps && returns l.native [42,7] 42

private def cell : IrCtor := {name := `cell,cidx := 2,size := 2,usize := 1,ssize := 1}
private def recycle : IrFnBody :=
  .vdecl 3 .tobject (.reset 2 1)
    (.vdecl 4 .object (.reuse 3 cell true #[.var 2,.erased])
      (.vdecl 5 .usize (.lit (.num 42))
        (.uset 4 2 5 (.setTag 4 3 (.ret (.var 4))))))

#guard (liftIrToSsa (.fdecl `recycle #[⟨1,false,.object⟩,⟨2,false,.object⟩] .object recycle 5)).any
  fun l => l.imports == #[.reset 2,.ctor cell (some true),.write 24 .usize,.write 7 .uint8] && native l

-- World-token positions in the call can differ from source variable IDs.
#guard (liftIrToSsa (.fdecl `world #[param 1,⟨2,false,.void⟩] .uint64
    (.vdecl 3 .uint64 (.fap `externFn #[.var 2,.var 1,.erased]) (.ret (.var 3))) 3)).any
  fun l => l.imports == #[.fap `externFn .uint64 #[some .void,some .uint64,none]] && native l

#guard (lift (.jmp 7 #[])).isNone
#guard (lift (.ret (.var 0))).isNone
#guard (lift (.ret (.var 7))).isNone
#guard (lift (.jdecl 1 #[param 3] (.ret (.var 3)) (.jmp 1 #[]))).isNone
#guard (lift (.vdecl 3 .uint64 (.fap `UInt64.add #[.var 1,.var 4]) (.ret (.var 3)))).isNone
#guard (lift (.case `Bool 1 .uint8 [])).isNone
#guard (lift (.vdecl 3 .float (.lit (.num 1)) (.ret (.var 3)))).any fun l =>
  returns l.native [0,0] 0x3ff0000000000000 && native l
#guard (lift (.vdecl 3 .float32 (.lit (.num 3)) (.ret (.var 3)))).any fun l =>
  returns l.native [0,0] 0x40400000 && native l

-- The last stack word becomes a join parameter. Its type must reach the
-- C signature check even though the raw register only contains bits.
private def wide := (Array.range 16).map fun i =>
  IrParam.mk (i+1) false (if i == 15 then .float32 else .uint64)
private def forward : IrFnBody :=
  .jdecl 1 #[⟨17,false,.float32⟩]
    (.vdecl 18 .float (.fap `convert #[.var 17,.var 6]) (.ret (.var 18)))
    (.jmp 1 #[.var 16])
#guard (liftIrToSsa (.fdecl `wide wide .float forward 18)).any fun l =>
  l.imports == #[.fap `convert .float #[some .float32,some .uint64]] && native l
#guard (liftIrToSsa (.fdecl `bits wide .float32 (.ret (.var 16)) 16)).any fun l =>
  returns l.native (List.replicate 15 0 ++ [0x7fc01234]) 0x7fc01234 && native l
#guard (lift (.vdecl 3 .uint16 (.fap `UInt16.neg #[.var 1]) (.ret (.var 3)))).any fun l =>
  returns l.native [1,0] 65535 && native l

end Sinter.Frontend.LambdaRcIr.Tests
