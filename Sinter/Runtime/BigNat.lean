-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.ProcBuilder
import Sinter.Perceus.Anf

/-! Numeric procedures consume their ANF operands. Private length, read,
    sign and compare calls borrow. The allocator supplies exact-capacity
    storage, including multi-segment buffers. Only the header differs
    from Array: no limb is ever visited by the reference scanner. -/
set_option autoImplicit false
namespace Sinter.Runtime.BigNat.SSA
open Sinter.Ir Sinter.Perceus AllocBuildM

private def entry (arity : Nat) : AllocBuildM (List VReg) := do
  let b ← reserveBlock (List.replicate arity .i64)
  enterBlock b
  return b.params

private def wide (op : WideOp) (a b : VReg) (c : VReg := noReg) :
    AllocBuildM (VReg × VReg) := do
  let l ← freshReg .i64
  let h ← freshReg .i64
  emit (.wide op l h a b c)
  return (l,h)

private def addr (p i : VReg) : AllocBuildM VReg := do
  alu .add64 p (← aluI .shl64 i 3)

private def getLimb (p i : VReg) : AllocBuildM VReg := do
  load64 0 (← addr p i) ArrayLayout.dataOff

private def putLimb (p i v : VReg) : AllocBuildM Unit := do
  store64 0 (← addr p i) v ArrayLayout.dataOff

private def release (p : VReg) : AllocBuildM Unit := do
  let queued ← callI64 runtimeDropIdx [p]
  let _ ← callI64 runtimeDrainDropsIdx [queued]

private def callNum (op : NumOp) (args : List VReg) : AllocBuildM VReg :=
  callI64 (NumLayout.index op) args

private def lengthOf (p : VReg) := callI64 NumLayout.len [p]
private def digit (p i : VReg) := callI64 NumLayout.read [p,i]
private def buffer (n : VReg) := callI64 NumLayout.alloc [n]
private def finish (p n : VReg) := endTailCall NumLayout.finish [p,n]

private def lenFunc := buildProc "nat_len" 1 do
  let p := (← entry 1)[0]!
  let small ← reserveBlock
  let large ← reserveBlock
  endBrCond (← aluI .and64 p 1) small [] large []
  enterBlock small
  endRet (← constI64 1)
  enterBlock large
  endRet (← load64 0 p ArrayLayout.sizeOff)

private def readFunc := buildProc "nat_digit" 2 do
  let args ← entry 2
  let p := args[0]!
  let i := args[1]!
  let z ← constI64 0
  let small ← reserveBlock
  let large ← reserveBlock
  let hit ← reserveBlock
  let miss ← reserveBlock
  endBrCond (← aluI .and64 p 1) small [] large []
  enterBlock small
  endRet (← sel i z (← aluI .lshr64 p 1))
  enterBlock large
  endBrCond (← AllocBuildM.cmp .ult i (← load64 0 p ArrayLayout.sizeOff)) hit [] miss []
  enterBlock hit
  endRet (← getLimb p i)
  enterBlock miss
  endRet z

private def allocFunc := buildProc "nat_alloc" 1 do
  let n := (← entry 1)[0]!
  let p ← callI64 ArrayLayout.alloc [n]
  store64 0 p (← constI64 (packObjHdr 1 bigNatObjTag 0))
  endRet p

/-- Normalize a unique, initialized prefix. Defer publishing the new
    length until every source digit has been read, including under aliasing. -/
private def finishFunc := buildProc "nat_finish" 2 do
  let args ← entry 2
  let p := args[0]!
  let z ← constI64 0
  let one ← constI64 1
  let loop ← reserveBlock [.i64]
  let read ← reserveBlock
  let found ← reserveBlock
  let small ← reserveBlock [.i64]
  let large ← reserveBlock
  endBr loop [args[1]!]
  enterBlock loop
  obs 100
  let n := loop.params[0]!
  endBrCond n read [] small [one]
  enterBlock read
  let i ← aluI .sub64 n 1
  let d ← getLimb p i
  endBrCond d found [] loop [i]
  enterBlock found
  let fits ← alu .and64 (← AllocBuildM.cmp .eq i z) (← AllocBuildM.cmp .ult d (← constI64 (2^62)))
  endBrCond fits small [← aluI .add64 (← aluI .shl64 d 1) 1] large []
  enterBlock small
  release p
  endRet small.params[0]!
  enterBlock large
  store64 0 p (← constI64 (packObjHdr 1 bigNatObjTag 0))
  store64 0 p n ArrayLayout.sizeOff
  endRet p

/-- Borrowing three-way comparison. Codes 0, 1, 2 denote LT, EQ, GT. -/
private def cmpFunc := buildProc "nat_cmp_slow" 2 do
  let args ← entry 2
  let a := args[0]!
  let b := args[1]!
  let na ← lengthOf a
  let nb ← lengthOf b
  let next ← reserveBlock [.i64]
  let inspect ← reserveBlock
  let result ← reserveBlock [.i64,.i64]
  endBrCond (← AllocBuildM.cmp .eq na nb) next [na] result [na,nb]
  enterBlock next
  obs 101
  let i ← aluI .sub64 next.params[0]! 1
  let x ← digit a i
  let y ← digit b i
  endBrCond (← AllocBuildM.cmp .eq x y) inspect [] result [x,y]
  enterBlock inspect
  endBrCond i next [i] result [x,y]
  enterBlock result
  let u := result.params[0]!
  let v := result.params[1]!
  endRet (← alu .add64 (← AllocBuildM.cmp .uge u v) (← AllocBuildM.cmp .ugt u v))

/-- Supply uninitialized storage for a low-to-high pass. Only the first
    operand may be overwritten. Perceus retains live aliases before the call. -/
private def prepare (a cap : VReg) : AllocBuildM VReg := do
  let inspect ← reserveBlock
  let fresh ← reserveBlock
  let ready ← reserveBlock [.i64]
  endBrCond (← aluI .and64 a 1) fresh [] inspect []
  enterBlock inspect
  let unique ← AllocBuildM.cmp .eq (← load64 0 a) (← constI64 1) true
  let fits ← AllocBuildM.cmp .uge (← load64 0 a ArrayLayout.capOff) cap
  endBrCond (← alu .and64 unique fits) ready [a] fresh []
  enterBlock fresh
  endBr ready [← buffer cap]
  enterBlock ready
  return ready.params[0]!

private def zipFunc (op : NumOp) (name : String) (bitOp : AluOp := .and64) :=
  buildProc name 2 do
    let args ← entry 2
    let a := args[0]!
    let b := args[1]!
    let na ← lengthOf a
    let nb ← lengthOf b
    let n ← sel (← AllocBuildM.cmp .ult na nb) nb na
    let cap ← if op == .add then aluI .add64 n 1 else pure n
    let p ← prepare a cap
    let z ← constI64 0
    let loop ← reserveBlock [.i64,.i64]
    let body ← reserveBlock
    let done ← reserveBlock
    let free ← reserveBlock
    let norm ← reserveBlock
    endBr loop [z,z]
    enterBlock loop
    obs 102
    let i := loop.params[0]!
    let c := loop.params[1]!
    endBrCond (← AllocBuildM.cmp .ult i n) body [] done []
    enterBlock body
    let x ← digit a i
    let y ← digit b i
    let (d,k) ← match op with
      | .add => wide .addCarry64 x y c
      | .sub => wide .subBorrow64 x y c
      | _ => do pure (← alu bitOp x y,z)
    putLimb p i d
    endBr loop [← aluI .add64 i 1,k]
    enterBlock done
    if op == .add then putLimb p n c
    release b
    endBrCond (← AllocBuildM.cmp .eq p a) norm [] free []
    enterBlock free
    release a
    endBr norm []
    enterBlock norm
    if op == .sub then finish p (← sel c z n) else finish p cap

private def clear (p n : VReg) : AllocBuildM Unit := do
  let z ← constI64 0
  let loop ← reserveBlock [.i64]
  let body ← reserveBlock
  let done ← reserveBlock
  endBr loop [z]
  enterBlock loop
  obs 103
  let i := loop.params[0]!
  endBrCond (← AllocBuildM.cmp .ult i n) body [] done []
  enterBlock body
  putLimb p i z
  endBr loop [← aluI .add64 i 1]
  enterBlock done

private def mulFunc := buildProc "nat_mul_slow" 2 do
  let args ← entry 2
  let a := args[0]!
  let b := args[1]!
  let na ← lengthOf a
  let nb ← lengthOf b
  let n ← alu .add64 na nb
  let p ← buffer n
  let z ← constI64 0
  clear p nb
  let outer ← reserveBlock [.i64]
  let rowStart ← reserveBlock
  let inner ← reserveBlock [.i64,.i64]
  let body ← reserveBlock
  let rowEnd ← reserveBlock
  let done ← reserveBlock
  endBr outer [z]
  enterBlock outer
  obs 104
  let i := outer.params[0]!
  endBrCond (← AllocBuildM.cmp .ult i na) rowStart [] done []
  enterBlock rowStart
  let x ← digit a i
  endBr inner [z,z]
  enterBlock inner
  obs 105
  let j := inner.params[0]!
  let c := inner.params[1]!
  let k ← alu .add64 i j
  endBrCond (← AllocBuildM.cmp .ult j nb) body [] rowEnd []
  enterBlock body
  let (lo,hi) ← wide .umulWide64 x (← digit b j)
  let (s,c1) ← wide .addCarry64 lo (← getLimb p k)
  let (d,c2) ← wide .addCarry64 s c
  putLimb p k d
  let next ← alu .add64 (← alu .add64 hi c1) c2
  endBr inner [← aluI .add64 j 1,next]
  enterBlock rowEnd
  putLimb p k c
  endBr outer [← aluI .add64 i 1]
  enterBlock done
  release a
  release b
  finish p n

end Sinter.Runtime.BigNat.SSA
namespace Sinter.Runtime.BigNat.SSA
open Sinter.Ir Sinter.Perceus AllocBuildM

/-- Shift by whole words, then by 0..63 bits. ISA shifts mask their count,
    so the cross-word contribution at zero must be explicitly suppressed. -/
private def shiftFunc (left : Bool) :=
  buildProc (if left then "nat_shl_slow" else "nat_shr_slow") 2 do
    let args ← entry 2
    let a := args[0]!
    let b := args[1]!
    let z ← constI64 0
    let one ← constI64 1
    let nonzero ← reserveBlock
    let finite ← reserveBlock
    let outZero ← reserveBlock
    let bigCount ← reserveBlock
    let go ← reserveBlock
    endBrCond (← AllocBuildM.cmp .eq a one) outZero [] nonzero []
    enterBlock nonzero
    endBrCond (← aluI .and64 b 1) finite [] bigCount []
    enterBlock finite
    let n ← lengthOf a
    let bits ← aluI .lshr64 b 1
    let words ← aluI .lshr64 bits 6
    let k ← aluI .and64 bits 63
    let back ← alu .sub64 z k
    if left then endBr go else endBrCond (← AllocBuildM.cmp .ult words n) go [] outZero []
    enterBlock outZero
    release a
    release b
    endRet one
    enterBlock bigCount
    if left then endTrap 10 else
      release a
      release b
      endRet one
    enterBlock go
    let count ← if left then pure n else alu .sub64 n words
    let top ← if left then alu .add64 n words else pure count
    let cap ← if left then aluI .add64 top 1 else pure count
    let p ← buffer cap
    if left then clear p words
    let loop ← reserveBlock [.i64,.i64]
    let body ← reserveBlock
    let done ← reserveBlock
    endBr loop [z,z]
    enterBlock loop
    obs 106
    let i := loop.params[0]!
    let carry := loop.params[1]!
    endBrCond (← AllocBuildM.cmp .ult i count) body [] done []
    enterBlock body
    let j ← if left then pure i else do aluI .sub64 (← alu .sub64 count i) 1
    let offset ← alu .add64 words j
    let x ← digit a (if left then j else offset)
    let d ← alu (if left then .shl64 else .lshr64) x k
    let cross ← alu (if left then .lshr64 else .shl64) x back
    putLimb p (if left then offset else j) (← alu .or64 d carry)
    endBr loop [← aluI .add64 i 1,← sel k cross z]
    enterBlock done
    if left then putLimb p top carry
    release a
    finish p cap

/-- Restoring binary division. The remainder has an extra digit, so
    doubling it cannot discard a bit. A final borrow restores the old
    divisor. Quotient digits are built most significant bit first. -/
private def divFunc (modulo : Bool) :=
  buildProc (if modulo then "nat_mod_slow" else "nat_div_slow") 2 do
    let args ← entry 2
    let a := args[0]!
    let b := args[1]!
    let z ← constI64 0
    let one ← constI64 1
    let trivial ← reserveBlock
    let start ← reserveBlock
    let zero ← AllocBuildM.cmp .eq b one
    let lt ← AllocBuildM.cmp .eq (← callI64 NumLayout.compareMag [a,b]) z
    endBrCond (← alu .or64 zero lt) trivial [] start []
    enterBlock trivial
    release b
    if modulo then endRet a else
      release a
      endRet one
    enterBlock start
    let na ← lengthOf a
    let width ← aluI .add64 (← lengthOf b) 1
    let rem ← buffer width
    clear rem width
    let q ← if modulo then pure z else buffer na
    let step ← reserveBlock [.i64,.i64]
    let bit ← reserveBlock
    let trial ← reserveBlock [.i64,.i64,.i64]
    let subBody ← reserveBlock
    let decideBit ← reserveBlock
    let restore ← reserveBlock [.i64,.i64]
    let restoreBody ← reserveBlock
    let next ← reserveBlock
    let done ← reserveBlock
    endBr step [← aluI .shl64 na 6,z]
    enterBlock step
    obs 107
    let k := step.params[0]!
    let acc := step.params[1]!
    endBrCond k bit [] done []
    enterBlock bit
    let j ← aluI .sub64 k 1
    let idx ← aluI .lshr64 j 6
    let d ← digit a idx
    let incoming ← aluI .and64 (← alu .lshr64 d j) 1
    endBr trial [z,incoming,z]
    enterBlock trial
    obs 108
    let i := trial.params[0]!
    let c := trial.params[1]!
    let borrow := trial.params[2]!
    endBrCond (← AllocBuildM.cmp .ult i width) subBody [] decideBit []
    enterBlock subBody
    let x ← getLimb rem i
    let (twice,hi) ← wide .addCarry64 x x c
    let (diff,low) ← wide .subBorrow64 twice (← digit b i) borrow
    putLimb rem i diff
    endBr trial [← aluI .add64 i 1,hi,low]
    enterBlock decideBit
    endBrCond borrow restore [z,z] next []
    enterBlock restore
    obs 109
    let u := restore.params[0]!
    endBrCond (← AllocBuildM.cmp .ult u width) restoreBody [] next []
    enterBlock restoreBody
    let (sum,carry) ← wide .addCarry64 (← getLimb rem u) (← digit b u) restore.params[1]!
    putLimb rem u sum
    endBr restore [← aluI .add64 u 1,carry]
    enterBlock next
    if modulo then endBr step [j,z] else
      let v ← alu .or64 (← aluI .shl64 acc 1) (← aluI .xor64 borrow 1)
      putLimb q idx v
      endBr step [j,v]
    enterBlock done
    release a
    release b
    if modulo then finish rem width else
      release rem
      finish q na

private def comparison (op : NumOp) (name : String) := buildProc name 2 do
  let args ← entry 2
  let r ← callI64 NumLayout.compareMag args
  release args[0]!
  release args[1]!
  let cc := if op == .lt then CmpCond.ult else if op == .le then .ule else .eq
  endRet (← aluI .add64 (← aluI .shl64 (← AllocBuildM.cmp cc r (← constI64 1)) 1) 1)

private def fromWordFunc := buildProc "nat_from_word" 1 do
  let x := (← entry 1)[0]!
  let p ← buffer (← constI64 2)
  store64 0 p x ArrayLayout.dataOff
  finish p (← constI64 1)

private def lowFunc := buildProc "nat_low_word" 1 do
  let x := (← entry 1)[0]!
  let d ← digit x (← constI64 0)
  release x
  endRet d

end Sinter.Runtime.BigNat.SSA
namespace Sinter.Runtime.BigNat.SSA
open Sinter.Ir Sinter.Perceus AllocBuildM

private def signFunc := buildProc "int_sign" 1 do
  let x := (← entry 1)[0]!
  let small ← reserveBlock
  let big ← reserveBlock
  endBrCond (← aluI .and64 x 1) small [] big []
  enterBlock small
  endRet (← aluI .lshr64 x 63)
  enterBlock big
  endRet (← AllocBuildM.cmp .eq (← aluI .lshr64 (← load64 0 x) 32)
    (← constI64 bigNegObjTag.toUInt64))

/-- Signed immediates are sign-extended two's complement before tagging.
    The magnitude 2^61 fits only on the negative side. -/
private def packFunc := buildProc "int_pack" 2 do
  let args ← entry 2
  let mag := args[0]!
  let neg := args[1]!
  let small ← reserveBlock
  let inlineVal ← reserveBlock
  let promote ← reserveBlock
  let large ← reserveBlock
  let positive ← reserveBlock
  let negative ← reserveBlock
  let write ← reserveBlock [.i64]
  let posHdr ← constI64 (packObjHdr 1 bigNatObjTag 0)
  let negHdr ← constI64 (packObjHdr 1 bigNegObjTag 0)
  let one ← constI64 1
  endBrCond (← aluI .and64 mag 1) small [] large []
  enterBlock small
  let bound ← alu .add64 (← constI64 (2^61)) neg
  let x ← aluI .lshr64 mag 1
  endBrCond (← AllocBuildM.cmp .ult x bound) inlineVal [] promote []
  enterBlock inlineVal
  endRet (← sel neg (← alu .sub64 (← constI64 2) mag) mag)
  enterBlock promote
  let p ← buffer (← constI64 2)
  store64 0 p x ArrayLayout.dataOff
  store64 0 p one ArrayLayout.sizeOff
  endBr write [p]
  enterBlock large
  endBrCond neg negative [] positive []
  enterBlock positive
  endRet mag
  enterBlock negative
  -- Subtracting zero acquires an exclusive reference, even for RC-zero roots.
  endBr write [← callNum .sub [mag,one]]
  enterBlock write
  let out := write.params[0]!
  store64 0 out (← sel neg negHdr posHdr)
  endRet out

private def absFunc := buildProc "int_nat_abs" 1 do
  let x := (← entry 1)[0]!
  let small ← reserveBlock
  let big ← reserveBlock
  endBrCond (← aluI .and64 x 1) small [] big []
  enterBlock small
  endRet (← sel (← aluI .lshr64 x 63) (← alu .sub64 (← constI64 2) x) x)
  enterBlock big
  endTailCall (NumLayout.index .sub) [x,← constI64 1]

private def unaryInt (op : NumOp) (name : String) := buildProc name 1 do
  let x := (← entry 1)[0]!
  match op with
  | .neg =>
    let neg ← aluI .xor64 (← callI64 NumLayout.sign [x]) 1
    endTailCall NumLayout.pack [← callNum .abs [x],neg]
  | .negSucc =>
    endTailCall NumLayout.pack [← callNum .add [x,← constI64 3],← constI64 1]
  | _ => endTailCall NumLayout.pack [x,← constI64 0]

private def signedFunc (op : NumOp) (name : String) := buildProc name 2 do
  let args ← entry 2
  let a := args[0]!
  let b := args[1]!
  let sa ← callI64 NumLayout.sign [a]
  let sb ← callI64 NumLayout.sign [b]
  let x ← callNum .abs [a]
  let y ← callNum .abs [b]
  let neg ← alu .xor64 sa sb
  match op with
  | .imul => endTailCall NumLayout.pack [← callNum .mul [x,y],neg]
  | .iadd | .isub =>
    let sum ← reserveBlock
    let diff ← reserveBlock
    let flip := op == .isub
    endBrCond neg (if flip then sum else diff) [] (if flip then diff else sum) []
    enterBlock sum
    endTailCall NumLayout.pack [← callNum .add [x,y],sa]
    enterBlock diff
    let lt ← AllocBuildM.cmp .eq (← callI64 NumLayout.compareMag [x,y]) (← constI64 0)
    let d ← callNum .sub [← sel lt y x,← sel lt x y]
    endTailCall NumLayout.pack [d,← alu .xor64 sa lt]
  | _ =>
    let ord ← callI64 NumLayout.compareMag [← sel sa y x, ← sel sa x y]
    release x
    release y
    let cc := if op == .ilt then CmpCond.ult else if op == .ile then .ule else .eq
    let same ← AllocBuildM.cmp cc ord (← constI64 1)
    let opposite ← if op == .ieq then constI64 0 else pure sa
    endRet (← aluI .add64 (← aluI .shl64 (← sel neg opposite same) 1) 1)

/-- For a negative dividend and nonzero divisor, Euclidean division
    uses ceil(x/y) = 1 + (x-1)/y and residue (y-1) - ((x-1)%y). -/
private def signedDivision (euclidean modulo : Bool) (name : String) := buildProc name 2 do
  let args ← entry 2
  let a := args[0]!
  let b := args[1]!
  let sa ← callI64 NumLayout.sign [a]
  let sb ← callI64 NumLayout.sign [b]
  let x ← callNum .abs [a]
  let y ← callNum .abs [b]
  let sign ← if modulo then pure sa else alu .xor64 sa sb
  if euclidean then
    let rounded ← reserveBlock
    let simple ← reserveBlock
    let nz ← AllocBuildM.cmp .ne y (← constI64 1)
    endBrCond (← alu .and64 sa nz) rounded [] simple []
    enterBlock rounded
    let one ← constI64 3
    let u ← callNum .sub [x,one]
    if modulo then
      let v ← callI64 runtimeDupIdx [y]
      let r ← callNum .mod [u,y]
      let d ← callNum .sub [← callNum .sub [v,one],r]
      endTailCall NumLayout.pack [d,← constI64 0]
    else
      let q ← callNum .div [u,y]
      endTailCall NumLayout.pack [← callNum .add [q,one],sign]
    enterBlock simple
  endTailCall NumLayout.pack [← callNum (if modulo then .mod else .div) [x,y],sign]

def proc : NumOp → SinterFunc
  | .add => zipFunc .add "nat_add_slow"
  | .sub => zipFunc .sub "nat_sub_slow"
  | .mul => mulFunc
  | .div => divFunc false
  | .mod => divFunc true
  | .eq => comparison .eq "nat_eq_slow"
  | .lt => comparison .lt "nat_lt_slow"
  | .le => comparison .le "nat_le_slow"
  | .shl => shiftFunc true
  | .shr => shiftFunc false
  | .band => zipFunc .band "nat_and_slow" .and64
  | .bor => zipFunc .bor "nat_or_slow" .or64
  | .bxor => zipFunc .bxor "nat_xor_slow" .xor64
  | .fromWord => fromWordFunc
  | .low => lowFunc
  | .intOfNat => unaryInt .intOfNat "int_of_nat"
  | .negSucc => unaryInt .negSucc "int_neg_succ"
  | .neg => unaryInt .neg "int_neg"
  | .abs => absFunc
  | .iadd => signedFunc .iadd "int_add_slow"
  | .isub => signedFunc .isub "int_sub_slow"
  | .imul => signedFunc .imul "int_mul_slow"
  | .ieq => signedFunc .ieq "int_eq_slow"
  | .ilt => signedFunc .ilt "int_lt_slow"
  | .ile => signedFunc .ile "int_le_slow"
  | .tdiv => signedDivision false false "int_tdiv"
  | .tmod => signedDivision false true "int_tmod"
  | .ediv => signedDivision true false "int_ediv"
  | .emod => signedDivision true true "int_emod"

def funcs : Array SinterFunc :=
  #[lenFunc,readFunc,allocFunc,finishFunc,cmpFunc,signFunc,packFunc] ++
    (NumOp.all.map proc).toArray

end Sinter.Runtime.BigNat.SSA
