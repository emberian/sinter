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

/-- Read the low word and a flag for additional limbs. A boxed magnitude
    always has a first digit, including when storage has spare capacity. -/
private def peekWord (x : VReg) : AllocBuildM (VReg × VReg) := do
  let large ← reserveBlock
  let done ← reserveBlock [.i64,.i64]
  let small ← aluI .and64 x 1
  endBrCond small done [← aluI .lshr64 x 1,← constI64 0] large []
  enterBlock large
  endBr done [← load64 0 x ArrayLayout.dataOff,← aluI .sub64 (← load64 0 x ArrayLayout.sizeOff) 1]
  enterBlock done
  return (done.params[0]!,done.params[1]!)

private def dropNat (x : VReg) : AllocBuildM Unit := do
  let big ← reserveBlock
  let done ← reserveBlock
  endBrCond (← aluI .and64 x 1) done [] big []
  enterBlock big
  release x
  endBr done
  enterBlock done

/-- All input digits have already been read. Only reclaim an exclusive
    box. In particular two owned references to the same value cannot
    both pass the test. -/
private def returnWordFunc := buildProc "nat_return_word" 3 do
  let args ← entry 3
  let x := args[0]!
  let a := args[1]!
  let b := args[2]!
  let small ← reserveBlock
  let large ← reserveBlock
  endBrCond (← aluI .lshr64 x 62) large [] small []
  enterBlock small
  release a
  release b
  endRet (← aluI .add64 (← aluI .shl64 x 1) 1)
  enterBlock large
  for (p,q) in [(a,b),(b,a)] do
    let inspect ← reserveBlock
    let reuse ← reserveBlock
    let next ← reserveBlock
    endBrCond (← aluI .and64 p 1) next [] inspect []
    enterBlock inspect
    endBrCond (← AllocBuildM.cmp .eq (← load64 0 p) (← constI64 1) true) reuse [] next []
    enterBlock reuse
    -- Int.natAbs also enters subtraction with a signed magnitude.
    store64 0 p (← constI64 (packObjHdr 1 bigNatObjTag 0))
    store64 0 p x ArrayLayout.dataOff
    release q
    endRet p
    enterBlock next
  dropNat a
  dropNat b
  let one ← constI64 1
  let p ← buffer one
  store64 0 p one ArrayLayout.sizeOff
  store64 0 p x ArrayLayout.dataOff
  endRet p

/-- One base-2^32 quotient digit. For B = 2^32 the dividend is
    r*B + next, r < den, B^2/2 ≤ den. Estimate from the high half,
    cap at B-1 and correct while q*low > rem*B + next. When rem ≥ B
    the comparison is automatically false (the right side would wrap).
    The final difference is in [0,den), so its low word is exact. -/
private def remDigit (r next den dh dl mask : VReg) : AllocBuildM VReg := do
  let est ← alu .udiv64 r dh
  let q ← sel (← AllocBuildM.cmp .ugt est mask) mask est
  let trial ← reserveBlock [.i64]
  let done ← reserveBlock
  endBr trial [q]
  enterBlock trial
  obs 114
  let t := trial.params[0]!
  let rem ← alu .sub64 r (← alu .mul64 t dh)
  let rhs ← alu .or64 (← aluI .shl64 rem 32) next
  let over ← AllocBuildM.cmp .ugt (← alu .mul64 t dl) rhs
  let fits ← AllocBuildM.cmp .ule rem mask
  endBrCond (← alu .and64 fits over) trial [← aluI .sub64 t 1] done []
  enterBlock done
  alu .sub64 (← alu .or64 (← aluI .shl64 r 32) next) (← alu .mul64 t den)

/-- Reduce hi:lo without allocating a dividend. Normalize only after
    reducing the high word, so no leading bit is lost. -/
private def remWide (hi lo m : VReg) : AllocBuildM VReg := do
  let reduce ← reserveBlock
  let norm ← reserveBlock [.i64]
  endBrCond (← AllocBuildM.cmp .ult hi m) norm [hi] reduce []
  enterBlock reduce
  endBr norm [← alu .urem64 hi m]
  enterBlock norm
  let z ← constI64 0
  let s ← alu .clz64 m m
  let den ← alu .shl64 m s
  let carry ← sel s (← alu .lshr64 lo (← alu .sub64 z s)) z
  let h ← alu .or64 (← alu .shl64 norm.params[0]! s) carry
  let l ← alu .shl64 lo s
  let mask ← constI64 0xffffffff
  let dh ← aluI .lshr64 den 32
  let dl ← alu .and64 den mask
  let r ← remDigit h (← aluI .lshr64 l 32) den dh dl mask
  alu .lshr64 (← remDigit r (← alu .and64 l mask) den dh dl mask) s

/-- For X = hi:lo, q = high128(X * floor(2^128/m)) is either the exact
    quotient or one less. Accumulate all four partial products, including
    both carries out of limb one. X - qm can occupy 65 bits. -/
private def barrett (hi lo m mh ml : VReg) : AllocBuildM VReg := do
  let z ← constI64 0
  let (_,ll) ← wide .umulWide64 lo ml
  let (lh,lhi) ← wide .umulWide64 lo mh
  let (hl,hli) ← wide .umulWide64 hi ml
  let (hh,hhi) ← wide .umulWide64 hi mh
  let (mid,c) ← wide .addCarry64 ll lh z
  let (_,d) ← wide .addCarry64 mid hl z
  let (top,u) ← wide .addCarry64 hh lhi c
  let (q,v) ← wide .addCarry64 top hli d
  let qh ← alu .add64 hhi (← alu .add64 u v)
  let (pl,ph) ← wide .umulWide64 q m
  let (r,borrow) ← wide .subBorrow64 lo pl z
  let high ← alu .sub64 hi (← alu .add64 ph (← alu .mul64 qh m))
  let extra ← alu .sub64 high borrow
  let correct ← alu .or64 extra (← AllocBuildM.cmp .uge r m)
  sel correct (← alu .sub64 r m) r

/-- The first two arguments are owned Nats. The modulus and reciprocal
    are raw constants. Preserve exact arithmetic for multi-limb factors. -/
private def barrettFunc := buildProc "nat_mul_mod_barrett" 5 do
  let args ← entry 5
  let a := args[0]!
  let b := args[1]!
  let m := args[2]!
  let (x,u) ← peekWord a
  let (y,v) ← peekWord b
  let slow ← reserveBlock
  let fast ← reserveBlock
  endBrCond (← alu .or64 u v) slow [] fast []
  enterBlock slow
  let prod ← callNum .mul [a,b]
  endTailCall (NumLayout.index .mod) [prod,← callNum .fromWord [m]]
  enterBlock fast
  let (lo,hi) ← wide .umulWide64 x y
  endTailCall NumLayout.returnWord [← barrett hi lo m args[3]! args[4]!,a,b]

private def modFunc (mul : Bool) := buildProc (if mul then "nat_mul_mod" else "nat_add_mod") 3 do
  let args ← entry 3
  let a := args[0]!
  let b := args[1]!
  let m := args[2]!
  let (x,u) ← peekWord a
  let (y,v) ← peekWord b
  let (d,w) ← peekWord m
  let many ← alu .or64 (← alu .or64 u v) w
  let slow ← reserveBlock
  let fast ← reserveBlock
  endBrCond (← alu .or64 many (← AllocBuildM.cmp .eq d (← constI64 0))) slow [] fast []
  enterBlock slow
  let val ← callNum (if mul then .mul else .add) [a,b]
  endTailCall (NumLayout.index .mod) [val,m]
  enterBlock fast
  let (lo,hi) ← if mul then wide .umulWide64 x y else wide .addCarry64 x y (← constI64 0)
  dropNat m
  let narrow ← reserveBlock
  let full ← reserveBlock
  endBrCond hi full [] narrow []
  enterBlock narrow
  endTailCall NumLayout.returnWord [← alu .urem64 lo d,a,b]
  enterBlock full
  endTailCall NumLayout.returnWord [← remWide hi lo d,a,b]

/-- Common field corrections. These identities are deliberately distinct
    from modular addition. The arguments need not be reduced or even
    smaller than the modulus. Route a 65-bit result to the general path. -/
private def correctedFunc (add : Bool) :=
  buildProc (if add then "nat_add_once" else "nat_sub_wrap") 3 do
    let args ← entry 3
    let a := args[0]!
    let b := args[1]!
    let m := args[2]!
    let (x,u) ← peekWord a
    let (y,v) ← peekWord b
    let (d,w) ← peekWord m
    let many ← alu .or64 (← alu .or64 u v) w
    let z ← constI64 0
    let (r,bad) ← if add then do
        let (lo,c) ← wide .addCarry64 x y z
        let ge ← AllocBuildM.cmp .uge lo d
        let take ← alu .or64 c ge
        pure (← sel take (← alu .sub64 lo d) lo,← alu .or64 many (← alu .and64 c ge))
      else do
        let diff ← alu .sub64 y x
        let neg ← sel (← AllocBuildM.cmp .ult d diff) z (← alu .sub64 d diff)
        pure (← sel (← AllocBuildM.cmp .ult x y) neg (← alu .sub64 x y),many)
    let slow ← reserveBlock
    let yes ← reserveBlock
    let no ← reserveBlock
    let fast ← reserveBlock
    endBrCond bad slow [] fast []
    enterBlock slow
    if add then
      let sum ← callNum .add [a,b]
      endBrCond (← callI64 NumLayout.compareMag [sum,m]) yes [] no []
      enterBlock yes
      endTailCall (NumLayout.index .sub) [sum,m]
      enterBlock no
      release m
      endRet sum
    else
      endBrCond (← callI64 NumLayout.compareMag [a,b]) yes [] no []
      enterBlock yes
      release m
      endTailCall (NumLayout.index .sub) [a,b]
      enterBlock no
      endTailCall (NumLayout.index .sub) [m,← callNum .sub [b,a]]
    enterBlock fast
    dropNat m
    endTailCall NumLayout.returnWord [r,a,b]

/-- A boxed index is beyond every addressable limb. A value-producing
    AND needs the actual power of two on a hit, a predicate never does. -/
private def testBitFunc (mask : Bool) :=
  buildProc (if mask then "nat_mask_bit" else "nat_test_bit") 2 do
    let args ← entry 2
    let x := args[0]!
    let k := args[1]!
    let one ← constI64 1
    let inspect ← reserveBlock
    let miss ← reserveBlock
    let hit ← reserveBlock
    endBrCond (← aluI .and64 k 1) inspect [] miss []
    enterBlock inspect
    let count ← aluI .lshr64 k 1
    let limb ← digit x (← aluI .lshr64 count 6)
    endBrCond (← alu .and64 limb (← alu .shl64 one count)) hit [] miss []
    enterBlock miss
    release x
    release k
    endRet one
    enterBlock hit
    release x
    if mask then endTailCall (NumLayout.index .shl) [← constI64 3,k]
    else endRet (← constI64 3)

/-- No initialized limb above the updated one changes. When growing,
    initialize the gap and publish the new length only after the copy. -/
private def setBitFunc := buildProc "nat_set_bit" 2 do
  let args ← entry 2
  let x := args[0]!
  let k := args[1]!
  let one ← constI64 1
  let invalid ← reserveBlock
  let start ← reserveBlock
  endBrCond (← aluI .and64 k 1) start [] invalid []
  enterBlock invalid
  endTrap 10
  enterBlock start
  let count ← aluI .lshr64 k 1
  let idx ← aluI .lshr64 count 6
  let bit ← alu .shl64 one count
  let small ← reserveBlock
  let big ← reserveBlock
  let inlineOK ← alu .and64 (← aluI .and64 x 1) (← AllocBuildM.cmp .ult count (← constI64 62))
  endBrCond inlineOK small [] big []
  enterBlock small
  endRet (← alu .or64 x (← aluI .shl64 bit 1))
  enterBlock big
  let n ← lengthOf x
  let size ← sel (← AllocBuildM.cmp .ult idx n) n (← aluI .add64 idx 1)
  let p ← prepare x size
  let loop ← reserveBlock [.i64]
  let copy ← reserveBlock
  let done ← reserveBlock
  let free ← reserveBlock
  let ret ← reserveBlock
  endBr loop [← sel (← AllocBuildM.cmp .eq x p) n (← constI64 0)]
  enterBlock loop
  obs 115
  let i := loop.params[0]!
  endBrCond (← AllocBuildM.cmp .ult i size) copy [] done []
  enterBlock copy
  putLimb p i (← digit x i)
  endBr loop [← aluI .add64 i 1]
  enterBlock done
  putLimb p idx (← alu .or64 (← getLimb p idx) bit)
  store64 0 p size ArrayLayout.sizeOff
  endBrCond (← AllocBuildM.cmp .eq x p) ret [] free []
  enterBlock free
  release x
  endBr ret
  enterBlock ret
  endRet p

private def zipFunc (op : NumOp) (name : String) (bitOp : AluOp := .and64) :=
  buildProc name 2 do
    let args ← entry 2
    let a := args[0]!
    let b := args[1]!
    if op == .add || op == .sub then
      let (x,u) ← peekWord a
      let (y,v) ← peekWord b
      let fast ← reserveBlock
      let slow ← reserveBlock
      let (val,carry) ← if op == .add then wide .addCarry64 x y (← constI64 0)
        else do pure (← sel (← AllocBuildM.cmp .ult x y) (← constI64 0) (← alu .sub64 x y),← constI64 0)
      endBrCond (← alu .or64 (← alu .or64 u v) carry) slow [] fast []
      enterBlock fast
      endTailCall NumLayout.returnWord [val,a,b]
      enterBlock slow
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

/-- Normalize to a full leading word. The extra word receives the
    carry, including when no shift was needed. -/
private def normalizedCopy (a n shift : VReg) : AllocBuildM VReg := do
  let out ← buffer (← aluI .add64 n 1)
  let z ← constI64 0
  let back ← alu .sub64 z shift
  let loop ← reserveBlock [.i64,.i64]
  let body ← reserveBlock
  let done ← reserveBlock
  endBr loop [z,z]
  enterBlock loop
  obs 107
  let i := loop.params[0]!
  let carry := loop.params[1]!
  endBrCond (← AllocBuildM.cmp .ult i n) body [] done []
  enterBlock body
  let d ← digit a i
  putLimb out i (← alu .or64 carry (← alu .shl64 d shift))
  endBr loop [← aluI .add64 i 1,← sel shift (← alu .lshr64 d back) z]
  enterBlock done
  putLimb out n carry
  return out

private def halfAddr (p i : VReg) : AllocBuildM VReg := do
  alu .add64 p (← aluI .shl64 i 2)

private def half (p i : VReg) : AllocBuildM VReg := do
  let x ← freshReg .i64
  emit (.sliceLoad .w32 true x 0 (← halfAddr p i) (← peekLiveTok) ArrayLayout.dataOff)
  return x

private def putHalf (p i x : VReg) : AllocBuildM Unit := do
  let out ← freshReg .tok
  emit (.sliceStore .w32 out 0 (← halfAddr p i) x (← peekLiveTok) ArrayLayout.dataOff)
  setLiveTok out

/-- Long division in radix 2^32. A normalized divisor has top digit
    at least 2^31. Dividing the top two dividend digits by it gives
    an upper estimate, at most two too large. Subtract the product,
    then add the divisor back until the high borrow clears. Each
    digit product plus incoming borrow fits in an unsigned word. -/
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
    let nb ← lengthOf b
    let top ← digit b (← aluI .sub64 nb 1)
    let shift ← alu .clz64 top top
    let u ← normalizedCopy a na shift
    let v ← normalizedCopy b nb shift
    release a
    release b
    let n ← aluI .shl64 nb 1
    let den ← half v (← aluI .sub64 n 1)
    let mask ← constI64 0xffffffff
    let size ← aluI .add64 (← alu .sub64 na nb) 1
    let q ← if modulo then pure z else buffer size
    let step ← reserveBlock [.i64]
    let estimate ← reserveBlock
    let trial ← reserveBlock [.i64,.i64]
    let subBody ← reserveBlock
    let check ← reserveBlock
    let correct ← reserveBlock [.i64,.i64]
    let restore ← reserveBlock [.i64,.i64]
    let addBody ← reserveBlock
    let retry ← reserveBlock
    let next ← reserveBlock
    let done ← reserveBlock
    endBr step [← aluI .shl64 size 1]
    enterBlock step
    obs 108
    let left := step.params[0]!
    endBrCond left estimate [] done []
    enterBlock estimate
    let j ← aluI .sub64 left 1
    let endIdx ← alu .add64 j n
    let hi ← half u endIdx
    let lo ← half u (← aluI .sub64 endIdx 1)
    let num ← alu .or64 (← aluI .shl64 hi 32) lo
    let guess ← alu .udiv64 num den
    let candidate ← sel (← AllocBuildM.cmp .ult guess mask) guess mask
    endBr trial [z,z]
    enterBlock trial
    obs 109
    let i := trial.params[0]!
    let borrow := trial.params[1]!
    endBrCond (← AllocBuildM.cmp .ult i n) subBody [] check []
    enterBlock subBody
    let atIdx ← alu .add64 i j
    let x ← half u atIdx
    let prod ← alu .add64 (← alu .mul64 candidate (← half v i)) borrow
    let diff ← alu .sub64 x (← alu .and64 prod mask)
    putHalf u atIdx diff
    let carry ← alu .add64 (← aluI .lshr64 prod 32) (← aluI .lshr64 diff 63)
    endBr trial [← aluI .add64 i 1,carry]
    enterBlock check
    endBr correct [candidate,← alu .sub64 hi borrow]
    enterBlock correct
    obs 110
    let d := correct.params[0]!
    let high := correct.params[1]!
    endBrCond high restore [z,z] next []
    enterBlock restore
    obs 111
    let k := restore.params[0]!
    let c := restore.params[1]!
    endBrCond (← AllocBuildM.cmp .ult k n) addBody [] retry []
    enterBlock addBody
    let dst ← alu .add64 k j
    let sum ← alu .add64 c (← alu .add64 (← half u dst) (← half v k))
    putHalf u dst sum
    endBr restore [← aluI .add64 k 1,← aluI .lshr64 sum 32]
    enterBlock retry
    endBr correct [← aluI .sub64 d 1,← alu .add64 high c]
    enterBlock next
    putHalf u endIdx z
    unless modulo do putHalf q j d
    endBr step [j]
    enterBlock done
    release v
    if modulo then
      let back ← alu .sub64 z shift
      let unshift ← reserveBlock [.i64]
      let write ← reserveBlock
      let ret ← reserveBlock
      endBr unshift [z]
      enterBlock unshift
      obs 112
      let t := unshift.params[0]!
      endBrCond (← AllocBuildM.cmp .ult t nb) write [] ret []
      enterBlock write
      let succ ← aluI .add64 t 1
      let low ← alu .lshr64 (← getLimb u t) shift
      let cross ← alu .shl64 (← getLimb u succ) back
      putLimb u t (← alu .or64 low (← sel shift cross z))
      endBr unshift [succ]
      enterBlock ret
      finish u nb
    else
      release u
      finish q size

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

/-- Convert an owned Nat to the unboxed binary64 bit pattern. Normalize
    two adjacent digits into a 64-bit window with the implicit bit at
    bit 63. The low eleven bits and the discarded tail decide rounding. -/
private def toFloatFunc := buildProc "nat_to_float" 1 do
  let x := (← entry 1)[0]!
  let zero ← constI64 0
  let inf ← constI64 0x7ff0000000000000
  let search ← reserveBlock [.i64]
  let read ← reserveBlock
  let found ← reserveBlock
  let align ← reserveBlock
  let lower ← reserveBlock [.i64,.i64]
  let more ← reserveBlock
  let round ← reserveBlock
  let done ← reserveBlock [.i64]
  endBr search [← lengthOf x]
  enterBlock search
  obs 120
  let n := search.params[0]!
  endBrCond n read [] done [zero]
  enterBlock read
  let k ← aluI .sub64 n 1
  let top ← digit x k
  endBrCond top found [] search [k]
  enterBlock found
  endBrCond (← AllocBuildM.cmp .uge k (← constI64 16)) done [inf] align []
  enterBlock align
  let s ← alu .clz64 top top
  -- nat_digit zero-extends out-of-range reads, including k-1 at k=0.
  let prev ← aluI .sub64 k 1
  let lo ← digit x prev
  let carry ← sel s (← alu .lshr64 lo (← alu .sub64 zero s)) zero
  let window ← alu .or64 (← alu .shl64 top s) carry
  let tailBits ← alu .shl64 lo s
  endBr lower [← sel k prev zero,tailBits]
  enterBlock lower
  obs 121
  let left := lower.params[0]!
  let sticky := lower.params[1]!
  endBrCond left more [] round []
  enterBlock more
  let i ← aluI .sub64 left 1
  endBr lower [i,← alu .or64 sticky (← getLimb x i)]
  enterBlock round
  let significand ← aluI .lshr64 window 11
  let guardBit ← aluI .and64 (← aluI .lshr64 window 10) 1
  let rest ← alu .or64 sticky (← aluI .and64 window 1023)
  let up ← alu .and64 guardBit (← alu .or64 significand (← AllocBuildM.cmp .ne rest zero))
  -- Include the hidden bit in the addition. Its carry raises the
  -- exponent, including the correctly rounded transition to infinity.
  let exponent ← alu .sub64 (← aluI .add64 (← aluI .shl64 k 6) (1022+63)) s
  let bits ← alu .add64 (← aluI .shl64 exponent 52) (← alu .add64 significand up)
  endBr done [bits]
  enterBlock done
  dropNat x
  endRet done.params[0]!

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
  | .mulMod => modFunc true
  | .mulModBarrett => barrettFunc
  | .addMod => modFunc false
  | .addOnce => correctedFunc true
  | .subWrap => correctedFunc false
  | .testBit => testBitFunc false
  | .maskBit => testBitFunc true
  | .setBit => setBitFunc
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
  | .toFloat => toFloatFunc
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
  #[lenFunc,readFunc,allocFunc,finishFunc,cmpFunc,signFunc,packFunc,returnWordFunc] ++
    (NumOp.all.map proc).toArray

end Sinter.Runtime.BigNat.SSA
