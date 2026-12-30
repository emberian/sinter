/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.SinterSsa

/-! Kernel reduction sees arrays as lists. Build a balanced index of shared
    tails for random reads, and keep register sets in the kernel's native
    multiword bitset (Nat). The list checker remains the specification. -/
set_option autoImplicit false
namespace Sinter.Ir

namespace WfFast

private def stream (xs : List SinterSlot) (n : Nat) :
    List SinterBlock → Nat → List SinterSlot → List (List SinterSlot) → Option (Array (List SinterSlot))
  | [], _, _, rev => some ⟨rev.reverse⟩
  | b :: bs, i, rest, rev =>
    let lo := b.startOp.toNat
    let hi := b.endOp.toNat
    if lo < hi && hi ≤ n then
      let tail := if lo == i then rest else xs.drop lo
      let block := tail.take (hi-lo)
      if block.length == hi-lo then stream xs n bs hi (tail.drop (hi-lo)) (block :: rev)
      else none
    else none

def slices (f : SinterFunc) (decoded : Option (List SinterSlot)) :=
  decoded.bind fun xs => stream xs f.numOps.toNat f.blocks.toList 0 xs []

theorem slices_eq (f : SinterFunc) (decoded : Option (List SinterSlot)) :
    slices f decoded = f.slicesFrom decoded := by
  have old : f.slicesFrom decoded = f.slicesList decoded := by
    unfold SinterFunc.slicesFrom
    rw [SinterFunc.slicesList_eq_windows, ite_self]
  rw [old]
  cases decoded with
  | none => rfl
  | some xs =>
    have aux (is : List Nat) (i : Nat) (acc : List (List SinterSlot)) :
        stream xs f.numOps.toNat (is.map fun j => f.blocks[j]!) i (xs.drop i) acc =
        is.foldlM (init := acc.reverse.toArray) fun a j =>
          let b := f.blocks[j]!
          let lo := b.startOp.toNat
          let hi := b.endOp.toNat
          if lo < hi && hi ≤ f.numOps.toNat then
            let block := (xs.drop lo).take (hi-lo)
            if block.length == hi-lo then some (a.push block) else none
          else none := by
      induction is generalizing i acc with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, stream, List.foldlM_cons]
        split
        next h =>
          have le := Nat.le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
          have tail (a : Nat) : (if a == i then xs.drop i else xs.drop a) = xs.drop a := by
            split
            next e => rw [beq_iff_eq.mp e]
            · rfl
          rw [tail, List.drop_drop, Nat.add_sub_of_le le]
          split
          · simp only [ih, List.reverse_cons, bind, Option.bind, List.push_toArray]; try rfl
          · rfl
        · rfl
    have rows : (List.range f.blocks.size).map (fun j => f.blocks[j]!) = f.blocks.toList := by
      apply List.ext_getElem
      · simp
      intro i hi hi'
      simp only [List.length_map, List.length_range] at hi
      simp [hi]
    specialize aux (List.range f.blocks.size) 0 []
    rw [rows, List.drop_zero] at aux
    exact aux

private def words : List UInt8 → List VReg
  | a :: b :: bs => (a.toUInt16 + (b.toUInt16 <<< 8)) :: words bs
  | _ => []

private theorem words_drop (i : Nat) (xs : List UInt8) :
    (words xs).drop i = words (xs.drop (2*i)) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ]
    match xs with
    | [] | [_] => rfl
    | a :: b :: bs => exact ih bs

private theorem words_take (n : Nat) (xs : List UInt8) (h : 2*n ≤ xs.length) :
    some ((words xs).take n) = SinterFunc.decodeArgsStream n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ] at h
    match xs with
    | [] | [_] => simp at h
    | a :: b :: bs =>
      simp only [List.length_cons] at h
      simp only [words, List.take_succ_cons, SinterFunc.decodeArgsStream, ← ih bs (by omega), Option.map_some]

structure Tables where
  ty : VReg → Option ValTy
  params : UInt16 → UInt8 → Option (List VReg)

def tables (f : SinterFunc) : Tables :=
  let types := TailIndex.ofList f.regTypes.toList
  let args := TailIndex.ofList (words f.argsSlab.data.toList)
  ⟨fun r => types.get? r.toNat,
   fun o n => if 2 * (o.toNat + n.toNat) ≤ f.argsSlab.size then
      some ((args.suffix o.toNat).take n.toNat) else none⟩

private theorem ty_eq (f : SinterFunc) : (tables f).ty = regTy? f := by
  funext r
  simp [tables, regTy?, getElem?_def]

private theorem params_eq (f : SinterFunc) : (tables f).params = f.getArgs := by
  funext o n
  rw [SinterFunc.getArgs, SinterFunc.getArgs_eq_window, ← SinterFunc.getArgsList_eq_window]
  simp only [tables, TailIndex.suffix_ofList, words_drop, SinterFunc.getArgsList]
  split
  next h =>
    apply words_take
    rw [List.length_drop]
    change 2 * n.toNat ≤ f.argsSlab.size - _
    omega
  · rfl

private def nativeTables (f : SinterFunc) : Tables := ⟨regTy? f, f.getArgs⟩

private theorem tables_eq : @tables = @nativeTables := by
  funext f
  unfold nativeTables
  rw [← ty_eq, ← params_eq]

private theorem slices_exec : @SinterFunc.slicesFrom = @slices := by
  funext f decoded
  exact (slices_eq f decoded).symm

private theorem bits_append (xs ys : List VReg) : bits (xs ++ ys) = bits xs ||| bits ys := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih => simp only [List.cons_append, bits, insert, ih]; ac_rfl

private theorem bits_filter (xs ys : List VReg) :
    bits (xs.filter ys.contains) = bits xs &&& bits ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    have e := congrFun (has_bits ys) x
    unfold has at e
    simp only [List.filter_cons, bits, insert, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, Nat.testBit_and] at *
    by_cases hx : x.toNat = i
    · subst i
      cases h : ys.contains x <;> simp [bits, insert, Nat.shiftLeft_eq, Nat.testBit_two_pow, ih, e, show (bits ys).testBit x.toNat = _ from e.trans h] <;> simp_all
    · cases h : ys.contains x <;> simp [bits, insert, Nat.shiftLeft_eq, Nat.testBit_two_pow, hx, ih]

def nonTok (t : Tables) (defined : Nat) (r : VReg) : Bool :=
  has defined r &&
  match t.ty r with
  | some ty => ty != .tok && ty != .shapeGuard
  | none    => false

def typed (t : Tables) (defined : Nat) (r : VReg) (expected : ValTy) : Bool :=
  has defined r && (t.ty r == some expected)

def define (t : Tables) (defined : Nat) (dst : VReg) (expected : ValTy) :
    Option Nat :=
  if expected != .tok && !has defined dst && (t.ty dst == some expected) then
    some (insert defined dst)
  else
    none

def fresh (t : Tables) (defined : Nat) (tokOut : VReg) :
    Option Nat :=
  if !has defined tokOut && (t.ty tokOut == some .tok) then
    some (insert defined tokOut)
  else
    none

def ops (mods : Nat → Option SinterFunc) (t : Tables) :
    List SinterSlot → VReg → Nat → List GuardFact → Option (VReg × Nat × List GuardFact)
  | [], curTok, defined, guards => some (curTok, defined, guards)
  | s :: rest, curTok, defined, guards =>
    if s.isTerminator then none else
    match s with
    | .const64 ty dst _ =>
      match define t defined dst ty with
      | some def' => ops mods t rest curTok def' guards
      | none => none
    | .mov ty dst src =>
      if typed t defined src ty then
        match define t defined dst ty with
        | some def' => ops mods t rest curTok def' guards
        | none => none
      else none
    | .alu _ dst s1 s2 =>
      if nonTok t defined s1 && nonTok t defined s2 then
        match t.ty dst with
        | some ty =>
          match define t defined dst ty with
          | some def' => ops mods t rest curTok def' guards
          | none => none
        | none => none
      else none
    | .aluImm _ dst s1 _ =>
      if nonTok t defined s1 then
        match t.ty dst with
        | some ty =>
          match define t defined dst ty with
          | some def' => ops mods t rest curTok def' guards
          | none => none
        | none => none
      else none
    | .wide _ dLo dHi s1 s2 s3 =>
      if dLo != dHi && typed t defined s1 .i64 && typed t defined s2 .i64 &&
         (s3 == noReg || typed t defined s3 .i64) then
        match define t defined dLo .i64 with
        | some def1 =>
          match define t def1 dHi .i64 with
          | some def2 => ops mods t rest curTok def2 guards
          | none => none
        | none => none
      else none
    | .cmp _ _ dst s1 s2 =>
      if nonTok t defined s1 && nonTok t defined s2 then
        match define t defined dst .i64 with
        | some def' => ops mods t rest curTok def' guards
        | none => none
      else none
    | .select ty dst cond vt vf =>
      if nonTok t defined cond && typed t defined vt ty && typed t defined vf ty then
        match define t defined dst ty with
        | some def' => ops mods t rest curTok def' guards
        | none => none
      else none
    | .sliceLoad w _ dst _ idx tok _ =>
      let resTy : ValTy := if w == .w128 then .v128 else .i64
      if tok == curTok && typed t defined idx .i64 then
        match define t defined dst resTy with
        | some def' => ops mods t rest curTok def' guards
        | none => none
      else none
    | .sliceStore w tokOut _ idx valReg tokIn _ =>
      let okVal := if w == .w128 then typed t defined valReg .v128 else nonTok t defined valReg
      if tokIn == curTok && typed t defined idx .i64 && okVal then
        match fresh t defined tokOut with
        | some def' => ops mods t rest tokOut def' guards
        | none => none
      else none
    | .atomicLoad64 dst out o _ i k _ =>
      if k == curTok && (o == .relaxed || o == .acquire || o == .seqCst) && typed t defined i .i64 then do
        let defined ← define t defined dst .i64
        let next ← fresh t defined out
        ops mods t rest out next guards
      else none
    | .atomicStore64 out o _ i v k _ =>
      if k == curTok && (o == .relaxed || o == .release || o == .seqCst) && typed t defined i .i64 && typed t defined v .i64 then do
        let next ← fresh t defined out
        ops mods t rest out next guards
      else none
    | .atomicCas64 dst out _ _ i x y k _ =>
      if k == curTok && typed t defined i .i64 && typed t defined x .i64 && typed t defined y .i64 then do
        let defined ← define t defined dst .i64
        let next ← fresh t defined out
        ops mods t rest out next guards
      else none
    | .atomicRmw64 _ dst out _ _ i v k _ =>
      if k == curTok && typed t defined i .i64 && typed t defined v .i64 then do
        let defined ← define t defined dst .i64
        let next ← fresh t defined out
        ops mods t rest out next guards
      else none
    | .atomicFence out _ k =>
      if k == curTok then do
        let next ← fresh t defined out
        ops mods t rest out next guards
      else none
    | .atomicOr64 tokOut _ val tokIn =>
      if tokIn == curTok && typed t defined val .i64 then
        match fresh t defined tokOut with
        | some def' => ops mods t rest tokOut def' guards
        | none => none
      else none
    | .viewLen dst _ tok =>
      if tok == curTok then
        match define t defined dst .i64 with
        | some def' => ops mods t rest curTok def' guards
        | none => none
      else none
    | .observePt _ tok =>
      if tok == curTok then
        ops mods t rest curTok defined guards
      else none
    | .call retTy dst tokOut calleeId argsOff argsCnt tokIn =>
      if let some callee := mods calleeId.toNat then
        match t.params argsOff argsCnt with
        | some argRegs =>
          if tokIn == curTok && callee.arity == argsCnt && callee.retTy == retTy &&
             argRegs.all (nonTok t defined) then
            match define t defined dst retTy with
            | some def1 =>
              match fresh t def1 tokOut with
              | some def2 => ops mods t rest tokOut def2 guards
              | none => none
            | none => none
          else none
        | none => none
      else none
    | .fpSimd _ dst s1 s2 s3 _ =>
      let s1Ok := nonTok t defined s1
      let s2Ok := s2 == noReg || nonTok t defined s2
      let s3Ok := s3 == noReg || nonTok t defined s3
      if s1Ok && s2Ok && s3Ok then
        match t.ty dst with
        | some ty =>
          match define t defined dst ty with
          | some def' => ops mods t rest curTok def' guards
          | none => none
        | none => none
      else none
    | .shapeGuard dstGuard obj tok shapeId =>
      if tok == curTok && typed t defined obj .i64 &&
         !has defined dstGuard && (t.ty dstGuard == some .shapeGuard) then
        let gf : GuardFact := { guardReg := dstGuard, objReg := obj, tokReg := curTok, shapeId }
        ops mods t rest curTok (insert defined dstGuard) (gf :: guards)
      else none
    | .shapeLoad dst obj guardReg tok _ =>
      let validGuard := guards.any fun gf =>
        gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok
      if tok == curTok && validGuard && typed t defined obj .i64 then
        match define t defined dst .i64 with
        | some def' => ops mods t rest curTok def' guards
        | none => none
      else none
    | .shapeStore tokOut obj valReg guardReg tokIn _ =>
      let validGuard := guards.any fun gf =>
        gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok
      if tokIn == curTok && validGuard && typed t defined obj .i64 &&
         nonTok t defined valReg then
        match fresh t defined tokOut with
        | some def' => ops mods t rest tokOut def' guards
        | none => none
      else none
    | _ => none

def edge (fn : SinterFunc) (t : Tables) (defined : Nat) (tgtBlk : UInt16)
    (argsOff : UInt16) (argsCnt : UInt8) : Bool :=
  if h : tgtBlk.toNat < fn.blocks.size then
    let b := fn.blocks[tgtBlk.toNat]
    if b.paramsCnt != argsCnt then false else
    match t.params argsOff argsCnt, t.params b.paramsOff b.paramsCnt with
    | some actuals, some formals =>
      actuals.length == formals.length &&
      (actuals.zip formals).all fun (a, f) =>
        nonTok t defined a && (t.ty a == t.ty f)
    | _, _ => false
  else false

def block (mods : Nat → Option SinterFunc) (fn : SinterFunc) (t : Tables) (blkIdx : Nat) (blk : SinterBlock)
    (slots : List SinterSlot) (domIn : Nat) : Bool :=
  let start := blk.startOp.toNat
  let stop  := blk.endOp.toNat
  if !(start < stop && stop ≤ fn.numOps.toNat && slots.length == stop - start) then false else
  if blkIdx == 0 && blk.paramsCnt != fn.arity then false else
  if t.ty blk.tokParam != some .tok then false else
  match t.params blk.paramsOff blk.paramsCnt with
  | none => false
  | some params =>
    if params.contains blk.tokParam || !nodupRegs params then false else
    if params.any (has domIn) then false else
    if !params.all (fun p => match t.ty p with | some ty => ty != .tok && ty != .shapeGuard | none => false) then false else
    let bodySlots := slots.take (slots.length - 1)
    match slots.getLast? with
    | none => false
    | some term =>
      if !term.isTerminator then false else
      match ops mods t bodySlots blk.tokParam (insert (bits params ||| domIn) blk.tokParam) [] with
      | none => false
      | some (liveTok, defined, _) =>
        match term with
        | .br tgt aOff aCnt tokIn =>
          tokIn == liveTok && edge fn t defined tgt aOff aCnt
        | .brCond cond tb tOff tCnt fb fOff fCnt tokIn =>
          tokIn == liveTok && nonTok t defined cond &&
          edge fn t defined tb tOff tCnt &&
          edge fn t defined fb fOff fCnt
        | .brTable r off n d tokIn =>
          tokIn == liveTok && typed t defined r .i64 && fn.validTable off n d
        | .tailCall calleeId aOff aCnt tokIn =>
          if let some callee := mods calleeId.toNat then
            match t.params aOff aCnt with
            | some argRegs =>
              tokIn == liveTok && callee.arity == aCnt && callee.retTy == fn.retTy &&
              argRegs.all (nonTok t defined)
            | none => false
          else false
        | .ret retTy valReg tokIn =>
          tokIn == liveTok && retTy == fn.retTy && typed t defined valReg retTy
        | .trap _ => true
        | _ => false

private theorem nonTok_eq (f : SinterFunc) (xs : List VReg) :
    nonTok (tables f) (bits xs) = isDefinedNonTok f xs := by
  funext r
  simp only [nonTok, isDefinedNonTok, has_bits, ty_eq]
  rfl

private theorem typed_eq (f : SinterFunc) (xs : List VReg) :
    typed (tables f) (bits xs) = isDefinedTy f xs := by
  funext r ty
  simp only [typed, isDefinedTy, has_bits, ty_eq]

private theorem insert_bits (xs : List VReg) (r : VReg) :
    insert (bits xs) r = bits (r :: xs) := rfl

private def project (p : VReg × List VReg × List GuardFact) := (p.1, bits p.2.1, p.2.2)

private def lookupList (mods : List SinterFunc) (i : Nat) := mods[i]?

private theorem lookupList_at (mods : Array SinterFunc) (i : Nat) :
    lookupList mods.toList i = mods[i]? := by simp [lookupList]

set_option maxHeartbeats 2400000 in
private theorem ops_eq (mods : Array SinterFunc) (f : SinterFunc) (ss : List SinterSlot)
    (k : VReg) (xs : List VReg) (gs : List GuardFact) :
    ops (lookupList mods.toList) (tables f) ss k (bits xs) gs =
      (checkBlockOps mods f ss k xs gs).map project := by
  induction ss generalizing k xs gs with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp only [ops, checkBlockOps, SinterSlot.isTerminator, Bool.false_eq_true,
      ↓reduceIte, nonTok_eq, typed_eq, define, fresh, checkDefineNonTok, checkDefineFreshTok,
      has_bits, ty_eq, params_eq, lookupList_at, Array.getElem?_toList, getElem?_def, insert_bits]
    all_goals
      repeat' first
        | rfl
        | exact ih _ _ _
        | contradiction
        | (split at * <;> (try simp only [Option.map_none, bind, Option.bind, ↓reduceIte, ↓reduceDIte,
            Option.some.injEq, reduceCtorEq, insert_bits, has_bits, ty_eq, ih, *] at *))
    all_goals subst_vars <;> (try simp_all only [insert_bits, has_bits, ih]) <;> try contradiction
    exfalso
    apply_assumption <;> rfl

private theorem edge_eq (f : SinterFunc) (xs : List VReg) :
    edge f (tables f) (bits xs) = checkJumpEdge f xs := by
  funext b i n
  simp only [edge, checkJumpEdge, params_eq, nonTok_eq, ty_eq]
  rfl

set_option maxHeartbeats 800000 in
private theorem block_eq (mods : Array SinterFunc) (f : SinterFunc) (i : Nat) (b : SinterBlock)
    (ss : List SinterSlot) (xs : List VReg) :
    block (lookupList mods.toList) f (tables f) i b ss (bits xs) = checkBlockWfSlice mods f i b ss xs := by
  simp only [block, checkBlockWfSlice, params_eq, ty_eq, has_bits, ← bits_append, insert_bits, ops_eq]
  cases hp : f.getArgs b.paramsOff b.paramsCnt with
  | none => rfl
  | some ps =>
    cases hl : ss.getLast? with
    | none => rfl
    | some term =>
      dsimp only
      cases ho : checkBlockOps mods f (ss.take (ss.length-1)) b.tokParam
          (b.tokParam :: (ps ++ xs)) [] with
      | none => rfl
      | some p =>
        obtain ⟨k, ys, gs⟩ := p
        cases term <;> simp only [Option.map_some, project, edge_eq, nonTok_eq, typed_eq,
          lookupList_at, Array.getElem?_toList, getElem?_def, params_eq]
        all_goals try rfl
        case tailCall c _ _ _ =>
          by_cases h : c.toNat < mods.size <;> simp only [Array.length_toList, Array.getElem_toList, h, ↓reduceDIte] <;> rfl

private theorem foldM_map {α β γ : Type} (p : α → β) (f : α → γ → Option α)
    (g : β → γ → Option β) (step : ∀ a i, g (p a) i = (f a i).map p)
    (is : List γ) (a : α) :
    is.foldlM g (p a) = (is.foldlM f a).map p := by
  induction is generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons, step]
    cases f a x with
    | none => rfl
    | some b => exact ih b

private theorem fold_map {α β γ : Type} (p : α → β) (f : α → γ → α)
    (g : β → γ → β) (step : ∀ a i, g (p a) i = p (f a i))
    (is : List γ) (a : α) :
    is.foldl g (p a) = p (is.foldl f a) := by
  induction is generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, step, ih]

/-- Keep the actual destinations too, to enumerate them once for the
    cross-block check. In particular duplicate parameters must still fail. -/
def locals (t : Tables) (b : SinterBlock) (ss : List SinterSlot) : Option (Nat × List VReg) :=
  match t.params b.paramsOff b.paramsCnt with
  | none => none
  | some ps =>
    (ss.take (ss.length - 1)).foldlM (init := (bits ps, ps)) fun (s, xs) op =>
      match op with
      | .const64 _ d _ | .mov _ d _ | .alu _ d _ _ | .aluImm _ d _ _
      | .cmp _ _ d _ _ | .select _ d _ _ _ | .sliceLoad _ _ d _ _ _ _
      | .viewLen d _ _ | .call _ d _ _ _ _ _ | .fpSimd _ d _ _ _ _
      | .atomicLoad64 d .. | .atomicCas64 d .. | .atomicRmw64 _ d ..
      | .shapeLoad d _ _ _ _ =>
        if has s d then none else some (insert s d, d :: xs)
      | .wide _ a c .. =>
        if a == c || has s a || has s c then none
        else some (insert (insert s a) c, c :: a :: xs)
      | .atomicStore64 .. | .atomicFence .. | .sliceStore .. | .atomicOr64 ..
      | .observePt .. | .shapeGuard .. | .shapeStore .. => some (s, xs)
      | _ => none

private theorem locals_eq (f : SinterFunc) (b : SinterBlock) (ss : List SinterSlot) :
    locals (tables f) b ss = (blockLocalNonTokDefsSlice f b ss).map fun xs => (bits xs,xs) := by
  unfold locals blockLocalNonTokDefsSlice
  rw [params_eq]
  cases f.getArgs b.paramsOff b.paramsCnt with
  | none => rfl
  | some ps =>
    apply foldM_map (fun xs => (bits xs,xs))
    intro xs op
    cases op <;> simp only [has_bits] <;> first | rfl | split <;> rfl

def unique : List VReg → Nat → Option Nat
  | [], seen => some seen
  | x :: xs, seen => if has seen x then none else unique xs (insert seen x)

private theorem unique_eq (xs seen : List VReg) :
    unique xs (bits seen) = (addUniqueRegs xs seen).map bits := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [unique, addUniqueRegs, has_bits]
    split
    · rfl
    · exact ih (x :: seen)

def tokens (ss : List SinterSlot) (seen : Nat) : Option Nat :=
  (ss.take (ss.length - 1)).foldlM (init := seen) fun acc sl =>
    match sl with
    | .atomicLoad64 _ r .. | .atomicStore64 r .. | .atomicCas64 _ r ..
    | .atomicRmw64 _ _ r .. | .atomicFence r ..
    | .sliceStore _ r .. | .atomicOr64 r .. | .call _ _ r .. | .shapeStore r ..
    | .shapeGuard r .. => if has acc r then none else some (insert acc r)
    | _ => some acc

private theorem tokens_eq (ss : List SinterSlot) (seen : List VReg) :
    tokens ss (bits seen) = (addBlockTokAndGuardDefsSlice ss seen).map bits := by
  unfold tokens addBlockTokAndGuardDefsSlice
  apply foldM_map
  intro xs op
  cases op <;> simp only [has_bits] <;> first | rfl | split <;> rfl

private abbrev Rows := Array (List VReg)
private def pack (a : Rows) := a.toList.map bits
private def rev (a : Rows) := (pack a).reverse
private def pair (p : Rows × Rows) := (rev p.1, rev p.2)

private def prev (xs : List Nat) (i : Nat) :=
  if i < xs.length then xs[xs.length-1-i]? else none

private theorem prev_eq (a : Rows) (i : Nat) : prev (rev a) i = a[i]?.map bits := by
  by_cases h : i < a.size
  · have e : a.size - 1 - (a.size - 1 - i) = i := by omega
    simp [prev, rev, pack, h, List.getElem?_eq_getElem, List.getElem_reverse, e,
      show a.size-1-i < a.size by omega]
  · simp [prev, rev, pack, h, Array.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem pack_get (a : Rows) (i : Nat) : (pack a)[i]! = bits a[i]! := by
  by_cases h : i < a.size
  · simp [pack, h]
  · rw [getElem!_neg a i h, getElem!_neg (pack a) i (by simpa [pack] using h)]
    rfl

private theorem prev_get (a : Rows) (i : Nat) : (prev (rev a) i).getD 0 = bits a[i]! := by
  rw [prev_eq]
  by_cases h : i < a.size
  · simp [h]
  · rw [getElem!_neg a i h, Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

private theorem rev_push (a : Rows) (xs : List VReg) :
    rev (a.push xs) = bits xs :: rev a := by simp [rev, pack]

def forward (nb : Nat) (preds : Array (List Nat)) (defs : List Nat) : Option (List Nat) := do
  let (ins, _) ← (List.range nb).foldlM
    (init := (([] : List Nat), ([] : List Nat))) fun (ins, outs) i => do
      let incoming ← match preds[i]! with
        | [] => some 0
        | p :: ps => do
          let first ← prev outs p
          ps.foldlM (init := first) fun shared q => do
            let other ← prev outs q
            return shared &&& other
      return (incoming :: ins, (defs[i]! ||| incoming) :: outs)
  return ins.reverse

private theorem forward_eq (nb : Nat) (preds : Array (List Nat)) (defs : Rows) :
    forward nb preds (pack defs) = (domForward? nb preds defs).map pack := by
  have aux (outs : Rows) (ps : List Nat) (first : List VReg) :
      ps.foldlM (fun s q => do let o ← prev (rev outs) q; return s &&& o) (bits first) =
      (ps.foldlM (fun (s : List VReg) q => do let o ← outs[q]?; return List.filter (List.contains o) s) first).map bits := by
    apply foldM_map
    intro xs q
    rw [prev_eq]
    cases outs[q]? with
    | none => rfl
    | some ys => exact congrArg some (bits_filter xs ys).symm
  unfold forward domForward?
  let run := (List.range nb).foldlM (m := Option)
    (init := ((#[] : Rows), (#[] : Rows))) fun (ins, outs) i => do
      let incoming ← match preds[i]! with
        | [] => some []
        | p :: ps => do
          let first ← outs[p]?
          ps.foldlM (init := first) fun shared q => do
            let other ← outs[q]?
            return shared.filter other.contains
      return (ins.push incoming, outs.push (defs[i]! ++ incoming))
  refine Eq.trans (b := (do let (ins, _) ← run.map pair; return ins.reverse)) ?_ ?_
  · congr 1
    unfold run
    refine foldM_map pair _ _ ?_ (List.range nb) (#[], #[])
    rintro ⟨ins,outs⟩ i
    simp only [pair, pack_get]
    cases preds[i]! with
    | nil => simp [pair, rev_push, bits_append, bits]
    | cons p ps =>
      simp only [prev_eq (a := outs) (i := p)]
      cases outs[p]? with
      | none => rfl
      | some first =>
        specialize aux outs ps first
        simp at aux ⊢
        rw [aux]
        generalize List.foldlM (m := Option) _ first ps = res
        cases res <;> simp [pair, rev_push, bits_append]
  · change ((run.map pair).bind _) = (run.bind _).map pack
    cases run <;> simp [pair, rev]

private def sweep (nb : Nat) (preds : Array (List Nat)) (defs old : List Nat) :=
  let (ins, outs) := (List.range nb).foldl (init := (([] : List Nat), ([] : List Nat)))
    fun (ins, outs) i =>
      if i == 0 then (0 :: ins, defs[0]! :: outs)
      else match preds[i]! with
      | [] => (0 :: ins, defs[i]! :: outs)
      | p :: ps =>
        let read (q : Nat) := if q < i then (prev outs q).getD 0 else old[q]!
        let shared := ps.foldl (fun acc q => acc &&& read q) (read p)
        (shared :: ins, (defs[i]! ||| shared) :: outs)
  (ins.reverse, outs.reverse)

private def solve (nb : Nat) (preds : Array (List Nat)) (defs : List Nat) :
    Nat → List Nat → List Nat → List Nat
  | 0, ins, _ => ins
  | k+1, _, old =>
    let (ins, outs) := sweep nb preds defs old
    if outs == old then ins else solve nb preds defs k ins outs

/-- The reference compares lists, including order and multiplicity. Earlier
    set convergence is safe because one more sweep from the same output
    sets reproduces both input and output sets. -/
private theorem solve_step (n : Nat) (ps : Array (List Nat)) (ds : List Nat)
    (fuel : Nat) (ins old a b : List Nat) (e : sweep n ps ds old = (a,b)) :
    solve n ps ds (fuel+1) ins old = solve n ps ds fuel a b := by
  rw [solve, e]
  by_cases h : b = old
  · subst b
    cases fuel <;> simp [solve, e]
  · simp [h]

private theorem solve_eq (n : Nat) (ps : Array (List Nat)) (ds : Rows)
    (fuel : Nat) (ins old : Rows) :
    solve n ps (pack ds) fuel (pack ins) (pack old) =
      pack (domFixLoop n ps ds fuel ins old) := by
  induction fuel generalizing ins old with
  | zero => rfl
  | succ k ih =>
    rw [domFixLoop]
    generalize he : List.foldl (α := Rows × Rows) _ _ (List.range n) = z
    obtain ⟨a,b⟩ := z
    have e : sweep n ps (pack ds) (pack old) = (pack a, pack b) := by
      unfold sweep
      have tr := congrArg pair he
      generalize hw : List.foldl _ (([] : List Nat), ([] : List Nat)) (List.range n) = w
      have eq : w = pair (a,b) := by
        rw [← hw, ← tr]
        refine fold_map pair _ _ ?_ (List.range n) (#[], #[])
        rintro ⟨xs,ys⟩ i
        simp only [pair, pack_get, prev_get]
        split
        · simp [rev_push, bits]
        · cases ps[i]! with
          | nil => simp [rev_push, bits]
          | cons p qs =>
            let read := fun q => if q < i then ys[q]! else old[q]!
            have meet (zs : List VReg) :
                qs.foldl (fun s q => s &&& bits (read q)) (bits zs) =
                bits (qs.foldl (fun s q => s.filter (read q).contains) zs) := by
              apply fold_map
              intro rs q
              simp only [bits_filter, read, apply_ite bits]
            simp only [rev_push, bits_append, ← apply_ite bits]
            exact Prod.ext
              (congrArg (· :: rev xs) (meet (read p)))
              (congrArg (fun t => (bits ds[i]! ||| t) :: rev ys) (meet (read p)))
      rw [eq]
      simp [pair, rev]
    by_cases same : b = old
    · subst b
      simp only [solve, e, beq_self_eq_true, ↓reduceIte]
    · rw [solve_step _ _ _ _ _ _ _ _ e, ih]
      simp [same]

private def gather (f : SinterFunc) (ss : Array (List SinterSlot)) (t : Tables) :=
  (List.range f.blocks.size).foldlM (init := (0, ([] : List Nat))) fun (seen, revs) i => do
    let b := f.blocks[i]!
    let (here, dests) ← locals t b ss[i]!
    if has seen b.tokParam || has here b.tokParam then none else
    let next ← unique dests (insert seen b.tokParam)
    let out ← tokens ss[i]! next
    return (out, here :: revs)

private def initial (n : Nat) (defs : List Nat) (all : Nat) :=
  (List.range n).map fun i => if i == 0 then defs[0]! else all

/-- A single list edit in kernel reduction, without asking for the size
    or looking up a row before editing it. Native code uses the original
    in-place array update. -/
private def nth {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : α :=
  (xs.toList.drop i).headD default

private theorem nth_eq {α : Type} [Inhabited α] (xs : Array α) (i : Nat) :
    nth xs i = xs[i]! := by
  simp [nth, List.headD_eq_head?_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

private def pushPred (xs : Array (List Nat)) (i b : Nat) : Array (List Nat) :=
  ⟨xs.toList.modify i (b :: ·)⟩

private def predecessors (fn : SinterFunc) (nb : Nat) (bSlices : Array (List SinterSlot)) : Array (List Nat) :=
  (List.range nb).foldl (init := Array.replicate nb []) fun preds bi =>
    match (nth bSlices bi).getLast? with
    | some (.br tgt _ _ _) =>
      if tgt.toNat < nb then
        pushPred preds tgt.toNat bi
      else preds
    | some (.brCond _ tb _ _ fb _ _ _) =>
      let p1 := if tb.toNat < nb then pushPred preds tb.toNat bi else preds
      if fb.toNat < nb && fb != tb then
        pushPred p1 fb.toNat bi
      else p1
    | some (.brTable _ off n d _) =>
      (fn.tableEdges off n d).foldl (init := preds) fun p i =>
        if i < nb && (nth p i).head? != some bi then pushPred p i bi else p
    | _ => preds

private theorem pushPred_eq (xs : Array (List Nat)) (i b : Nat) :
    pushPred xs i b = xs.set! i (b :: xs[i]!) := by
  apply Array.ext'
  apply List.ext_getElem?
  intro j
  simp only [pushPred, Array.toList_set!, List.getElem?_modify, List.getElem?_set]
  by_cases h : i = j
  · subst j
    by_cases hi : i < xs.size
    · simp [hi]
    · simp [hi, Array.getElem?_eq_none (Nat.le_of_not_gt hi)]
  · simp [h]

private theorem predecessors_eq : @predecessors = @blockPredsFromSlices := by
  funext f n ss
  simp only [predecessors, blockPredsFromSlices, pushPred_eq, nth_eq]
  rfl

private def dom (f : SinterFunc) (ss : Array (List SinterSlot)) (t : Tables) :=
  let n := f.blocks.size
  if n == 0 || ss.size != n then none else
  match gather f ss t with
  | none => none
  | some (all, revs) =>
    let defs := revs.reverse
    let ps := blockPredsFromSlices f n ss
    match forward n ps defs with
    | some ins => some ins
    | none => some (solve n ps defs n (List.replicate n 0) (initial n defs all))

private theorem initial_eq (n : Nat) (ds : Rows) (xs : List VReg) :
    initial n (pack ds) (bits xs) = pack ((List.range n).foldl (init := Array.empty) fun a i =>
      a.push (if i == 0 then ds[0]! else xs)) := by
  have aux (is : List Nat) (a : Rows) :
      pack (is.foldl (fun acc i => acc.push (if i == 0 then ds[0]! else xs)) a) =
        pack a ++ is.map (fun i => if i == 0 then bits ds[0]! else bits xs) := by
    induction is generalizing a with
    | nil => simp
    | cons i is ih =>
      rw [List.foldl_cons, ih]
      simp [pack, apply_ite bits]
  rw [aux, show pack Array.empty = [] from rfl, List.nil_append]
  simp only [initial, pack_get]

private def gathered (p : List VReg × List (List VReg)) := (bits p.1, p.2.map bits)

private theorem dom_eq (f : SinterFunc) (ss : Array (List SinterSlot)) :
    dom f ss (tables f) = (computeDomDefsFromSlices f ss).map pack := by
  unfold dom computeDomDefsFromSlices
  dsimp only
  split
  · rfl
  generalize h : List.foldlM (m := Option) (s := List VReg × List (List VReg)) _ _ (List.range f.blocks.size) = z
  have eq : gather f ss (tables f) = z.map gathered := by
    unfold gather
    rw [← h]
    refine foldM_map gathered _ _ ?_ _ ([],[])
    rintro ⟨xs,rs⟩ i
    simp only [gathered, locals_eq]
    cases blockLocalNonTokDefsSlice f f.blocks[i]! ss[i]! with
    | none => rfl
    | some ds =>
      simp only [Option.map_some, bind, Option.bind, has_bits, insert_bits, unique_eq]
      split
      · rfl
      · cases addUniqueRegs ds (f.blocks[i]!.tokParam :: xs) with
        | none => rfl
        | some ys =>
          simp only [Option.map_some, bind, Option.bind, tokens_eq]
          cases addBlockTokAndGuardDefsSlice ss[i]! ys <;> rfl
  rw [eq]
  cases z with
  | none => rfl
  | some p =>
    obtain ⟨xs,rs⟩ := p
    have e : (rs.map bits).reverse = pack rs.reverse.toArray := by simp [pack]
    have empty (n : Nat) : List.replicate n 0 = pack (Array.replicate n []) := by simp [pack, bits]
    simp only [Option.map_some, gathered, e, forward_eq, initial_eq, empty, solve_eq]
    cases domForward? f.blocks.size (blockPredsFromSlices f f.blocks.size ss) rs.reverse.toArray <;> rfl

def checkSlicesAt (mods : Nat → Option SinterFunc) (f : SinterFunc) (sizeOk : Bool)
    (bodies : Option (Array (List SinterSlot))) : Bool :=
  f.blocks.size > 0 &&
  f.regTypes.size == f.numRegs.toNat &&
  (f.opExt.isEmpty || f.opExt.size == f.numOps.toNat) &&
  sizeOk &&
  match bodies with
  | none => false
  | some ss =>
    let t := nativeTables f
    checkObserveBoundedSlices f ss && Liveness.valid f ss &&
    match dom f ss t with
    | none => false
    | some ins =>
      (List.range f.blocks.size).all fun i =>
        block mods f t i f.blocks[i]! ss[i]! ins[i]!

/-- The list view keeps the concrete runtime-prefix reductions small. -/
def checkSlices (mods : List SinterFunc) := checkSlicesAt (lookupList mods)

theorem checkSlices_eq (mods : Array SinterFunc) (f : SinterFunc)
    (bs : Option (Array (List SinterSlot))) :
    checkSlices mods.toList f (f.opsSlab.size == 16 * f.numOps.toNat) bs = checkFuncSlices mods f bs := by
  cases bs with
  | none => rfl
  | some ss =>
    simp only [checkSlices, checkSlicesAt, checkFuncSlices, ← tables_eq, dom_eq]
    cases computeDomDefsFromSlices f ss <;> simp only [Option.map_some, Option.map_none, pack_get, block_eq]

def check (mods : List SinterFunc) (f : SinterFunc) :=
  checkSlices mods f true (slices f f.decodeAllSlots)

theorem check_eq (mods : Array SinterFunc) : check mods.toList = checkFuncWf mods := by
  funext f
  rw [check, slices_eq, checkFuncWf, SinterFunc.blockSlices, ← checkSlices_eq]
  cases h : f.decodeAllSlots with
  | none =>
    have e : f.slicesFrom none = none := by unfold SinterFunc.slicesFrom; split <;> rfl
    simp [e, checkSlices, checkSlicesAt]
  | some xs =>
    have size : f.opsSlab.size = 16 * f.numOps.toNat :=
      SinterFunc.decoded_length _ _ _ (f.decode_spec.symm.trans h)
    rw [size, beq_self_eq_true]

/-- The backend replay path already supplies decoded slices. -/
def replay (mods : Array SinterFunc) (f : SinterFunc) :=
  checkSlicesAt (fun i => mods[i]?) f (f.opsSlab.size == 16 * f.numOps.toNat)

private theorem lookup_eq (mods : Array SinterFunc) :
    (fun i : Nat => mods[i]?) = (lookupList mods.toList) := by
  funext i
  simp [lookupList]

def checkArray (mods : Array SinterFunc) (f : SinterFunc) :=
  checkSlicesAt (fun i => mods[i]?) f true (slices f f.decodeAllSlots)

theorem checkArray_eq (mods : Array SinterFunc) : checkArray mods = checkFuncWf mods := by
  rw [← check_eq]
  funext f
  rw [checkArray,lookup_eq]
  rfl

theorem checkFuncSlices_eq_replay : @checkFuncSlices = @replay := by
  funext mods f bs
  rw [replay,lookup_eq]
  exact (checkSlices_eq mods f bs).symm

end WfFast

def checkModuleWfFast (m : SinterModule) : Bool :=
  m.entryFunc.toNat < m.funcs.size && m.funcs.toList.all (WfFast.checkArray m.funcs)

theorem checkModuleWf_eq_fast : @checkModuleWf = @checkModuleWfFast := by
  funext m
  rw [checkModuleWfFast, WfFast.checkArray_eq]
  rfl

end Sinter.Ir
