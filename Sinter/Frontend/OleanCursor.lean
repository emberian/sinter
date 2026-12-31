/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanGraph
import Sinter.Frontend.LeanExpr

/-! A directory of borrowed compacted objects. Hashes from disk only route
lookups. Check the complete Name and then ConstantVal.name before use.
Separate files may use exactly the same persistent addresses. -/
set_option autoImplicit false
namespace Sinter.Frontend.OleanPlugin

namespace Cursor

abbrev Result := Except OleanDecodeError
abbrev Constant := DecodedConstant
abbrev Val := DecodedConstVal
abbrev Cache := DecodeCache
private def emptyCache : Cache :=
  DecodeCache.mk (Memo.hashed {}) (Memo.hashed {})
    (Memo.hashed {}) (Memo.hashed {}) []

private def takeRefs (m : Cache) : List ConePrune.Plan × Cache :=
  (DecodeCache.refs m, DecodeCache.mk (DecodeCache.names m)
    (DecodeCache.levels m) (DecodeCache.exprs m) (DecodeCache.strs m) [])

structure View where
  pub : OleanRegion
  more : List OleanRegion
  root : UInt64
  fuel : Nat

def view (bin : ByteArray) (siblings : Array ByteArray := #[]) : Result View := do
  let some hdr := parseOleanV4Header bin | throw .invalidHeader
  if bin.size < 96 + hdr.payloadBytes.toNat then
    throw (.truncatedPayload (96 + hdr.payloadBytes.toNat) bin.size)
  if siblings.size > 2 then throw .invalidHeader
  let mut prev := [hdr]
  let mut more := []
  let mut root := hdr.rootObjectPtr
  let mut total := bin.size
  for b in siblings do
    let h ← companionHeader b prev
    more := ({ bin := b, hdr := h } : OleanRegion) :: more
    prev := h :: prev
    root := h.rootObjectPtr
    total := total + b.size
  if total ≥ 2^32 then throw .invalidHeader
  return ⟨⟨bin,hdr,directByte,[]⟩,more,root,total / 8⟩

/-- Offsets refer to one physical part. Even when a sibling reuses a root
or a subexpression, the object may never straddle two parts. -/
@[inline] def View.backing (v : View) (p : UInt64) : OleanRegion :=
  -- A miss falls back to pub. Its own bounds test then rejects the
  -- pointer. Never accept an offset on the basis of routing alone.
  match v.more with
  | [] => v.pub
  | more => (more.find? fun r => checkCompactPtr r.hdr p).getD v.pub

structure Ctor extends OleanRegion.CompactCtor where
  region : OleanRegion

def View.readCtor (v : View) (p : UInt64) (what : String) : Result Ctor := do
  let r := v.backing p
  return ⟨← r.readCtor p what, r⟩

@[inline] def View.ctorObjPtr (_ : View) (c : Ctor) (i : Nat) :=
  c.region.ctorObjPtr c.toCompactCtor i
@[inline] def View.ctorScalarByte (_ : View) (c : Ctor) (i : Nat) :=
  c.region.ctorScalarByte c.toCompactCtor i
def View.readNat (v : View) (p : UInt64) : Result Nat := do
  if p &&& 1 == 1 then return (p >>> 1).toNat
  (v.backing p).readNat p
def View.readArray (v : View) (p : UInt64) : Result (List UInt64) := do
  (v.backing p).readArray p

/-- The directory iterates checked slices directly, without allocating
a list of pointers for either of the two parallel arrays. -/
structure Slice where
  r : OleanRegion
  start : Nat
  count : Nat
  limit : start + 8*count ≤ r.regionEnd

-- Inline the physical byte reads on the directory hot path. A caller
-- provides one proof for the complete word instead of eight branches.
theorem index_safe (i d : Nat) : (i.toUSize + d.toUSize).toNat ≤ i+d := by
  rw [USize.toNat_add]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add (by simp [Nat.mod_le]) (by simp [Nat.mod_le]))

theorem index_exact {i d : Nat} (h : i+d < 2^32) :
    (i.toUSize + d.toUSize).toNat = i+d := by
  have hs : i+d < USize.size := Nat.lt_of_lt_of_le h USize.le_size
  change i+d < 2^System.Platform.numBits at hs
  simp only [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show i < 2^System.Platform.numBits by omega),
    Nat.mod_eq_of_lt (show d < 2^System.Platform.numBits by omega), Nat.mod_eq_of_lt hs]

@[inline] private def octet (b : ByteArray) (i d : Nat) (h : i+d < b.size) :=
  (b.uget (i.toUSize + d.toUSize) (Nat.lt_of_le_of_lt (index_safe i d) h)).toUInt64

@[inline] private def le64 (b : ByteArray) (i : Nat) (h : i+8 ≤ b.size) : UInt64 :=
  octet b i 0 (by omega) ||| (octet b i 1 (by omega) <<< 8) |||
    (octet b i 2 (by omega) <<< 16) ||| (octet b i 3 (by omega) <<< 24) |||
    (octet b i 4 (by omega) <<< 32) ||| (octet b i 5 (by omega) <<< 40) |||
    (octet b i 6 (by omega) <<< 48) ||| (octet b i 7 (by omega) <<< 56)

@[inline] def Slice.word (a : Slice) (i : Nat) (hi : i < a.count) :=
  le64 a.r.bin (a.start + 8*i) (by have := a.limit; have := a.r.regionEnd_le_size; omega)

theorem word_bounds (a : Slice) (i j : Nat) (hi : i < a.count) (hj : j < 8) :
    a.start + 8*i + j < a.r.regionEnd ∧ a.start + 8*i + j < a.r.bin.size := by
  have := a.limit
  have := a.r.regionEnd_le_size
  omega

def slice (v : View) (p : UInt64) : Result Slice := do
  let r := v.backing p
  let (off,hdr) ← r.readObjHdr p
  if hdr.tag != 246 then throw (.unexpectedTag off hdr.tag "Array")
  have := r.objectEnd_le_size off
  have : r.objectEnd off ≤ r.regionEnd := by
    unfold OleanRegion.objectEnd
    split
    · exact Nat.le_refl _
    next h => simp [OleanRegion.regionEnd,h]; exact Nat.min_le_left _ _
  if h : off + 24 ≤ r.objectEnd off then
    let n := (r.rdU64LeSafe (off+8) (by omega)).toNat
    let cap := r.rdU64LeSafe (off+16) (by omega)
    if h' : n ≤ cap.toNat ∧ off + 24 + 8*n ≤ r.objectEnd off then
      return ⟨r,off+24,n,by omega⟩
  throw (.invalidArray off)

/-- Fast directory loads. The local window excludes the root word, file
trailer and any alignment padding outside the declared compacted payload. -/
@[inline] def offset (r : OleanRegion) (p : UInt64) (n : Nat) : Option Nat :=
  let i := p.toNat - r.hdr.baseAddr.toNat
  if i % 8 = 0 ∧ 104 ≤ i ∧ i + n ≤ r.regionEnd then some i else none

theorem offset_bounds {r : OleanRegion} {p : UInt64} {n i : Nat}
    (h : offset r p n = some i) :
    i % 8 = 0 ∧ 104 ≤ i ∧ i + n ≤ r.regionEnd ∧ i + n ≤ r.bin.size := by
  simp only [offset] at h
  split at h
  next ok =>
    cases h
    exact ⟨ok.1,ok.2.1,ok.2.2,Nat.le_trans ok.2.2 r.regionEnd_le_size⟩
  next => contradiction

/-- A successful constructor read fences all its pointer slots and its
scalar tail within the owning payload. No header validity hypothesis is
needed, even for an adversarial offset and byte string. -/
theorem ctor_extent {r : OleanRegion} {p : UInt64} {kind : String}
    {c : OleanRegion.CompactCtor} (h : r.readCtor p kind = .ok c) :
    c.off + 8 + 8*c.hdr.other.toNat + c.scalarLen ≤ r.objectEnd c.off ∧
    r.objectEnd c.off ≤ r.bin.size := by
  refine ⟨?_,r.objectEnd_le_size _⟩
  cases e : r.readObjHdr p with
  | error err => simp [OleanRegion.readCtor,e,bind,Except.bind] at h
  | ok pair =>
    obtain ⟨i,hdr⟩ := pair
    simp only [OleanRegion.readCtor,e,bind,Except.bind] at h
    split at h
    · contradiction
    · split at h
      · split at h
        · injection h with w
          subst c
          dsimp
          omega
        · contradiction
      · contradiction

theorem ctor_field_bounds {r : OleanRegion} {p : UInt64} {kind : String}
    {c : OleanRegion.CompactCtor} (h : r.readCtor p kind = .ok c)
    {i j : Nat} (hi : i < c.hdr.other.toNat) (hj : j < 8) :
    c.off + 8 + 8*i + j < r.objectEnd c.off ∧ c.off + 8 + 8*i + j < r.bin.size := by
  have := ctor_extent h
  omega

theorem ctor_scalar_bounds {r : OleanRegion} {p : UInt64} {kind : String}
    {c : OleanRegion.CompactCtor} (h : r.readCtor p kind = .ok c)
    {i : Nat} (hi : i < c.scalarLen) :
    c.off + 8 + 8*c.hdr.other.toNat + i < r.objectEnd c.off ∧
    c.off + 8 + 8*c.hdr.other.toNat + i < r.bin.size := by
  have := ctor_extent h
  omega

/-- Computational objects agree with the original decoder, including
all failures, the value DAG, accumulated references and updated memo. -/
theorem pullCursorConstant_eq {r : OleanRegion} {p : UInt64} {c : OleanRegion.CompactCtor}
    (read : r.readCtor p "ConstantInfo" = .ok c) (computational : c.hdr.tag ≠ 2)
    (fuel : Nat) (m : Cache) :
    pullCursorConstant r fuel p m =
      OleanM.run (decodeConstantInfo r fuel p) m := by
  simp [pullCursorConstant, read, computational, bind, Except.bind]

/-! Companion objects can point into any preceding part. The graph reader
stores physical offsets in one ByteArray, so its pointer walking code
cannot be used for these split inputs. Each constructor below carries the
actual backing region. Use the full aligned address as a per-view memo key. -/
private structure SplitCache where
  names : Std.HashMap UInt64 KName := {}
  levels : Std.HashMap UInt64 KLevel := {}
  exprs : Std.HashMap UInt64 ConePrune.Expr := {}
  strs : Std.HashMap UInt64 String := {}
  refs : List ConePrune.Plan := []

private abbrev Read := StateT SplitCache Result
private abbrev Path := Std.HashMap UInt64 Unit
private def decodeStringCached (r : View) (p : UInt64) : Read String := do
  if let some s := (← get).strs[p]? then return s
  let a := r.backing p
  let s ← a.readString p
  modify fun m => {m with strs := m.strs.insert p s}
  return s

private def decodeName (r : View) : Nat → Path → UInt64 → Read KName
  | 0, _, p => throw (.fuelExhausted p.toNat)
  | fuel + 1, visiting, p => do
    if (p &&& 1) == 1 then
      let v := (p >>> 1).toNat
      if v == 0 then return .anonymous
      else throw (.unexpectedScalar v "Name")
    if let some result := (← get).names[p]? then return result
    let c ← r.readCtor p "Name"
    let key := p
    if visiting.contains key then
      throw (.cyclicPointer p)
    let vis' := visiting.insert key ()
    let nm ←
      if c.hdr.tag == 0 then
        if c.hdr.other == 0 then pure KName.anonymous
        else throw (.badCtorArity c.off c.hdr.other.toNat 0 "Name.anonymous")
      else if c.hdr.tag == 1 then
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Name.str")
        let p0 ← r.ctorObjPtr c 0
        let p1 ← r.ctorObjPtr c 1
        let pre ← decodeName r fuel vis' p0
        let s   ← decodeStringCached r p1
        pure (.str pre s)
      else if c.hdr.tag == 2 then
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Name.num")
        let p0 ← r.ctorObjPtr c 0
        let p1 ← r.ctorObjPtr c 1
        let pre ← decodeName r fuel vis' p0
        let n   ← r.readNat p1
        pure (.num pre n)
      else
        throw (.unexpectedTag c.off c.hdr.tag "Name")
    modify fun cache => { cache with names := cache.names.insert key nm }
    return nm

private def decodeLevel (r : View) : Nat → Path → UInt64 → Read KLevel
  | 0, _, p => throw (.fuelExhausted p.toNat)
  | fuel + 1, visiting, p => do
    if (p &&& 1) == 1 then
      let v := (p >>> 1).toNat
      if v == 0 then return .zero
      else throw (.unexpectedScalar v "Level")
    if let some result := (← get).levels[p]? then return result
    let c ← r.readCtor p "Level"
    let key := p
    if visiting.contains key then
      throw (.cyclicPointer p)
    let vis' := visiting.insert key ()
    let lvl ←
      if c.hdr.tag == 0 then
        if c.hdr.other == 0 then pure KLevel.zero
        else throw (.badCtorArity c.off c.hdr.other.toNat 0 "Level.zero")
      else if c.hdr.tag == 1 then
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Level.succ")
        pure (.succ (← decodeLevel r fuel vis' (← r.ctorObjPtr c 0)))
      else if c.hdr.tag == 2 then
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Level.max")
        let a ← decodeLevel r fuel vis' (← r.ctorObjPtr c 0)
        let b ← decodeLevel r fuel vis' (← r.ctorObjPtr c 1)
        pure (.max a b)
      else if c.hdr.tag == 3 then
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Level.imax")
        let a ← decodeLevel r fuel vis' (← r.ctorObjPtr c 0)
        let b ← decodeLevel r fuel vis' (← r.ctorObjPtr c 1)
        pure (.imax a b)
      else if c.hdr.tag == 4 then
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Level.param")
        pure (.param (← decodeName r fuel {} (← r.ctorObjPtr c 0)))
      else if c.hdr.tag == 5 then
        throw (.unsupportedMVar c.off)
      else
        throw (.unexpectedTag c.off c.hdr.tag "Level")
    modify fun cache => { cache with levels := cache.levels.insert key lvl }
    return lvl

private def decodeList {α : Type} (r : View) (elemFn : UInt64 → Read α) :
    Nat → Path → UInt64 → List α → Read (List α)
  | 0, _, p, _ => throw (.fuelExhausted p.toNat)
  | fuel + 1, visiting, p, revAcc => do
    if (p &&& 1) == 1 then
      let v := (p >>> 1).toNat
      if v == 0 then return revAcc.reverse
      else throw (.unexpectedScalar v "List")
    let c ← r.readCtor p "List"
    let key := p
    if visiting.contains key then
      throw (.cyclicPointer p)
    let vis' := visiting.insert key ()
    if c.hdr.tag == 0 then
      if c.hdr.other == 0 then return revAcc.reverse
      else throw (.badCtorArity c.off c.hdr.other.toNat 0 "List.nil")
    else if c.hdr.tag == 1 then
      if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "List.cons")
      let hd ← elemFn (← r.ctorObjPtr c 0)
      decodeList r elemFn fuel vis' (← r.ctorObjPtr c 1) (hd :: revAcc)
    else
      throw (.unexpectedTag c.off c.hdr.tag "List")

private def decodeLiteral (r : View) (p : UInt64) : Read KLit := do
  let c ← r.readCtor p "Literal"
  if c.hdr.tag == 0 then
    if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Literal.natVal")
    return .natVal (← r.readNat (← r.ctorObjPtr c 0))
  else if c.hdr.tag == 1 then
    if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Literal.strVal")
    return .strVal (← decodeStringCached r (← r.ctorObjPtr c 0))
  else
    throw (.unexpectedTag c.off c.hdr.tag "Literal")

private def decodeNode (r : View) (maxFuel : Nat) : Nat → Path → UInt64 → Read ConePrune.Expr
  | 0, _, p => throw (.fuelExhausted p.toNat)
  | fuel + 1, visiting, p => do
    if let some result := (← get).exprs[p]? then return result
    let c ← r.readCtor p "Expr"
    let key := p
    if visiting.contains key then
      throw (.cyclicPointer p)
    let vis' := visiting.insert key ()
    let expr ←
      match c.hdr.tag with
      | 0 =>
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Expr.bvar")
        pure (ConePrune.atom (.bvar (← r.readNat (← r.ctorObjPtr c 0))))
      | 1 =>
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Expr.fvar")
        pure (ConePrune.atom (.fvar (← decodeName r maxFuel {} (← r.ctorObjPtr c 0))))
      | 2 =>
        throw (.unsupportedMVar c.off)
      | 3 =>
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Expr.sort")
        pure (ConePrune.atom (.sort (← decodeLevel r maxFuel {} (← r.ctorObjPtr c 0))))
      | 4 =>
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Expr.const")
        let nm ← decodeName r maxFuel {} (← r.ctorObjPtr c 0)
        let us ← decodeList r (decodeLevel r maxFuel {}) maxFuel {} (← r.ctorObjPtr c 1) []
        pure (ConePrune.atom (.const nm us))
      | 5 =>
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Expr.app")
        let fn  ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 0)
        let arg ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 1)
        pure (ConePrune.app p fn arg)
      | 6 =>
        if c.hdr.other != 3 then throw (.badCtorArity c.off c.hdr.other.toNat 3 "Expr.lam")
        let nm ← decodeName r maxFuel {} (← r.ctorObjPtr c 0)
        let ty ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 1)
        let bd ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 2)
        pure (ConePrune.binder p (.lam nm) ty bd)
      | 7 =>
        if c.hdr.other != 3 then throw (.badCtorArity c.off c.hdr.other.toNat 3 "Expr.forallE")
        let nm ← decodeName r maxFuel {} (← r.ctorObjPtr c 0)
        let ty ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 1)
        let bd ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 2)
        pure (ConePrune.binder p (.forallE nm) ty bd)
      | 8 =>
        if c.hdr.other != 4 then throw (.badCtorArity c.off c.hdr.other.toNat 4 "Expr.letE")
        let nm ← decodeName r maxFuel {} (← r.ctorObjPtr c 0)
        let ty ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 1)
        let vl ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 2)
        let bd ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 3)
        pure (ConePrune.binding p nm ty vl bd)
      | 9 =>
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Expr.lit")
        pure (ConePrune.atom (.lit (← decodeLiteral r (← r.ctorObjPtr c 0))))
      | 10 =>
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Expr.mdata")
        decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 1)
      | 11 =>
        if c.hdr.other != 3 then throw (.badCtorArity c.off c.hdr.other.toNat 3 "Expr.proj")
        let snm ← decodeName r maxFuel {} (← r.ctorObjPtr c 0)
        let idx ← r.readNat (← r.ctorObjPtr c 1)
        let se  ← decodeNode r maxFuel fuel vis' (← r.ctorObjPtr c 2)
        pure (ConePrune.projection p snm idx se)
      | otherTag => throw (.unexpectedTag c.off otherTag "Expr")
    modify fun cache => { cache with exprs := cache.exprs.insert key expr }
    return expr

private def decodeExpr (r : View) (maxFuel fuel : Nat) (path : Path) (p : UInt64) : Read KExpr := do
  let e ← decodeNode r maxFuel fuel path p
  modify fun cache => {cache with refs := e.deps :: cache.refs}
  return e.term

private def decodeConstantVal (r : View) (maxFuel : Nat) (p : UInt64) : Read Val := do
  let c ← r.readCtor p "ConstantVal"
  if c.hdr.tag != 0 then throw (.unexpectedTag c.off c.hdr.tag "ConstantVal")
  if c.hdr.other != 3 then throw (.badCtorArity c.off c.hdr.other.toNat 3 "ConstantVal")
  let nm  ← decodeName r maxFuel {} (← r.ctorObjPtr c 0)
  let lps ← decodeList r (decodeName r maxFuel {}) maxFuel {} (← r.ctorObjPtr c 1) []
  let ty  ← decodeExpr r maxFuel maxFuel {} (← r.ctorObjPtr c 2)
  return DecodedConstVal.mk nm lps ty

private def decodeRecRule (r : View) (maxFuel : Nat) (p : UInt64) : Read KRecRule := do
  let c ← r.readCtor p "RecursorRule"
  if c.hdr.tag != 0 then throw (.unexpectedTag c.off c.hdr.tag "RecursorRule")
  if c.hdr.other != 3 then throw (.badCtorArity c.off c.hdr.other.toNat 3 "RecursorRule")
  let ctorNm ← decodeName r maxFuel {} (← r.ctorObjPtr c 0)
  let nf     ← r.readNat (← r.ctorObjPtr c 1)
  let rhs    ← decodeExpr r maxFuel maxFuel {} (← r.ctorObjPtr c 2)
  return { ctor := ctorNm, nfields := nf, rhs }

private def decodeSplitInfo (r : View) (maxFuel : Nat) (p : UInt64) (proofBody : Bool)
    : Read Constant := do
  let ci ← r.readCtor p "ConstantInfo"
  if ci.hdr.other != 1 then throw (.badCtorArity ci.off ci.hdr.other.toNat 1 "ConstantInfo")
  let valPtr ← r.ctorObjPtr ci 0
  match ci.hdr.tag with
  | 0 =>
    let v ← r.readCtor valPtr "AxiomVal"
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "AxiomVal")
    if v.hdr.other != 1 then throw (.badCtorArity v.off v.hdr.other.toNat 1 "AxiomVal")
    let cv ← decodeConstantVal r maxFuel (← r.ctorObjPtr v 0)
    return DecodedConstant.axiomInfo cv
  | 1 =>
    let v ← r.readCtor valPtr "DefinitionVal"
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "DefinitionVal")
    if v.hdr.other != 4 then throw (.badCtorArity v.off v.hdr.other.toNat 4 "DefinitionVal")
    let cv  ← decodeConstantVal r maxFuel (← r.ctorObjPtr v 0)
    let val ← decodeExpr r maxFuel maxFuel {} (← r.ctorObjPtr v 1)
    let safety ← r.ctorScalarByte v 0
    if safety > 2 then throw (.unexpectedTag v.off safety "DefinitionSafety")
    return DecodedConstant.defnInfo cv val safety
  | 2 =>
    let v ← r.readCtor valPtr "TheoremVal"
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "TheoremVal")
    if v.hdr.other != 3 then throw (.badCtorArity v.off v.hdr.other.toNat 3 "TheoremVal")
    let cv  ← decodeConstantVal r maxFuel (← r.ctorObjPtr v 0)
    if proofBody then
      return .thmInfo cv (← decodeExpr r maxFuel maxFuel {} (← r.ctorObjPtr v 1))
    return .thmSignature cv
  | 3 =>
    let v ← r.readCtor valPtr "OpaqueVal"
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "OpaqueVal")
    if v.hdr.other != 3 then throw (.badCtorArity v.off v.hdr.other.toNat 3 "OpaqueVal")
    let cv  ← decodeConstantVal r maxFuel (← r.ctorObjPtr v 0)
    let val ← decodeExpr r maxFuel maxFuel {} (← r.ctorObjPtr v 1)
    return DecodedConstant.opaqueInfo cv val
  | 4 =>
    let v ← r.readCtor valPtr "QuotVal"
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "QuotVal")
    if v.hdr.other != 1 then throw (.badCtorArity v.off v.hdr.other.toNat 1 "QuotVal")
    let cv ← decodeConstantVal r maxFuel (← r.ctorObjPtr v 0)
    let b  ← r.ctorScalarByte v 0
    let qk ← match b with
      | 0 => pure KQuotKind.type
      | 1 => pure KQuotKind.ctor
      | 2 => pure KQuotKind.lift
      | 3 => pure KQuotKind.ind
      | other => throw (.unexpectedTag v.off other "QuotKind")
    return DecodedConstant.quotInfo cv qk
  | 5 =>
    let v ← r.readCtor valPtr "InductiveVal"
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "InductiveVal")
    if v.hdr.other != 6 then throw (.badCtorArity v.off v.hdr.other.toNat 6 "InductiveVal")
    if v.scalarLen < 3 then throw (.badScalarSize v.off v.scalarLen 3 "InductiveVal")
    let cv     ← decodeConstantVal r maxFuel (← r.ctorObjPtr v 0)
    let nPar   ← r.readNat (← r.ctorObjPtr v 1)
    let nIdx   ← r.readNat (← r.ctorObjPtr v 2)
    let allNms ← decodeList r (decodeName r maxFuel {}) maxFuel {} (← r.ctorObjPtr v 3) []
    let ctors  ← decodeList r (decodeName r maxFuel {}) maxFuel {} (← r.ctorObjPtr v 4) []
    let nNest  ← r.readNat (← r.ctorObjPtr v 5)
    let isRec  := (← r.ctorScalarByte v 0) != 0
    return DecodedConstant.inductInfo {
      name := (DecodedConstVal.name cv), levelParams := (DecodedConstVal.levelParams cv), type := (DecodedConstVal.type cv),
      all := allNms, ctors := ctors,
      numParams := nPar, numIndices := nIdx,
      isRec := isRec, numNested := nNest }
  | 6 =>
    let v ← r.readCtor valPtr "ConstructorVal"
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "ConstructorVal")
    if v.hdr.other != 5 then throw (.badCtorArity v.off v.hdr.other.toNat 5 "ConstructorVal")
    let cv     ← decodeConstantVal r maxFuel (← r.ctorObjPtr v 0)
    let indNm  ← decodeName r maxFuel {} (← r.ctorObjPtr v 1)
    let cidx   ← r.readNat (← r.ctorObjPtr v 2)
    let nPar   ← r.readNat (← r.ctorObjPtr v 3)
    let nFlds  ← r.readNat (← r.ctorObjPtr v 4)
    return DecodedConstant.ctorInfo {
      name := (DecodedConstVal.name cv), levelParams := (DecodedConstVal.levelParams cv), type := (DecodedConstVal.type cv),
      induct := indNm, cidx := cidx, numParams := nPar, numFields := nFlds }
  | 7 =>
    let v ← r.readCtor valPtr "RecursorVal"
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "RecursorVal")
    if v.hdr.other != 7 then throw (.badCtorArity v.off v.hdr.other.toNat 7 "RecursorVal")
    if v.scalarLen < 2 then throw (.badScalarSize v.off v.scalarLen 2 "RecursorVal")
    let cv     ← decodeConstantVal r maxFuel (← r.ctorObjPtr v 0)
    let allNms ← decodeList r (decodeName r maxFuel {}) maxFuel {} (← r.ctorObjPtr v 1) []
    let nPar   ← r.readNat (← r.ctorObjPtr v 2)
    let nIdx   ← r.readNat (← r.ctorObjPtr v 3)
    let nMot   ← r.readNat (← r.ctorObjPtr v 4)
    let nMin   ← r.readNat (← r.ctorObjPtr v 5)
    let rules  ← decodeList r (decodeRecRule r maxFuel) maxFuel {} (← r.ctorObjPtr v 6) []
    let isK    := (← r.ctorScalarByte v 0) != 0
    return DecodedConstant.recInfo {
      name := (DecodedConstVal.name cv), levelParams := (DecodedConstVal.levelParams cv), type := (DecodedConstVal.type cv),
      all := allNms, numParams := nPar, numIndices := nIdx,
      numMotives := nMot, numMinors := nMin, rules := rules, k := isK }
  | otherTag => throw (.unexpectedTag ci.off otherTag "ConstantInfo")
private def decodeExternEntry (r : View) (maxFuel : Nat) (p : UInt64) :
    Read (Option (KName × String)) := do
  if (p &&& 1) == 1 then
    return none
  let c ← r.readCtor p "ExternEntry"
  if c.hdr.tag == 2 then
    if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "ExternEntry.standard")
    let backend ← decodeName r maxFuel {} (← r.ctorObjPtr c 0)
    let fnName  ← decodeStringCached r (← r.ctorObjPtr c 1)
    return some (backend, fnName)
  else
    return none

private def pickExternSym (entries : List (Option (KName × String))) : Option String :=
  let stds := entries.filterMap id
  match stds.find? (fun p => p.1 == KName.mkSimple "all") with
  | some (_, fn) => some fn
  | none =>
    match stds.head? with
    | some (_, fn) => some fn
    | none => none

private def decodeExternAttrItemsAux (r : View) (maxFuel : Nat) :
    List UInt64 → List (KName × String) → Read (List (KName × String))
  | [], revAcc => return revAcc.reverse
  | it :: rest, revAcc => do
    let pair ← r.readCtor it "ExternAttrItem"
    if pair.hdr.tag == 0 && pair.hdr.other.toNat >= 2 then
      let declNm ← decodeName r maxFuel {} (← r.ctorObjPtr pair 0)
      let entries ← decodeList r (decodeExternEntry r maxFuel) maxFuel {} (← r.ctorObjPtr pair 1) []
      match pickExternSym entries with
      | some sym => decodeExternAttrItemsAux r maxFuel rest ((declNm, sym) :: revAcc)
      | none     => decodeExternAttrItemsAux r maxFuel rest revAcc
    else decodeExternAttrItemsAux r maxFuel rest revAcc

private def decodeCsimpItemsAux (r : View) (maxFuel : Nat) :
    List UInt64 → List KCsimpRule → Read (List KCsimpRule)
  | [], revAcc => return revAcc.reverse
  | it :: rest, revAcc => do
    let wrap ← r.readCtor it "ScopedEntry"
    let innerPtr? ←
      if wrap.hdr.tag == 0 && wrap.hdr.other.toNat >= 1 then
        pure (some (← r.ctorObjPtr wrap 0))
      else if wrap.hdr.tag == 1 && wrap.hdr.other.toNat >= 2 then
        pure (some (← r.ctorObjPtr wrap 1))
      else pure none
    match innerPtr? with
    | none => decodeCsimpItemsAux r maxFuel rest revAcc
    | some ip =>
      let entry ← r.readCtor ip "CSimp.Entry"
      if entry.hdr.tag == 0 && entry.hdr.other.toNat >= 3 then
        let src ← decodeName r maxFuel {} (← r.ctorObjPtr entry 0)
        let tgt ← decodeName r maxFuel {} (← r.ctorObjPtr entry 1)
        let thm ← decodeName r maxFuel {} (← r.ctorObjPtr entry 2)
        decodeCsimpItemsAux r maxFuel rest ({ srcConst := src, targetConst := tgt, proofThm := thm } :: revAcc)
      else decodeCsimpItemsAux r maxFuel rest revAcc

private def decodeOverrides (r : View) (maxFuel : Nat) :
    List UInt64 → List (KName × KName) → Read (List (KName × KName))
  | [], acc => return acc.reverse
  | p :: rest, acc => do
    let pair ← r.readCtor p "implementedByAttr"
    if pair.hdr.tag != 0 || pair.hdr.other != 2 then
      throw (.badCtorArity pair.off pair.hdr.other.toNat 2 "implementedByAttr")
    let src ← decodeName r maxFuel {} (← r.ctorObjPtr pair 0)
    let dst ← decodeName r maxFuel {} (← r.ctorObjPtr pair 1)
    decodeOverrides r maxFuel rest ((src,dst) :: acc)

private def ruleExtension (n : KName) : Bool :=
  let ns := KName.mkStr3 "Sinter" "Elab" "Rules"
  let old := KName.num (.str (.str (.str (.mkSimple "_private") "Sinter") "Elab") "Rules") 0
  n == .str ns "sinterRuleExt" ||
    n == .str (.str (.str (.str old "Sinter") "Elab") "Rules") "registry"

private def readRuleTag (r : View) (fuel : Nat) (p : UInt64) :
    Read (Option RuleTag) := do
  let wrap ← r.readCtor p "ScopedEntry"
  -- Namespace-scoped entries require an open scope at the use site.
  -- A standalone job can only activate global entries.
  if wrap.hdr.tag == 1 then return none
  unless wrap.hdr.tag == 0 && wrap.hdr.other == 1 do
    throw (.unexpectedTag wrap.off wrap.hdr.tag "Sinter scoped rule")
  let item ← r.readCtor (← r.ctorObjPtr wrap 0) "Sinter rule"
  unless item.hdr.tag == 0 && item.hdr.other == 2 do
    throw (.badCtorArity item.off item.hdr.other.toNat 2 "Sinter rule")
  let name ← decodeName r fuel {} (← r.ctorObjPtr item 0)
  let head ← decodeName r fuel {} (← r.ctorObjPtr item 1)
  let phase ← r.ctorScalarByte item 0
  let inlineFlag ← r.ctorScalarByte item 1
  if phase > 2 then throw (.unexpectedTag item.off phase "Sinter phase")
  if inlineFlag > 1 then throw (.unexpectedTag item.off inlineFlag "Sinter inline flag")
  return some ⟨name,head,phase,inlineFlag == 1⟩

private def hashName := routeHash

private def extensionKeys : List UInt64 :=
  let old := KName.num (.str (.str (.str (.mkSimple "_private") "Sinter") "Elab") "Rules") 0
  [KName.mkStr2 "Lean" "externAttr", .str (.mkStr3 "Lean" "Compiler" "CSimp") "ext",
   .mkStr3 "Lean" "Compiler" "implementedByAttr",
   .str (.mkStr3 "Sinter" "Elab" "Rules") "sinterRuleExt",
   .str (.str (.str (.str old "Sinter") "Elab") "Rules") "registry"].map hashName

-- The cached hash can rule out an extension. Confirm every positive
-- match by decoding the actual name before reading the items array.
private def interesting (v : View) (p : UInt64) : Bool :=
  let r := v.backing p
  match offset r p 32 with
  | none => true
  | some i =>
    if h : i+32 ≤ r.bin.size then
      let key := le64 r.bin (i+24) (by omega)
      key == 0 || extensionKeys.contains key
    else true

private def decodeModuleEntries (r : View) (maxFuel : Nat) (entriesArrPtr : UInt64) :
    Read (List (KName × String) × List KCsimpRule × List (KName × KName) × List RuleTag) := do
  let extPairs ← r.readArray entriesArrPtr
  let mut externs := []
  let mut rules := []
  let mut impl := []
  let mut tags := []
  for ep in extPairs do
    let pair ← r.readCtor ep "ModuleData.entry"
    if pair.hdr.tag != 0 then throw (.unexpectedTag pair.off pair.hdr.tag "ModuleData.entry")
    if pair.hdr.other < 2 then continue
    let np ← r.ctorObjPtr pair 0
    unless interesting r np do continue
    let nm ← decodeName r maxFuel {} np
    let items := fun _ : Unit => do r.readArray (← r.ctorObjPtr pair 1)
    if nm == KName.mkStr2 "Lean" "externAttr" then
      externs := externs ++ (← decodeExternAttrItemsAux r maxFuel (← items ()) [])
    else if nm == KName.str (KName.mkStr3 "Lean" "Compiler" "CSimp") "ext" then
      rules := rules ++ (← decodeCsimpItemsAux r maxFuel (← items ()) [])
    else if nm == KName.mkStr3 "Lean" "Compiler" "implementedByAttr" then
      impl := impl ++ (← decodeOverrides r maxFuel (← items ()) [])
    else if ruleExtension nm then
      tags := tags ++ (← (← items ()).filterMapM (readRuleTag r maxFuel))
  return (externs,rules,impl,tags)

structure Input where
  bin : ByteArray
  siblings : Array ByteArray := #[]
  publicRules : Option (List KCsimpRule) := none

structure File where
  v : View
  names : Slice
  infos : Slice
  isModule : Bool
  externs : List (KName × String)
  candidates : List KCsimpRule
  overrides : List (KName × KName)
  directives : List RuleTag

def openFile (src : Input) (extensions : Bool) : Result File := do
  let v ← view src.bin src.siblings
  let root ← v.readCtor v.root "ModuleData"
  if root.hdr.tag != 0 || root.hdr.other != 7 then throw (.invalidPointer v.root)
  let isMod := (← v.ctorScalarByte root 0) != 0
  let names ← slice v (← v.ctorObjPtr root 1)
  let infos ← slice v (← v.ctorObjPtr root 2)
  if names.count != infos.count then throw (.constCountMismatch names.count infos.count)
  if !extensions then return ⟨v,names,infos,isMod,[],[],[],[]⟩
  let p ← v.ctorObjPtr root 4
  let ((exts,rules,impl,tags),_) ← (decodeModuleEntries v v.fuel p).run {}
  return ⟨v,names,infos,isMod,exts,src.publicRules.getD rules,impl,tags⟩

/-- Read persistent contracts independently of rewrite rules. Honor public
entries even when the last companion has a different extension table. -/
def contracts (src : Input) : Result (List (KName × KName)) := do
  let v ← view src.bin src.siblings
  let mut out := []
  let name := KName.mkStr3 "Sinter" "Elab" "sinterContractExt"
  for region in v.pub :: v.more do
    let root ← v.readCtor region.hdr.rootObjectPtr "ModuleData"
    for ep in ← v.readArray (← v.ctorObjPtr root 4) do
      let pair ← v.readCtor ep "ModuleData.entry"
      let np ← v.ctorObjPtr pair 0
      let (ext,_) ← (decodeName v v.fuel {} np).run {}
      if ext != name then continue
      for p in ← v.readArray (← v.ctorObjPtr pair 1) do
        let wrap ← v.readCtor p "ScopedEntry"
        if wrap.hdr.tag != 0 then throw (.unexpectedTag wrap.off wrap.hdr.tag "Sinter contract")
        let item ← v.readCtor (← v.ctorObjPtr wrap 0) "Sinter contract"
        let (decl,_) ← (decodeName v v.fuel {} (← v.ctorObjPtr item 0)).run {}
        let (kind,_) ← (decodeName v v.fuel {} (← v.ctorObjPtr item 1)).run {}
        out := (decl,kind) :: out
  return out.eraseDups

/-- Entry discovery only needs the types and names of safe definitions.
Theorem and opaque bodies stay behind their original pointers. -/
def discover (src : Input) : Result (List DecodedConstVal) := do
  let f ← openFile src false
  let mut defs := []
  let mut cache : SplitCache := {}
  for h : i in [:f.infos.count] do
    let ci ← f.v.readCtor (f.infos.word i h.upper) "ConstantInfo"
    if ci.hdr.tag != 1 then continue
    let v ← f.v.readCtor (← f.v.ctorObjPtr ci 0) "DefinitionVal"
    if (← f.v.ctorScalarByte v 0) != 1 then continue
    let (cv,m) ← (decodeConstantVal f.v f.v.fuel (← f.v.ctorObjPtr v 0)).run cache
    cache := m
    defs := cv :: defs
  return defs.reverse

structure Slot where
  key : UInt64
  namePtr : UInt64
  partBase : UInt64
  fileIdx : UInt16
  constObjOff : UInt32
  ctorTag : UInt8
  next : SymId

-- Zero is the end marker in each chain. The other IDs are row + 1.
structure Directory where
  heads : Array SymId
  rows : Array Slot

def Directory.atId (d : Directory) (id : SymId) : Option Slot :=
  if id == 0 then none else d.rows[id.toNat - 1]?

@[inline] private def bucket (k : UInt64) (n : Nat) := k.toUInt32.toNat % n

private def indexFile (f : File) (file : UInt16) (d : Directory) : Result Directory := do
  let ⟨heads,rows⟩ := d
  let mut heads := heads
  let mut rows := rows
  for h : i in [:f.names.count] do
    have hn := h.upper
    if hi : i < f.infos.count then
      let np := f.names.word i hn
      let cp := f.infos.word i hi
      let nr := f.v.backing np
      let cr := f.v.backing cp
      let some no := offset nr np 32 | throw (.invalidPointer np)
      let some co := offset cr cp 16 | throw (.invalidPointer cp)
      if h : no + 32 ≤ nr.bin.size ∧ co + 16 ≤ cr.bin.size then
        let nameHdr := le64 nr.bin no (by omega)
        let infoHdr := le64 cr.bin co (by omega)
        let tag := (infoHdr >>> 56).toUInt8
        -- rc = 0, size = 32/16, pointer count = 2/1, then constructor tag.
        unless (nameHdr == 0x0102002000000000 || nameHdr == 0x0202002000000000) &&
            tag ≤ 7 && (infoHdr <<< 8) == 0x0100100000000000 do
          throw (.invalidArray i)
        let key := le64 nr.bin (no+24) (by omega)
        -- Some producer fixtures omit the cached hash.
        let key ← if key != 0 then pure key else do
          let (n,_) ← (decodeName f.v f.v.fuel {} np).run {}
          pure (hashName n)
        let j := bucket key heads.size
        let some prev := heads[j]? | throw (.invalidArray j)
        rows := rows.push ⟨key,np,cr.hdr.baseAddr,file,co.toUInt32,tag,prev⟩
        heads := heads.setIfInBounds j rows.size.toUInt32
      else throw (.invalidArray i)
    else throw (.invalidArray i)
  return ⟨heads,rows⟩

private def candidates (d : Directory) (key : UInt64) : Nat → SymId → List SymId → List SymId
  | 0, _, acc => acc
  | fuel+1, id, acc =>
    match d.atId id with
    | none => acc
    | some row => candidates d key fuel row.next (if row.key == key then id::acc else acc)

private def find (files : Array File) (d : Directory) (n : KName) : Result (List SymId) := do
  let key := hashName n
  let first := (d.heads[bucket key d.heads.size]?).getD 0
  let mut hits := []
  for id in candidates d key d.rows.size first [] do
    let some row := d.atId id | throw (.invalidArray id.toNat)
    let some f := files[row.fileIdx.toNat]? | throw (.invalidArray row.fileIdx.toNat)
    let (name,_) ← (decodeName f.v f.v.fuel {} row.namePtr).run {}
    if name == n then hits := id :: hits
  return hits

abbrev Edges := Std.HashMap KName (List KName)
private def edge (es : Edges) (n : KName) (refs : List KName) :=
  es.insert n (refs ++ es.getD n [])

end Cursor
open Cursor

structure OleanForest where
  files : Array File
  constDir : Directory
  edges : Edges
  witnesses : Edges

def OleanForest.build (inputs : Array Input) (extensions := false) : Result OleanForest := do
  if inputs.size > 65536 then throw (.invalidArray inputs.size)
  let mut files := #[]
  let mut total := 0
  let mut edges := {}
  let mut witnesses := {}
  for src in inputs do
    let f ← openFile src extensions
    files := files.push f
    total := total + f.names.count
    for r in f.candidates do
      edges := edge edges r.srcConst [r.targetConst,r.proofThm]
      witnesses := edge witnesses r.srcConst [r.proofThm]
    for (n,toName) in f.overrides do edges := edge edges n [toName]
    for t in f.directives do
      edges := edge edges t.head [t.name]
      unless t.unfoldDef do witnesses := edge witnesses t.head [t.name]
  if total ≥ 2^32 then throw (.invalidArray total)
  let mut d : Directory := ⟨Array.replicate (total + 1) 0,Array.emptyWithCapacity total⟩
  for f in files, i in [:files.size] do d ← indexFile f i.toUInt16 d
  return ⟨files,d,edges,witnesses⟩

def OleanForest.ofBuffers (bins : Array ByteArray) (extensions := false) :=
  OleanForest.build (bins.map fun b => {bin := b}) extensions

def OleanForest.lookup (forest : OleanForest) (n : KName) : Result (List SymId) :=
  Cursor.find forest.files forest.constDir n

/-- An automatically opened private companion does not grant access to
stripped or private rewrite proofs. Only inspect public slots on carriers. -/
def visibleRules (bin : ByteArray) : Result (List KCsimpRule) := do
  let f ← openFile {bin} true
  if f.candidates.isEmpty then return []
  let forest ← OleanForest.ofBuffers #[bin]
  f.candidates.filterM fun r => do
    let ids ← forest.lookup r.proofThm
    return !ids.any fun id => (forest.constDir.atId id).any (·.ctorTag == 0)

namespace Cursor

private structure Selected where
  cache : Cache := emptyCache
  splitCache : SplitCache := {}
  -- An audit can replace a previously decoded signature by slot ID.
  decls : Std.HashMap Nat Constant := {}

private def demand (f : File) (p : UInt64) (s : Selected) (id : Nat) (proofBody : Bool) :
    Result (Constant × List ConePrune.Plan × Selected) := do
  -- Drop the old structure before entering the decoder. Retaining it
  -- for a record update would keep a second reference to every memo.
  let ⟨cache, splitCache, decls⟩ := s
  if f.v.more.isEmpty then
    let (dc,m) ← if proofBody then (decodeConstantInfo f.v.pub f.v.fuel p).run cache
      else pullCursorConstant f.v.pub f.v.fuel p cache
    let (refs,m) := takeRefs m
    return (dc,refs,⟨m,splitCache,decls.insert id dc⟩)
  let (dc,m) ← (decodeSplitInfo f.v f.v.fuel p proofBody).run splitCache
  return (dc,m.refs,⟨cache,{m with refs := []},decls.insert id dc⟩)

private structure Work where
  seen : Std.HashMap KName Unit := {}
  -- Promotion pushes a new request. Skip the stale signature request
  -- when popped, without rescanning the pending stack at each promotion.
  todo : List (KName × Bool) := []
  proofs : Std.HashMap KName Unit := {}
  walk : ConePrune.Walk := {}
  audit : ConePrune.Walk := {}

private def enqueue (q : Work) (names : List KName) : Work :=
  names.foldl (init := q) fun q n =>
    if q.seen.contains n then q else {q with seen := q.seen.insert n (), todo := (n,false)::q.todo}

/-- A name may already have been visited for its type. Upgrade that one
row when an applicable rewrite, possibly in a sibling file, requests it. -/
private def promote (q : Work) (names : List KName) : Work :=
  names.foldl (init := q) fun q n =>
    if q.proofs.contains n then q else
      { q with proofs := q.proofs.insert n (), todo := (n,true) :: q.todo }

-- Prevent the optimizer from sinking the removal past the decoder call.
@[noinline] private def detach (a : Array Selected) (i : Nat) : Option (Selected × Array Selected) := do
  let x ← a[i]?
  return (x,a.setIfInBounds i {})

/-- The ordinary cursor specializes these callbacks to no-ops. A diagnostic
    consumer can measure the interleaved row reads and retain dependency
    plans without changing the worklist order or proof promotion policy. -/
structure Observer (m : Type → Type) [Monad m] where
  beforeRead : m Unit := pure ()
  afterRead : Slot → Bool → Bool → Constant → List ConePrune.Plan → m Unit :=
    fun _ _ _ _ _ => pure ()
  complete : ConePrune.Walk → m Unit := fun _ => pure ()

-- Only charge fuel to a distinct indexed name or extension source.
@[specialize] private def walk {m : Type → Type} [Monad m] [MonadExceptOf OleanDecodeError m]
    (observer : Observer m) (forest : OleanForest) (compileRules : Bool) : Nat → Work → Array Selected →
    m (Work × Array Selected)
  | 0, _, _ => throwThe OleanDecodeError (.fuelExhausted 0)
  | fuel+1, q, selected => do
    let mut q := q
    let mut selected := selected
    let mut found := false
    for (n,audit) in q.todo do
      q := {q with todo := q.todo.tail}
      if !audit && q.proofs.contains n then continue
      let ids ← liftExcept (forest.lookup n)
      let extra := forest.edges.getD n []
      if ids.isEmpty && extra.isEmpty then continue
      q := enqueue q extra
      if compileRules then q := promote q (forest.witnesses.getD n [])
      let unique := ids.length == 1
      for id in ids do
        let some row := forest.constDir.atId id | throwThe OleanDecodeError (.invalidArray id.toNat)
        let i := row.fileIdx.toNat
        let some f := forest.files[i]? | throwThe OleanDecodeError (.invalidArray i)
        let some (s,rest) := detach selected i | throwThe OleanDecodeError (.invalidArray i)
        let p := row.partBase + row.constObjOff.toUInt64
        let auditBody := q.proofs.contains n
        observer.beforeRead
        let (dc,plans,s) ← liftExcept (demand f p s id.toNat auditBody)
        observer.afterRead row unique auditBody dc plans
        let name := DecodedConstant.name dc
        if name != n then throwThe OleanDecodeError (.wrongConstantName n name)
        let mayLoad := fun n => match forest.lookup n with
          | .ok [] => false
          | _ => true
        let (refs,w) := dc.references plans i unique mayLoad q.walk f.externs (!extra.isEmpty)
        q := enqueue {q with walk := w} refs
        if q.proofs.contains n then
          let (deps,audit) := dc.auditRefs plans i q.audit
          q := promote (enqueue {q with audit} deps) deps
        q := enqueue q (blockMembers f.names.count dc)
        if row.ctorTag == 1 || row.ctorTag == 3 then q := enqueue q [.str n "_unsafe_rec"]
        if let some impl := n.loweringDependency? then q := enqueue q [impl]
        selected := rest.setIfInBounds i s
      found := true
      break
    if found then walk observer forest compileRules fuel q selected else return (q,selected)

end Cursor

/-- Signature queries never load witnesses. The compiler requests the
proof of a reachable rewrite and passes it to the ordinary rule verifier. -/
@[specialize] def pullObservedCone {m : Type → Type} [Monad m] [MonadExceptOf OleanDecodeError m]
    (observer : Cursor.Observer m) (forest : OleanForest) (roots : List KName)
    (compileRules := false) (fastPanic := false) : m DecodedCone := do
  let budget := 2 * (forest.constDir.rows.size + forest.edges.size) + 1
  let (q,selected) ← walk observer forest compileRules budget (enqueue {walk := {fastPanic}} roots) (Array.replicate forest.files.size {})
  observer.complete q.walk
  let mut proven : Std.HashMap KName Unit := {}
  for s in selected do
    for (_,dc) in s.decls do
      if let .thmInfo cv _ := dc then proven := proven.insert cv.name ()
  let mut count := 0
  let mut mods : List DecodedOleanModule := []
  let mut locations := #[]
  let mut base := 0
  for f in forest.files, s in selected do
    count := count + s.decls.size
    -- The directory concatenates files and reserves ID zero.
    let sorted := s.decls.toList.mergeSort fun a b => a.1 ≤ b.1
    locations := locations.push ("",sorted.map fun (id,d) => (DecodedConstant.name d,id-base))
    base := base + f.names.count
    let ds := sorted.map Prod.snd
    let m := finishModule f.v.pub f.isModule f.names.count ds f.externs []
      (f.overrides.filter fun e => q.seen.contains e.1)
    let tags := f.directives.filter fun t => q.seen.contains t.head
    mods := {m with operational := {m.operational with directives := tags}} :: mods
  let ms := mods.reverse
  let env := mergeKEnvs (ms.map (·.kenv))
  let rules := if !compileRules then [] else forest.files.toList.flatMap fun f =>
    f.candidates.filter fun r =>
      q.seen.contains r.srcConst && (!f.isModule || proven.contains r.proofThm)
  return {
    kenv := {env with csimpRules := rules}, decoded := count,
    indexed := forest.constDir.rows.size, inputCount := forest.files.size, locations,
    operational := {fastPanic, erasedTheorems := ms.flatMap (·.operational.erasedTheorems)
                    bodies := ms.flatMap (·.operational.bodies)
                    implementedBy := ms.flatMap (·.operational.implementedBy)
                    directives := ms.flatMap (·.operational.directives)}}

def pullReachableCone (forest : OleanForest) (roots : List KName)
    (compileRules := false) (fastPanic := false) : Result DecodedCone :=
  pullObservedCone {} forest roots compileRules fastPanic

def pullReachableKEnv (forest : OleanForest) (roots : List KName) : Result KEnv :=
  (pullReachableCone forest roots).map (·.kenv)

private def levelParams (env : KEnv) (n : KName) : Option (List KName) := do
  match ← env.findDecl? n with
  | .defn _ ps .. | .opaqueDecl _ ps .. | .axiomDecl _ ps .. | .quotDecl _ ps .. => return ps
  | .auxRec r => return r.levelParams
  | .indBlock ts cs rs =>
    ((ts.find? (·.name == n)).map (·.levelParams)) <|>
    ((cs.find? (·.name == n)).map (·.levelParams)) <|>
    ((rs.find? (·.name == n)).map (·.levelParams))
  | _ => none

/-- Signature screening only. A stripped declaration cannot stand in for a
theorem. Checking the transitive proof dependencies requires the full
proof-bearing environment and remains the responsibility of verifyCsimpRule. -/
def OleanForest.matchesSignature (forest : OleanForest) (env : KEnv) (rule : KCsimpRule) :
    Result Bool := do
  let [id] ← forest.lookup rule.proofThm | return false
  let some slot := forest.constDir.atId id | return false
  if slot.ctorTag != 2 then return false
  let some (.axiomDecl _ ps ty) := env.findDecl? rule.proofThm | return false
  let some src := levelParams env rule.srcConst | return false
  let some dst := levelParams env rule.targetConst | return false
  let (.const eq [_],[_,.const l us,.const r vs]) := ty.getAppFnArgs | return false
  return eq == .mkSimple "Eq" && l == rule.srcConst && r == rule.targetConst &&
    genericLevels src dst ps us vs

end Sinter.Frontend.OleanPlugin
