/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.ConePrune
import Sinter.Frontend.KernelBinary
import Sinter.Frontend.OleanCatalog

set_option autoImplicit false
namespace Sinter.Frontend.OleanPlugin

/-!
The fixed file header occupies 96 bytes. Its first payload word is a root
pointer, so a complete prefix for this decoder is 104 bytes. Addresses are
checked as naturals before subtraction. No file pointer is dereferenced.
-/

structure OleanV4Header where
  formatVersion : UInt8 := 4
  flags : UInt8 := 1
  /-- The complete 33-byte field, including the NUL padding. -/
  toolchain : List UInt8
  commit : List UInt8
  baseAddr : UInt64
  payloadBytes : UInt64
  rootObjectPtr : UInt64
  deriving DecidableEq, Repr

private def word (x : UInt64) :=
  u32LeBytes x.toUInt32 ++ u32LeBytes (x.toNat / 2^32).toUInt32

private def readWord (bs : List UInt8) : Option (UInt64 × List UInt8) := do
  let (lo,bs) ← rdU32Le bs
  let (hi,bs) ← rdU32Le bs
  return ((lo.toNat + hi.toNat * 2^32).toUInt64,bs)

/-- Check the upper bound without constructing 2^64 as a runtime Nat.
    First guard the unsigned subtraction against wrapping. -/
private def fitsRegion (base payload : UInt64) : Bool :=
  let limit : UInt64 := 0xffffffffffffffa0
  base ≤ limit && payload ≤ limit - base

private theorem fitsRegion_iff (base payload : UInt64) :
    fitsRegion base payload = true ↔ base.toNat + 96 + payload.toNat ≤ 2^64 := by
  simp only [fitsRegion,Bool.and_eq_true,decide_eq_true_eq]
  have hn : (0xffffffffffffffa0 : UInt64).toNat = 18446744073709551520 := rfl
  by_cases h : base ≤ 0xffffffffffffffa0
  · rw [and_iff_right h, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h]
    rw [UInt64.le_iff_toNat_le] at h
    omega
  · rw [UInt64.le_iff_toNat_le] at h
    rw [UInt64.le_iff_toNat_le]
    omega

def checkCompactPtr (h : OleanV4Header) (p : UInt64) : Bool :=
  p.toNat % 8 == 0 &&
  h.baseAddr.toNat + 104 ≤ p.toNat &&
  p.toNat + 8 ≤ h.baseAddr.toNat + 96 + h.payloadBytes.toNat &&
  fitsRegion h.baseAddr h.payloadBytes

private def paddedVersion (bs : List UInt8) :=
  let s := bs.takeWhile (· != 0)
  !s.isEmpty && s.length < 33 && s.all (fun b => 32 ≤ b && b ≤ 126) &&
    (bs.drop s.length).all (· == 0)

private def lowerHex (b : UInt8) := (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)

private def OleanV4Header.validFields (h : OleanV4Header) : Bool :=
  h.formatVersion == 4 && h.flags == 1 && h.toolchain.length == 33 &&
  paddedVersion h.toolchain && h.commit.length == 40 && h.commit.all lowerHex &&
  h.baseAddr.toNat % 4096 == 0 && h.payloadBytes.toNat % 8 == 0

def OleanV4Header.valid (h : OleanV4Header) : Bool :=
  h.validFields && checkCompactPtr h h.rootObjectPtr

def encodeOleanV4Header (h : OleanV4Header) : ByteArray :=
  ⟨⟨[0x6f,0x6c,0x65,0x61,0x6e,h.formatVersion,h.flags] ++
      (h.toolchain ++ (h.commit ++ (word h.baseAddr ++ (word h.payloadBytes ++ word h.rootObjectPtr))))⟩⟩

private def decodeHeader : List UInt8 → Option OleanV4Header
  | 0x6f::0x6c::0x65::0x61::0x6e::ver::flags::bs => do
    let version := bs.take 33
    let tail := bs.drop 33
    let commit := tail.take 40
    let (baseAddr,rest) ← readWord (tail.drop 40)
    let (payloadBytes,rest) ← readWord rest
    let (rootObjectPtr,_) ← readWord rest
    return ⟨ver,flags,version,commit,baseAddr,payloadBytes,rootObjectPtr⟩
  | _ => none

private def parseArrayHeader (bin : ByteArray) : Option OleanV4Header :=
  (decodeHeader (bin.data.extract 0 104).toList).filter OleanV4Header.valid

-- Bound the native ByteArray → Array conversion to the 104-byte prefix.
def parseOleanV4Header (bin : ByteArray) : Option OleanV4Header :=
  (decodeHeader (bin.extract 0 104).data.toList).filter OleanV4Header.valid

private theorem parsePrefix_eq : parseOleanV4Header = parseArrayHeader := by
  funext bin
  simp only [parseOleanV4Header, parseArrayHeader, ByteArray.data_extract]

structure CompactObjectHeader where
  rc : Int32
  csSize : UInt16
  other : UInt8
  tag : UInt8
  deriving DecidableEq, Repr

/-- Deterministic error diagnostics for malformed, truncated, or cyclic `.olean` v4 files. -/
inductive OleanDecodeError where
  | invalidHeader
  | truncatedPayload (expected actual : Nat)
  | nullPointer
  | invalidPointer (ptr : UInt64)
  | nonPersistentRc (off : Nat) (rc : Int32)
  | truncatedObject (off needed limit : Nat)
  | cyclicPointer (ptr : UInt64)
  | fuelExhausted (off : Nat)
  | unexpectedScalar (val : Nat) (expected : String)
  | unexpectedTag (off : Nat) (tag : UInt8) (expected : String)
  | badCtorArity (off : Nat) (got need : Nat) (expected : String)
  | badScalarSize (off : Nat) (got need : Nat) (expected : String)
  | invalidString (off : Nat)
  | invalidArray (off : Nat)
  | invalidMpz (off : Nat)
  | unsupportedMVar (off : Nat)
  | invalidUtf8 (off : Nat)
  | wrongConstantName (expected actual : KName)
  | constCountMismatch (namesCount constsCount : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Avoid pulling pretty-printing and formatting into the file decoder. -/
def OleanDecodeError.describe : OleanDecodeError → String
  | .invalidHeader => "invalidHeader"
  | .truncatedPayload need got => s!"truncatedPayload expected {need} bytes, got {got}"
  | .nullPointer => "nullPointer"
  | .invalidPointer p => s!"invalidPointer {p}"
  | .nonPersistentRc off rc => s!"nonPersistentRc at {off}, count {rc.toInt}"
  | .truncatedObject off need lim => s!"truncatedObject at {off}, need {need}, limit {lim}"
  | .cyclicPointer p => s!"cyclicPointer {p}"
  | .fuelExhausted off => s!"fuelExhausted at {off}"
  | .unexpectedScalar v ty => s!"unexpectedScalar {v}, expected {ty}"
  | .unexpectedTag off v ty => s!"unexpectedTag {v} at {off}, expected {ty}"
  | .badCtorArity off got need ty => s!"badCtorArity at {off}, {ty} needs {need}, got {got}"
  | .badScalarSize off got need ty => s!"badScalarSize at {off}, {ty} needs {need}, got {got}"
  | .invalidString off => s!"invalidString at {off}"
  | .invalidArray off => s!"invalidArray at {off}"
  | .invalidMpz off => s!"invalidMpz at {off}"
  | .unsupportedMVar off => s!"unsupportedMVar at {off}"
  | .invalidUtf8 off => s!"invalidUtf8 at {off}"
  | .wrongConstantName expected actual => s!"wrongConstantName expected {expected}, got {actual}"
  | .constCountMismatch n c => s!"constCountMismatch {n} names, {c} constants"

abbrev ByteReader := ByteArray → Nat → UInt8

@[inline] def directByte : ByteReader := fun b i =>
  if h : i < b.size then b[i]'h else 0

/-- Raw data only. The decoder establishes `wf` on entry. Even when called
    separately, the readers clip the declared window to the available bytes. -/
structure OleanRegion where
  bin : ByteArray
  hdr : OleanV4Header
  /-- Reader for a single file, including the packed kernel specification.
      Companion regions use the concatenated bytes directly. -/
  reader : ByteReader := directByte
  /-- For module-system inputs, the address windows of all three files
      paired with their starting offsets in the concatenated buffer. -/
  parts : List (OleanV4Header × Nat) := []

namespace OleanRegion

def wf (r : OleanRegion) : Bool :=
  r.hdr.valid && 96 + r.hdr.payloadBytes.toNat ≤ r.bin.size

@[inline] def regionEnd (r : OleanRegion) : Nat :=
  min (if r.parts.isEmpty then 96 + r.hdr.payloadBytes.toNat else r.bin.size) r.bin.size

theorem regionEnd_le_size (r : OleanRegion) : r.regionEnd ≤ r.bin.size := Nat.min_le_right _ _

/-- A payload may not run into a neighbouring file's header. -/
def objectEnd (r : OleanRegion) (off : Nat) : Nat :=
  if r.parts.isEmpty then r.regionEnd else
    min r.bin.size ((r.parts.findSome? fun (h, start) =>
      let stop := start + 96 + h.payloadBytes.toNat
      if start + 104 ≤ off && off < stop then some stop else none).getD 0)

theorem objectEnd_le_size (r : OleanRegion) (off : Nat) : r.objectEnd off ≤ r.bin.size := by
  unfold objectEnd
  split
  · exact regionEnd_le_size r
  · exact Nat.min_le_left _ _

private def resolveOffset (r : OleanRegion) (p : UInt64) : Option Nat :=
  if r.parts.isEmpty then
    if checkCompactPtr r.hdr p then some (p.toNat - r.hdr.baseAddr.toNat) else none
  else r.parts.findSome? fun (h, start) =>
    if checkCompactPtr h p then some (start + (p.toNat - h.baseAddr.toNat)) else none

@[inline] private def checkedOffset (r : OleanRegion) (p : UInt64) (candidate : Option Nat) :
    Except OleanDecodeError Nat :=
  if p == 0 then .error .nullPointer
  else if (p &&& 1) == 1 then .error (.unexpectedScalar (p >>> 1).toNat "object pointer")
  else
    match candidate with
    | none => .error (.invalidPointer p)
    | some off =>
      if off % 8 = 0 ∧ 104 ≤ off ∧ off + 8 ≤ r.regionEnd then .ok off
      else .error (.invalidPointer p)

/-- Translate a persistent object pointer to a unique offset across the
    public, server and private regions. Cache keys use the translated offset. -/
@[inline] def relocatePtr (r : OleanRegion) (p : UInt64) : Except OleanDecodeError Nat :=
  r.checkedOffset p (r.resolveOffset p)

/- Keep the word-based specification and its equality proof independent
   of compilation. Both compilers can use the direct packed byte reader. -/
private def pack : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * pack bs

private theorem packed_byte (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    (pack bs / 256 ^ i).toUInt8 = bs[i] := by
  induction bs generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero =>
      apply UInt8.toNat_inj.mp
      rw [pack, Nat.pow_zero, Nat.div_one, Nat.toUInt8_eq, UInt8.toNat_ofNat',
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.toNat_lt]
      rfl
    | succ i =>
      rw [pack,Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt b.toNat_lt, Nat.zero_add]
      exact ih i (Nat.lt_of_succ_lt_succ h)

private def packedRead : ByteReader := fun b off =>
  if off < b.size then (pack b.data.toList / 256 ^ off).toUInt8 else 0

@[inline] def rdU8Safe (r : OleanRegion) (off : Nat) (h : off < r.bin.size) : UInt8 :=
  if r.parts.isEmpty then r.reader r.bin off else r.bin[off]

theorem rdU8Safe_direct (r : OleanRegion) (off : Nat) (h : off < r.bin.size)
    (reader : r.reader = directByte) : r.rdU8Safe off h = r.reader r.bin off := by
  simp [rdU8Safe,reader,directByte,h]

private theorem rdU8Safe_eq : directByte = packedRead := by
  funext b off
  unfold directByte packedRead
  split
  next h =>
    exact (packed_byte b.data.toList off h).symm
  next => rfl

@[inline] def rdU16LeSafe (r : OleanRegion) (off : Nat) (h : off + 2 ≤ r.bin.size) : UInt16 :=
  let b0 := r.rdU8Safe off (by omega)
  let b1 := r.rdU8Safe (off + 1) (by omega)
  b0.toUInt16 ||| (b1.toUInt16 <<< 8)

@[inline] def rdU32LeSafe (r : OleanRegion) (off : Nat) (h : off + 4 ≤ r.bin.size) : UInt32 :=
  let b0 := r.rdU8Safe off (by omega)
  let b1 := r.rdU8Safe (off + 1) (by omega)
  let b2 := r.rdU8Safe (off + 2) (by omega)
  let b3 := r.rdU8Safe (off + 3) (by omega)
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

@[inline] def rdU64LeSafe (r : OleanRegion) (off : Nat) (h : off + 8 ≤ r.bin.size) : UInt64 :=
  let lo := rdU32LeSafe r off (by omega)
  let hi := rdU32LeSafe r (off + 4) (by omega)
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

@[inline] private def headerAt (r : OleanRegion) (off : Nat) :
    Except OleanDecodeError CompactObjectHeader := do
  if h8 : off + 8 ≤ r.regionEnd then
    have hSz := r.regionEnd_le_size
    let rcU32 := r.rdU32LeSafe off (by omega)
    let rc := rcU32.toInt32
    if rcU32 != 0 then
      throw (.nonPersistentRc off rc)
    let csSize := r.rdU16LeSafe (off + 4) (by omega)
    let other  := r.rdU8Safe (off + 6) (by omega)
    let tag    := r.rdU8Safe (off + 7) (by omega)
    return ⟨rc, csSize, other, tag⟩
  else
    throw (.truncatedObject off (off + 8) r.regionEnd)

/-- Read and validate the 8-byte persistent `lean_object` header at a relocated pointer. -/
@[inline] def readObjHdr (r : OleanRegion) (p : UInt64) :
    Except OleanDecodeError (Nat × CompactObjectHeader) := do
  let off ← r.relocatePtr p
  return (off, ← r.headerAt off)

end OleanRegion

/-- The validator and the graph decoder use the very same persistent header read. -/
def readCompactObject (bin : ByteArray) (h : OleanV4Header) (p : UInt64) :
    Option CompactObjectHeader :=
  ((OleanRegion.mk bin h directByte []).readObjHdr p).toOption.map Prod.snd

def validateOleanV4 (bin : ByteArray) : Option (OleanV4Header × CompactObjectHeader) := do
  let h ← parseOleanV4Header bin
  if bin.size < 96 + h.payloadBytes.toNat then none else
  return (h, ← readCompactObject bin h h.rootObjectPtr)

def smallHeader : OleanV4Header :=
  { toolchain := [52,46,51,55,46,49] ++ List.replicate 27 0
    commit := "6be762c4573d467cf3159beda61a8e74cc269a36".toUTF8.data.toList
    baseAddr := 0x31fc9d500000, payloadBytes := 24, rootObjectPtr := 0x31fc9d500070 }

def smallOlean : ByteArray :=
  ⟨⟨(encodeOleanV4Header smallHeader).data.toList ++
    [0,0,0,0,8,0,0,1, 0,0,0,0,8,0,0,2]⟩⟩

private theorem smallHeader_valid : smallHeader.valid = true := by decide +kernel
private theorem smallOlean_valid : validateOleanV4 smallOlean = some (smallHeader,⟨0,8,0,2⟩) := by decide +kernel

theorem checkCompactPtr_in_bounds (h : OleanV4Header) (p : UInt64)
    (hp : checkCompactPtr h p = true) :
    p.toNat % 8 = 0 ∧ h.baseAddr.toNat + 104 ≤ p.toNat ∧
    p.toNat < h.baseAddr.toNat + 96 + h.payloadBytes.toNat ∧
    p.toNat - h.baseAddr.toNat + 8 ≤ 96 + h.payloadBytes.toNat ∧
    h.baseAddr.toNat + 96 + h.payloadBytes.toNat ≤ 2^64 := by
  simp [checkCompactPtr,fitsRegion_iff] at hp
  omega

set_option maxHeartbeats 15000 in
private theorem halves (w : UInt64) :
    (w.toUInt32.toNat + (w.toNat / 2^32).toUInt32.toNat * 2^32).toUInt64 = w := by
  apply UInt64.toNat_inj.mp
  simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat',UInt64.toNat_toUInt32,Nat.toUInt32_eq,UInt32.toNat_ofNat']
  have ht : w.toNat / 2^32 < 2^32 := (Nat.div_lt_iff_lt_mul (by decide)).mpr w.toNat_lt
  rw [Nat.mod_eq_of_lt ht,Nat.mul_comm _ (2^32),Nat.mod_add_div,Nat.mod_eq_of_lt w.toNat_lt]

set_option maxHeartbeats 15000 in
private theorem read_pair (lo hi : UInt32) (rest : List UInt8) :
    readWord ((u32LeBytes lo ++ u32LeBytes hi) ++ rest) =
    some ((lo.toNat + hi.toNat * 2^32).toUInt64,rest) := by
  simp only [List.append_assoc,readWord,rdU32Le_u32LeBytes,Bind.bind,Option.bind_some,pure]

private theorem read_word (w : UInt64) (rest : List UInt8) :
    readWord (word w ++ rest) = some (w,rest) := by
  rw [word,read_pair,halves]

private theorem read_last (w : UInt64) : readWord (word w) = some (w,[]) := by
  simpa using read_word w []

private theorem split_bytes (a b : List UInt8) (n : Nat) (h : a.length = n) :
    (a ++ b).take n = a ∧ (a ++ b).drop n = b := by subst n; simp

theorem parseOleanV4Header_encodeOleanV4Header (h : OleanV4Header) (hv : h.valid = true) :
    parseOleanV4Header (encodeOleanV4Header h) = some h := by
  have hw (x : UInt64) : (word x).length = 8 := rfl
  have ha := hv
  simp only [OleanV4Header.valid,OleanV4Header.validFields,Bool.and_eq_true,beq_iff_eq] at ha
  have hvlen : h.toolchain.length = 33 := ha.1.1.1.1.1.1.2
  have hclen : h.commit.length = 40 := ha.1.1.1.1.2
  have len : (encodeOleanV4Header h).data.size = 104 := by
    simp [encodeOleanV4Header,hw,hvlen,hclen]
  rw [parsePrefix_eq, parseArrayHeader, ← len, Array.extract_size]
  let words := word h.baseAddr ++ (word h.payloadBytes ++ word h.rootObjectPtr)
  change (decodeHeader (0x6f::0x6c::0x65::0x61::0x6e::h.formatVersion::h.flags::
    (h.toolchain ++ (h.commit ++ words)))).filter OleanV4Header.valid = some h
  have h1 := split_bytes h.toolchain (h.commit ++ words) 33 hvlen
  have h2 := split_bytes h.commit words 40 hclen
  rw [decodeHeader]
  simp only [h1.1,h1.2,h2.1,h2.2]
  simp only [words,read_word,read_last,Bind.bind,Option.bind_some,pure,Option.filter,hv,ite_true]

theorem parseOleanV4Header_valid {bin : ByteArray} {h : OleanV4Header}
    (hp : parseOleanV4Header bin = some h) :
    h.valid = true ∧ checkCompactPtr h h.rootObjectPtr = true := by
  have hv := (Option.filter_eq_some_iff.mp hp).2
  exact ⟨hv,(Bool.and_eq_true _ _ |>.mp hv).2⟩

/-- #tooth. Reject a damaged signature, an unaligned root, a pointer into
    the root slot, a one-past-end pointer and a truncated persistent object. -/
theorem tooth_compact_mutations :
    parseOleanV4Header ⟨⟨smallOlean.data.toList.set 0 0⟩⟩ = none ∧
    parseOleanV4Header (encodeOleanV4Header {smallHeader with rootObjectPtr := 0x31fc9d500069}) = none ∧
    parseOleanV4Header (encodeOleanV4Header {smallHeader with rootObjectPtr := 0x31fc9d500060}) = none ∧
    parseOleanV4Header (encodeOleanV4Header {smallHeader with rootObjectPtr := 0x31fc9d500078}) = none ∧
    checkCompactPtr smallHeader 0x31fc9d500080 = false ∧
    readCompactObject smallOlean smallHeader 0x31fc9d500060 = none ∧
    validateOleanV4 (encodeOleanV4Header smallHeader) = none ∧
    validateOleanV4 ⟨⟨smallOlean.data.toList.set 112 1⟩⟩ = none := by decide +kernel

/-! ## Total, Proved-Bounds-Safe `.olean` v4 Compacted Object-Graph Decoder (`decodeOleanToKEnv`)

Decodes real Lean 4.37.1 compacted `.olean` v4 binaries straight into `Sinter.Frontend.KEnv`
with structural recursion and bounds-checked reads. The decoder needs no exporter or JSON intermediary.

- **Relocation & Bounds**: Every 64-bit interior pointer `p` (`(p &&& 1) == 0 && p ≠ 0`) is
  validated by `checkCompactPtr` (`p % 8 == 0`, `baseAddr + 104 ≤ p`,
  `p + 8 ≤ baseAddr + 96 + payloadBytes ≤ 2^64`) before relocating to `off := p - baseAddr`.
- **Linear-Time DAG Memoization & Cycle Refusal**: Shared compacted `Name`/`Level`/`Expr`/`String`
  sub-DAGs use per-file offset maps keyed by `off / 8` (tries for small kernel fixtures),
  while an explicit `visiting : Path` ancestor set refuses any cyclic compacted pointer
  immediately with `OleanDecodeError.cyclicPointer`.
- **Empirical Lean 4.37.1 Layouts**: Decodes `ModuleData` (`isModule`, `constNames`, `constants`,
  `entries`), `LeanArray` (`246`), `LeanString` (`249`), `LeanMPZ` (`250`, multi-limb arbitrary
  precision `Nat`), `Name`, `Level`, `Literal`, `Expr` (including `mdata` unwrapping and `proj`),
  all 8 `ConstantInfo` variants (`axiomInfo`..`recInfo` grouped into `KDecl.indBlock` / `auxRec`),
  `Lean.externAttr`, and `Lean.Compiler.CSimp.ext`.
-/

/-- Pure inductive LSB radix-2 bit-trie for `O(log off)` DAG memoization and cycle tracking
    with zero `USize`, zero `partial`, and full kernel reducibility (`decide +kernel`). -/
inductive NatTrie (α : Type) where
  | empty
  | node (val? : Option α) (even odd : NatTrie α)
  deriving Repr, Inhabited

namespace NatTrie

def lookupAux {α : Type} : Nat → Nat → NatTrie α → Option α
  | _, _, .empty => none
  | 0, k, .node v _ _ => if k == 0 then v else none
  | d + 1, k, .node v e o =>
    if k == 0 then v
    else if k % 2 == 0 then lookupAux d (k / 2) e
    else lookupAux d (k / 2) o

def insertAux {α : Type} : Nat → Nat → α → NatTrie α → NatTrie α
  | 0, _, x, .empty => .node (some x) .empty .empty
  | 0, _, x, .node _ e o => .node (some x) e o
  | d + 1, k, x, .empty =>
    if k == 0 then .node (some x) .empty .empty
    else if k % 2 == 0 then .node none (insertAux d (k / 2) x .empty) .empty
    else .node none .empty (insertAux d (k / 2) x .empty)
  | d + 1, k, x, .node v e o =>
    if k == 0 then .node (some x) e o
    else if k % 2 == 0 then .node v (insertAux d (k / 2) x e) o
    else .node v e (insertAux d (k / 2) x o)

def lookup {α : Type} (t : NatTrie α) (k : Nat) : Option α := lookupAux 61 k t
def insert {α : Type} (t : NatTrie α) (k : Nat) (x : α) : NatTrie α := insertAux 61 k x t
def contains (t : NatTrie Unit) (k : Nat) : Bool := (t.lookup k).isSome

theorem lookup_empty {α : Type} (k : Nat) : (NatTrie.empty : NatTrie α).lookup k = none := by
  rfl

theorem lookupAux_insertAux_self {α : Type} (d k : Nat) (x : α) (t : NatTrie α)
    (hk : k < 2 ^ d) : lookupAux d k (insertAux d k x t) = some x := by
  induction d generalizing k t with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    cases t <;> rfl
  | succ d ih =>
    by_cases hz : k = 0
    · subst hz
      cases t <;> rfl
    · have hk2 : k / 2 < 2 ^ d := by
        rw [Nat.pow_succ] at hk
        omega
      by_cases hev : k % 2 = 0
      · cases t with
        | empty =>
          simp only [insertAux, beq_iff_eq, hz, ite_false, hev, ite_true, lookupAux]
          exact ih (k / 2) .empty hk2
        | node v e o =>
          simp only [insertAux, beq_iff_eq, hz, ite_false, hev, ite_true, lookupAux]
          exact ih (k / 2) e hk2
      · cases t with
        | empty =>
          simp only [insertAux, beq_iff_eq, hz, ite_false, hev, lookupAux]
          exact ih (k / 2) .empty hk2
        | node v e o =>
          simp only [insertAux, beq_iff_eq, hz, ite_false, hev, lookupAux]
          exact ih (k / 2) o hk2

theorem lookup_insert_self {α : Type} (k : Nat) (x : α) (t : NatTrie α) (hk : k < 2 ^ 61) :
    (t.insert k x).lookup k = some x :=
  lookupAux_insertAux_self 61 k x t hk

end NatTrie

namespace OleanRegion

theorem relocatePtr_bounds (r : OleanRegion) (hw : r.wf = true) (p : UInt64) (off : Nat)
    (h : r.relocatePtr p = .ok off) :
    off % 8 = 0 ∧ 104 ≤ off ∧ off + 8 ≤ r.regionEnd ∧ off + 8 ≤ r.bin.size := by
  unfold relocatePtr checkedOffset at h
  split at h
  · nomatch h
  split at h
  · nomatch h
  split at h
  · nomatch h
  split at h
  next bound =>
    injection h with eq
    subst off
    exact ⟨bound.1,bound.2.1,bound.2.2,Nat.le_trans bound.2.2 r.regionEnd_le_size⟩
  · nomatch h

/-- Validated compacted constructor object metadata (non-dependent for fast kernel WHNF). -/
structure CompactCtor where
  off       : Nat
  hdr       : CompactObjectHeader
  scalarLen : Nat
  deriving DecidableEq, Repr

@[inline] private def checkedCtor (r : OleanRegion) (off : Nat) (hdr : CompactObjectHeader)
    (expected : String) : Except OleanDecodeError CompactCtor := do
  if hdr.tag > 243 then
    throw (.unexpectedTag off hdr.tag expected)
  let fieldEnd := 8 + 8 * hdr.other.toNat
  if fieldEnd ≤ hdr.csSize.toNat then
    if off + hdr.csSize.toNat ≤ r.objectEnd off then
      return ⟨off, hdr, hdr.csSize.toNat - fieldEnd⟩
    else
      throw (.truncatedObject off (off + hdr.csSize.toNat) (r.objectEnd off))
  else
    throw (.truncatedObject off fieldEnd hdr.csSize.toNat)

def readCtor (r : OleanRegion) (p : UInt64) (expected : String) :
    Except OleanDecodeError CompactCtor := do
  let (off, hdr) ← r.readObjHdr p
  r.checkedCtor off hdr expected

/-- A successful projection header validates the complete constructor
    against its owning payload, including its scalar tail. -/
theorem readCtor_extent {r : OleanRegion} {p : UInt64} {kind : String}
    {c : OleanRegion.CompactCtor} (h : r.readCtor p kind = .ok c) :
    c.off + 8 + 8*c.hdr.other.toNat + c.scalarLen ≤ r.objectEnd c.off ∧
    r.objectEnd c.off ≤ r.bin.size := by
  refine ⟨?_,r.objectEnd_le_size _⟩
  cases e : r.readObjHdr p with
  | error err => simp [OleanRegion.readCtor,e,bind,Except.bind] at h
  | ok pair =>
    obtain ⟨i,hdr⟩ := pair
    simp only [OleanRegion.readCtor,checkedCtor,e,bind,Except.bind] at h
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

@[inline] def ctorObjPtr (r : OleanRegion) (c : CompactCtor) (idx : Nat) :
    Except OleanDecodeError UInt64 :=
  if idx < c.hdr.other.toNat then
    let byteOff := c.off + 8 + 8 * idx
    if h : byteOff + 8 ≤ r.bin.size then
      .ok (r.rdU64LeSafe byteOff h)
    else .error (.truncatedObject c.off (byteOff + 8) r.bin.size)
  else .error (.badCtorArity c.off c.hdr.other.toNat (idx + 1) "ctorObjPtr")

@[inline] def ctorScalarByte (r : OleanRegion) (c : CompactCtor) (sIdx : Nat) :
    Except OleanDecodeError UInt8 :=
  if sIdx < c.scalarLen then
    let byteOff := c.off + 8 + 8 * c.hdr.other.toNat + sIdx
    if h : byteOff < r.bin.size then
      .ok (r.rdU8Safe byteOff h)
    else .error (.truncatedObject c.off (byteOff + 1) r.bin.size)
  else .error (.badScalarSize c.off c.scalarLen (sIdx + 1) "ctorScalarByte")

private def readU64ListAux (r : OleanRegion) (baseOff : Nat) :
    (rem : Nat) → (h : baseOff + 8 * rem ≤ r.bin.size) → List UInt64 → List UInt64
  | 0, _, acc => acc
  | rem + 1, h, acc =>
    let w := r.rdU64LeSafe (baseOff + 8 * rem) (by omega)
    readU64ListAux r baseOff rem (by omega) (w :: acc)

/-- Bounds-checked view of one array in a compacted region. Its length
    and individual words can be observed without constructing a list. -/
structure WordView (r : OleanRegion) where
  start : Nat
  size : Nat
  bound : start + 8 * size ≤ r.bin.size

@[inline] def WordView.get {r : OleanRegion} (v : WordView r) (i : Nat) (h : i < v.size) :=
  r.rdU64LeSafe (v.start + 8*i) (by have := v.bound; omega)

def WordView.toList {r : OleanRegion} (v : WordView r) : List UInt64 :=
  readU64ListAux r v.start v.size v.bound []

/-- Validate both object extent and capacity before returning a view. -/
def arrayView (r : OleanRegion) (p : UInt64) : Except OleanDecodeError (WordView r) := do
  let (off, hdr) ← r.readObjHdr p
  if hdr.tag != 246 then
    throw (.unexpectedTag off hdr.tag "LeanArray")
  if h24 : off + 24 ≤ r.objectEnd off then
    have hSz := r.objectEnd_le_size off
    let sz  := r.rdU64LeSafe (off + 8) (by omega)
    let cap := r.rdU64LeSafe (off + 16) (by omega)
    if sz.toNat > cap.toNat then
      throw (.invalidArray off)
    if hPay : off + 24 + 8 * sz.toNat ≤ r.objectEnd off then
      return ⟨off + 24, sz.toNat, by omega⟩
    else
      throw (.invalidArray off)
  else
    throw (.invalidArray off)

def readArray (r : OleanRegion) (p : UInt64) : Except OleanDecodeError (List UInt64) := do
  return (← r.arrayView p).toList

private theorem readU64List_eq (r : OleanRegion) (b n : Nat)
    (h : b + 8*n ≤ r.bin.size) (acc : List UInt64) :
    readU64ListAux r b n h acc = readU64ListAux r b n h [] ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [readU64ListAux]
    rw [ih _ (_ :: acc), ih _ [_], List.append_assoc]
    rfl

theorem WordView.length {r : OleanRegion} (v : WordView r) : v.toList.length = v.size := by
  obtain ⟨b,n,h⟩ := v
  change (readU64ListAux r b n h []).length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readU64ListAux,readU64List_eq]
    simp [ih]

theorem WordView.get_eq {r : OleanRegion} (v : WordView r) (i : Nat) (hi : i < v.size) :
    v.toList[i]? = some (v.get i hi) := by
  obtain ⟨b,n,h⟩ := v
  change i < n at hi
  change (readU64ListAux r b n h [])[i]? = some (r.rdU64LeSafe (b+8*i) (by omega))
  induction n with
  | zero => omega
  | succ n ih =>
    have hb : b+8*n ≤ r.bin.size := by omega
    have len : (readU64ListAux r b n hb []).length = n :=
      WordView.length (r := r) ⟨b,n,hb⟩
    rw [readU64ListAux,readU64List_eq]
    by_cases hl : i < n
    · rw [List.getElem?_append_left (by omega)]
      exact ih hb hl
    · have : i = n := by omega
      subst i
      rw [List.getElem?_append_right (by omega),len,Nat.sub_self]
      rfl

private def copySliceAux (r : OleanRegion) (start : Nat) :
    (rem : Nat) → (h : start + rem ≤ r.bin.size) → List UInt8 → List UInt8
  | 0, _, acc => acc
  | rem + 1, h, acc =>
    let b := r.rdU8Safe (start + rem) (by omega)
    copySliceAux r start rem (by omega) (b :: acc)

private def isContByte (b : UInt8) : Bool := (b &&& 0xC0) == 0x80

/-- Pure structural RFC-3629 UTF-8 decoder (`0` `WellFounded.fix`, kernel-reducible). -/
private def decodeUtf8Aux : List UInt8 → List Char → Option String
  | [], revAcc => some (String.ofList revAcc.reverse)
  | b0 :: rest, revAcc =>
    let n0 := b0.toNat
    if n0 < 0x80 then
      decodeUtf8Aux rest (Char.ofNat n0 :: revAcc)
    else if 0xC2 ≤ n0 && n0 ≤ 0xDF then
      match rest with
      | b1 :: rest' =>
        if isContByte b1 then
          let cp := ((n0 - 0xC0) * 64) + (b1.toNat - 0x80)
          decodeUtf8Aux rest' (Char.ofNat cp :: revAcc)
        else none
      | _ => none
    else if 0xE0 ≤ n0 && n0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: rest' =>
        if isContByte b1 && isContByte b2 then
          let cp := ((n0 - 0xE0) * 4096) + ((b1.toNat - 0x80) * 64) + (b2.toNat - 0x80)
          if 0x800 ≤ cp && !(0xD800 ≤ cp && cp ≤ 0xDFFF) then
            decodeUtf8Aux rest' (Char.ofNat cp :: revAcc)
          else none
        else none
      | _ => none
    else if 0xF0 ≤ n0 && n0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        if isContByte b1 && isContByte b2 && isContByte b3 then
          let cp := ((n0 - 0xF0) * 262144) + ((b1.toNat - 0x80) * 4096) +
                    ((b2.toNat - 0x80) * 64) + (b3.toNat - 0x80)
          if 0x10000 ≤ cp && cp ≤ 0x10FFFF then
            decodeUtf8Aux rest' (Char.ofNat cp :: revAcc)
          else none
        else none
      | _ => none
    else none

/-- Decode a `LeanString` (`tag == 249`), verifying NUL termination, capacity, bounds, and UTF-8. -/
private def stringAt (r : OleanRegion) (off : Nat) : Except OleanDecodeError String := do
  let hdr ← r.headerAt off
  if hdr.tag != 249 then
    throw (.unexpectedTag off hdr.tag "LeanString")
  if h32 : off + 32 ≤ r.objectEnd off then
    have hSz := r.objectEnd_le_size off
    let sz  := r.rdU64LeSafe (off + 8) (by omega)
    let cap := r.rdU64LeSafe (off + 16) (by omega)
    if hMin : 1 ≤ sz.toNat then
      if sz.toNat > cap.toNat then
        throw (.invalidString off)
      if hPay : off + 32 + sz.toNat ≤ r.objectEnd off then
        let nul := r.rdU8Safe (off + 32 + (sz.toNat - 1)) (by omega)
        if nul != 0 then
          throw (.invalidString off)
        if r.bin.size ≥ 8192 then
          let some value := String.fromUTF8? (r.bin.extract (off+32) (off+32+sz.toNat-1))
            | throw (.invalidUtf8 off)
          return value
        let rawBytes := copySliceAux r (off + 32) (sz.toNat - 1) (by omega) []
        match decodeUtf8Aux rawBytes [] with
        | some s => return s
        | none   => throw (.invalidUtf8 off)
      else
        throw (.invalidString off)
    else
      throw (.invalidString off)
  else
    throw (.invalidString off)

def readString (r : OleanRegion) (p : UInt64) : Except OleanDecodeError String := do
  r.stringAt (← r.relocatePtr p)

private def foldLimbsAux (r : OleanRegion) (baseOff : Nat) :
    (rem : Nat) → (h : baseOff + 8 * rem ≤ r.bin.size) → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, h, acc =>
    let limb := r.rdU64LeSafe (baseOff + 8 * rem) (by omega)
    foldLimbsAux r baseOff rem (by omega) (acc * 2 ^ 64 + limb.toNat)

/-- Decode a `Nat`: either a tagged scalar `(p &&& 1) == 1 → p >>> 1` or a non-negative `LeanMPZ` (`tag == 250`). -/
def readNat (r : OleanRegion) (p : UInt64) : Except OleanDecodeError Nat := do
  if (p &&& 1) == 1 then
    return (p >>> 1).toNat
  let (off, hdr) ← r.readObjHdr p
  if hdr.tag != 250 then
    throw (.unexpectedTag off hdr.tag "Nat/LeanMPZ")
  if h24 : off + 24 ≤ r.objectEnd off then
    have hSz := r.objectEnd_le_size off
    let mpAlloc := r.rdU32LeSafe (off + 8) (by omega)
    let mpSize  := r.rdU32LeSafe (off + 12) (by omega)
    let mpDPtr  := r.rdU64LeSafe (off + 16) (by omega)
    -- Sign bit (bit 31) set means negative `mp_size` or corrupt `mp_alloc`; refuse for `Nat`.
    if mpAlloc.toNat ≥ 2 ^ 31 || mpSize.toNat ≥ 2 ^ 31 || mpSize.toNat > mpAlloc.toNat then
      throw (.invalidMpz off)
    if mpSize == 0 then
      return 0
    let limbCount := mpSize.toNat
    let limbOff ← r.relocatePtr mpDPtr
    have hLimbEnd := r.objectEnd_le_size limbOff
    if hLimbs : limbOff + 8 * limbCount ≤ r.objectEnd limbOff then
      return foldLimbsAux r limbOff limbCount (by omega) 0
    else
      throw (.invalidMpz off)
  else
    throw (.invalidMpz off)

end OleanRegion

-- Large files use mutable-when-unique offset maps. Kernel fixtures stay
-- on the structurally reducible trie. Both use checked file offsets.
inductive Memo (α : Type) where
  | tree (m : NatTrie α)
  | hashed (m : Std.HashMap Nat α)
  deriving Inhabited

private def Memo.lookup {α} (m : Memo α) (key : Nat) : Option α :=
  match m with
  | .tree t => t.lookup key
  | .hashed t => t[key]?

private def Memo.insert {α} (m : Memo α) (key : Nat) (x : α) : Memo α :=
  match m with
  | .tree t => .tree (t.insert key x)
  | .hashed t => .hashed (t.insert key x)

-- Short paths avoid allocating a trie spine per recursion edge. Promote
-- deep paths once to keep bounded lookup on adversarially nested input.
private inductive Path where
  | empty
  | short (ks : List Nat)
  | long (ks : NatTrie Unit)

private def Path.contains (p : Path) (k : Nat) : Bool :=
  match p with
  | .empty => false
  | .short xs => xs.contains k
  | .long t => t.contains k

private def Path.push (p : Path) (k : Nat) : Path :=
  match p with
  | .empty => .short [k]
  | .short xs =>
    if xs.length < 32 then .short (k::xs)
    else .long ((k::xs).foldl (fun t i => t.insert i ()) NatTrie.empty)
  | .long t => .long (t.insert k ())

/-- Memoization tables for linear-time decoding of shared compacted DAGs. -/
structure DecodeCache where
  names  : Memo KName := .tree .empty
  levels : Memo KLevel := .tree .empty
  exprs  : Memo ConePrune.Expr := .tree .empty
  strs   : Memo String := .tree .empty
  -- One dependency DAG per expression root, including memo hits.
  refs : List ConePrune.Plan := []
  deriving Inhabited

/-- Fresh for each file, never shared between address spaces. The
structural trie remains the default for kernel-reduced fixtures. -/
@[inline] private def DecodeCache.forFile : DecodeCache :=
  ⟨.hashed {}, .hashed {}, .hashed {}, .hashed {}, []⟩

/-- Iota-strict state+error monad for `.olean` DAG decoding (`0` `StateT` WHNF blowup). -/
structure OleanM (α : Type) where
  run : DecodeCache → Except OleanDecodeError (α × DecodeCache)

private instance : Monad OleanM where
  pure a := ⟨fun c => .ok (a, c)⟩
  bind m f := ⟨fun c =>
    match m.run c with
    | .ok (a, ⟨ns, ls, es, ss, refs⟩) => (f a).run ⟨ns, ls, es, ss, refs⟩
    | .error err => .error err⟩

private instance : MonadExceptOf OleanDecodeError OleanM where
  throw err := ⟨fun _ => .error err⟩
  tryCatch m h := ⟨fun c =>
    match m.run c with
    | .ok res => .ok res
    | .error err => (h err).run c⟩

private def liftOlean {α : Type} (x : Except OleanDecodeError α) : OleanM α :=
  ⟨fun c => match x with | .ok a => .ok (a, c) | .error e => .error e⟩

private def getCache : OleanM DecodeCache := ⟨fun c => .ok (c, c)⟩
private def modifyCache (f : DecodeCache → DecodeCache) : OleanM Unit := ⟨fun c => .ok ((), f c)⟩

-- Probe by the full aligned address before re-reading a header. An
-- entry is installed only after validation, and never crosses regions.
-- Testing alignment before division prevents forged low bits from
-- aliasing a memoized pointer.
@[inline] private def cachedAt? {α} (m : Memo α) (p : UInt64) (pos : Option Nat) : Option α :=
  if p &&& 7 != 0 then none
  else pos.bind fun off => m.lookup (off / 8)

@[inline] private def cached? {α} (m : Memo α) (r : OleanRegion) (p : UInt64) : Option α :=
  cachedAt? m p (r.resolveOffset p)

private theorem cached_invalid_ptr {α} (m : Memo α) (r : OleanRegion) (p : UInt64)
    (bad : r.resolveOffset p = none) : cached? m r p = none := by
  simp [cached?, cachedAt?, bad]

private theorem cached_unaligned {α} (m : Memo α) (r : OleanRegion) (p : UInt64)
    (bad : p &&& 7 ≠ 0) : cached? m r p = none := by
  simp [cached?, cachedAt?, bad]

/-- Keep the region lookup result across the cache probe. A miss still
    passes the full relocation checks before any payload is accessed. -/
private def readSymbolString (r : OleanRegion) (p : UInt64) (cache : DecodeCache) :
    Except OleanDecodeError (String × DecodeCache) := do
  let pos := r.resolveOffset p
  if let some s := cachedAt? cache.strs p pos then return (s,cache)
  let off ← r.checkedOffset p pos
  let s ← r.stringAt off
  return (s,{cache with strs := cache.strs.insert (off / 8) s})

@[inline] private def decodeStringCached (r : OleanRegion) (p : UInt64) : OleanM String :=
  ⟨readSymbolString r p⟩

/-- Carry the decoder state explicitly through name prefixes, avoiding
    a fresh stack of monadic closures for every slot in a module. -/
private def readSymbol (r : OleanRegion) :
    Nat → Path → UInt64 → DecodeCache → Except OleanDecodeError (KName × DecodeCache)
  | 0, _, p, _ => .error (.fuelExhausted p.toNat)
  | fuel + 1, visiting, p, cache => do
    if (p &&& 1) == 1 then
      let v := (p >>> 1).toNat
      if v == 0 then return (.anonymous,cache)
      else throw (.unexpectedScalar v "Name")
    let pos := r.resolveOffset p
    if let some result := cachedAt? cache.names p pos then return (result,cache)
    let off ← r.checkedOffset p pos
    let key := off / 8
    let c ← r.checkedCtor off (← r.headerAt off) "Name"
    if visiting.contains key then throw (.cyclicPointer p)
    let (nm,cache) ←
      if c.hdr.tag == 0 then
        if c.hdr.other == 0 then pure (KName.anonymous,cache)
        else throw (.badCtorArity c.off c.hdr.other.toNat 0 "Name.anonymous")
      else if c.hdr.tag == 1 || c.hdr.tag == 2 then
        if c.hdr.other != 2 then
          throw (.badCtorArity c.off c.hdr.other.toNat 2 (if c.hdr.tag == 1 then "Name.str" else "Name.num"))
        let p0 ← r.ctorObjPtr c 0
        let p1 ← r.ctorObjPtr c 1
        let (pre,cache) ← readSymbol r fuel (visiting.push key) p0 cache
        if c.hdr.tag == 1 then
          let (s,cache) ← readSymbolString r p1 cache
          pure (.str pre s,cache)
        else
          pure (.num pre (← r.readNat p1),cache)
      else throw (.unexpectedTag c.off c.hdr.tag "Name")
    return (nm,{cache with names := cache.names.insert key nm})

@[inline] private def decodeName (r : OleanRegion) (fuel : Nat) (visiting : Path)
    (p : UInt64) : OleanM KName :=
  ⟨readSymbol r fuel visiting p⟩

private def decodeLevel (r : OleanRegion) : Nat → Path → UInt64 → OleanM KLevel
  | 0, _, p => throw (.fuelExhausted p.toNat)
  | fuel + 1, visiting, p => do
    if (p &&& 1) == 1 then
      let v := (p >>> 1).toNat
      if v == 0 then return .zero
      else throw (.unexpectedScalar v "Level")
    if let some result := cached? (← getCache).levels r p then return result
    let c ← liftOlean (r.readCtor p "Level")
    let key := c.off / 8
    if visiting.contains key then
      throw (.cyclicPointer p)
    let vis' := visiting.push key
    let lvl ←
      if c.hdr.tag == 0 then
        if c.hdr.other == 0 then pure KLevel.zero
        else throw (.badCtorArity c.off c.hdr.other.toNat 0 "Level.zero")
      else if c.hdr.tag == 1 then
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Level.succ")
        pure (.succ (← decodeLevel r fuel vis' (← liftOlean (r.ctorObjPtr c 0))))
      else if c.hdr.tag == 2 then
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Level.max")
        let a ← decodeLevel r fuel vis' (← liftOlean (r.ctorObjPtr c 0))
        let b ← decodeLevel r fuel vis' (← liftOlean (r.ctorObjPtr c 1))
        pure (.max a b)
      else if c.hdr.tag == 3 then
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Level.imax")
        let a ← decodeLevel r fuel vis' (← liftOlean (r.ctorObjPtr c 0))
        let b ← decodeLevel r fuel vis' (← liftOlean (r.ctorObjPtr c 1))
        pure (.imax a b)
      else if c.hdr.tag == 4 then
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Level.param")
        pure (.param (← decodeName r fuel .empty (← liftOlean (r.ctorObjPtr c 0))))
      else if c.hdr.tag == 5 then
        throw (.unsupportedMVar c.off)
      else
        throw (.unexpectedTag c.off c.hdr.tag "Level")
    modifyCache fun cache => { cache with levels := cache.levels.insert key lvl }
    return lvl

private def decodeList {α : Type} (r : OleanRegion) (elemFn : UInt64 → OleanM α) :
    Nat → Path → UInt64 → List α → OleanM (List α)
  | 0, _, p, _ => throw (.fuelExhausted p.toNat)
  | fuel + 1, visiting, p, revAcc => do
    if (p &&& 1) == 1 then
      let v := (p >>> 1).toNat
      if v == 0 then return revAcc.reverse
      else throw (.unexpectedScalar v "List")
    let c ← liftOlean (r.readCtor p "List")
    let key := c.off / 8
    if visiting.contains key then
      throw (.cyclicPointer p)
    let vis' := visiting.push key
    if c.hdr.tag == 0 then
      if c.hdr.other == 0 then return revAcc.reverse
      else throw (.badCtorArity c.off c.hdr.other.toNat 0 "List.nil")
    else if c.hdr.tag == 1 then
      if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "List.cons")
      let hd ← elemFn (← liftOlean (r.ctorObjPtr c 0))
      decodeList r elemFn fuel vis' (← liftOlean (r.ctorObjPtr c 1)) (hd :: revAcc)
    else
      throw (.unexpectedTag c.off c.hdr.tag "List")

private def decodeLiteral (r : OleanRegion) (p : UInt64) : OleanM KLit := do
  let c ← liftOlean (r.readCtor p "Literal")
  if c.hdr.tag == 0 then
    if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Literal.natVal")
    return .natVal (← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr c 0))))
  else if c.hdr.tag == 1 then
    if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Literal.strVal")
    return .strVal (← decodeStringCached r (← liftOlean (r.ctorObjPtr c 0)))
  else
    throw (.unexpectedTag c.off c.hdr.tag "Literal")

/-- Thread the file-local cache through recursive calls directly. The
expression and its reference DAG must enter the cache together, and
only after all children have validated. -/
private def readNode (r : OleanRegion) (maxFuel : Nat) :
    Nat → Path → UInt64 → DecodeCache → Except OleanDecodeError (ConePrune.Expr × DecodeCache)
  | 0, _, p, _ => .error (.fuelExhausted p.toNat)
  | fuel + 1, visiting, p, cache => do
    let pos := r.resolveOffset p
    if let some result := cachedAt? cache.exprs p pos then return (result,cache)
    let off ← r.checkedOffset p pos
    let key := off / 8
    let c ← r.checkedCtor off (← r.headerAt off) "Expr"
    if visiting.contains key then throw (.cyclicPointer p)
    let vis' := visiting.push key
    let (expr,cache) ←
      match c.hdr.tag with
      | 0 =>
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Expr.bvar")
        let n ← r.readNat (← r.ctorObjPtr c 0)
        pure (ConePrune.atom (.bvar n),cache)
      | 1 =>
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Expr.fvar")
        let (n,cache) ← readSymbol r maxFuel .empty (← r.ctorObjPtr c 0) cache
        pure (ConePrune.atom (.fvar n),cache)
      | 2 =>
        throw (.unsupportedMVar c.off)
      | 3 =>
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Expr.sort")
        let (u,cache) ← (decodeLevel r maxFuel .empty (← r.ctorObjPtr c 0)).run cache
        pure (ConePrune.atom (.sort u),cache)
      | 4 =>
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Expr.const")
        let (nm,cache) ← readSymbol r maxFuel .empty (← r.ctorObjPtr c 0) cache
        let (us,cache) ← (decodeList r (decodeLevel r maxFuel .empty) maxFuel .empty (← r.ctorObjPtr c 1) []).run cache
        pure (ConePrune.atom (.const nm us),cache)
      | 5 =>
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Expr.app")
        let (fn,cache) ← readNode r maxFuel fuel vis' (← r.ctorObjPtr c 0) cache
        let (arg,cache) ← readNode r maxFuel fuel vis' (← r.ctorObjPtr c 1) cache
        pure (ConePrune.app p fn arg,cache)
      | 6 | 7 =>
        if c.hdr.other != 3 then
          throw (.badCtorArity c.off c.hdr.other.toNat 3 (if c.hdr.tag == 6 then "Expr.lam" else "Expr.forallE"))
        let (nm,cache) ← readSymbol r maxFuel .empty (← r.ctorObjPtr c 0) cache
        let (ty,cache) ← readNode r maxFuel fuel vis' (← r.ctorObjPtr c 1) cache
        let (bd,cache) ← readNode r maxFuel fuel vis' (← r.ctorObjPtr c 2) cache
        let ctor := if c.hdr.tag == 6 then KExpr.lam nm else KExpr.forallE nm
        pure (ConePrune.binder p ctor ty bd,cache)
      | 8 =>
        if c.hdr.other != 4 then throw (.badCtorArity c.off c.hdr.other.toNat 4 "Expr.letE")
        let (nm,cache) ← readSymbol r maxFuel .empty (← r.ctorObjPtr c 0) cache
        let (ty,cache) ← readNode r maxFuel fuel vis' (← r.ctorObjPtr c 1) cache
        let (vl,cache) ← readNode r maxFuel fuel vis' (← r.ctorObjPtr c 2) cache
        let (bd,cache) ← readNode r maxFuel fuel vis' (← r.ctorObjPtr c 3) cache
        pure (ConePrune.binding p nm ty vl bd,cache)
      | 9 =>
        if c.hdr.other != 1 then throw (.badCtorArity c.off c.hdr.other.toNat 1 "Expr.lit")
        let (lit,cache) ← (decodeLiteral r (← r.ctorObjPtr c 0)).run cache
        pure (ConePrune.atom (.lit lit),cache)
      | 10 =>
        if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "Expr.mdata")
        readNode r maxFuel fuel vis' (← r.ctorObjPtr c 1) cache
      | 11 =>
        if c.hdr.other != 3 then throw (.badCtorArity c.off c.hdr.other.toNat 3 "Expr.proj")
        let (snm,cache) ← readSymbol r maxFuel .empty (← r.ctorObjPtr c 0) cache
        let idx ← r.readNat (← r.ctorObjPtr c 1)
        let (se,cache) ← readNode r maxFuel fuel vis' (← r.ctorObjPtr c 2) cache
        pure (ConePrune.projection p snm idx se,cache)
      | otherTag => throw (.unexpectedTag c.off otherTag "Expr")
    return (expr,{cache with exprs := cache.exprs.insert key expr})

private def decodeExpr (r : OleanRegion) (maxFuel fuel : Nat) (path : Path) (p : UInt64) : OleanM KExpr :=
  ⟨fun initial => do
    let (e,cache) ← readNode r maxFuel fuel path p initial
    return (e.term,{cache with refs := e.deps :: cache.refs})⟩

structure DecodedConstVal where
  name        : KName
  levelParams : List KName
  type        : KExpr

private def decodeConstantVal (r : OleanRegion) (maxFuel : Nat) (p : UInt64) : OleanM DecodedConstVal := do
  let c ← liftOlean (r.readCtor p "ConstantVal")
  if c.hdr.tag != 0 then throw (.unexpectedTag c.off c.hdr.tag "ConstantVal")
  if c.hdr.other != 3 then throw (.badCtorArity c.off c.hdr.other.toNat 3 "ConstantVal")
  let nm  ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr c 0))
  let lps ← decodeList r (decodeName r maxFuel .empty) maxFuel .empty (← liftOlean (r.ctorObjPtr c 1)) []
  let ty  ← decodeExpr r maxFuel maxFuel .empty (← liftOlean (r.ctorObjPtr c 2))
  return ⟨nm, lps, ty⟩

private def decodeRecRule (r : OleanRegion) (maxFuel : Nat) (p : UInt64) : OleanM KRecRule := do
  let c ← liftOlean (r.readCtor p "RecursorRule")
  if c.hdr.tag != 0 then throw (.unexpectedTag c.off c.hdr.tag "RecursorRule")
  if c.hdr.other != 3 then throw (.badCtorArity c.off c.hdr.other.toNat 3 "RecursorRule")
  let ctorNm ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr c 0))
  let nf     ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr c 1)))
  let rhs    ← decodeExpr r maxFuel maxFuel .empty (← liftOlean (r.ctorObjPtr c 2))
  return { ctor := ctorNm, nfields := nf, rhs }

inductive DecodedConstant where
  | axiomInfo  (cv : DecodedConstVal)
  | defnInfo   (cv : DecodedConstVal) (val : KExpr) (safety : UInt8)
  | thmInfo    (cv : DecodedConstVal) (val : KExpr)
  | thmSignature (cv : DecodedConstVal)
  | opaqueInfo (cv : DecodedConstVal) (val : KExpr)
  | quotInfo   (cv : DecodedConstVal) (kind : KQuotKind)
  | inductInfo (iv : KIndTypeVal)
  | ctorInfo   (cv : KCtorVal)
  | recInfo    (rv : KRecVal)

def decodeConstantInfo (r : OleanRegion) (maxFuel : Nat) (p : UInt64) : OleanM DecodedConstant := do
  let ci ← liftOlean (r.readCtor p "ConstantInfo")
  if ci.hdr.other != 1 then throw (.badCtorArity ci.off ci.hdr.other.toNat 1 "ConstantInfo")
  let valPtr ← liftOlean (r.ctorObjPtr ci 0)
  match ci.hdr.tag with
  | 0 =>
    let v ← liftOlean (r.readCtor valPtr "AxiomVal")
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "AxiomVal")
    if v.hdr.other != 1 then throw (.badCtorArity v.off v.hdr.other.toNat 1 "AxiomVal")
    let cv ← decodeConstantVal r maxFuel (← liftOlean (r.ctorObjPtr v 0))
    return .axiomInfo cv
  | 1 =>
    let v ← liftOlean (r.readCtor valPtr "DefinitionVal")
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "DefinitionVal")
    if v.hdr.other != 4 then throw (.badCtorArity v.off v.hdr.other.toNat 4 "DefinitionVal")
    let cv  ← decodeConstantVal r maxFuel (← liftOlean (r.ctorObjPtr v 0))
    let val ← decodeExpr r maxFuel maxFuel .empty (← liftOlean (r.ctorObjPtr v 1))
    let safety ← liftOlean (r.ctorScalarByte v 0)
    if safety > 2 then throw (.unexpectedTag v.off safety "DefinitionSafety")
    return .defnInfo cv val safety
  | 2 =>
    let v ← liftOlean (r.readCtor valPtr "TheoremVal")
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "TheoremVal")
    if v.hdr.other != 3 then throw (.badCtorArity v.off v.hdr.other.toNat 3 "TheoremVal")
    let cv  ← decodeConstantVal r maxFuel (← liftOlean (r.ctorObjPtr v 0))
    let val ← decodeExpr r maxFuel maxFuel .empty (← liftOlean (r.ctorObjPtr v 1))
    return .thmInfo cv val
  | 3 =>
    let v ← liftOlean (r.readCtor valPtr "OpaqueVal")
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "OpaqueVal")
    if v.hdr.other != 3 then throw (.badCtorArity v.off v.hdr.other.toNat 3 "OpaqueVal")
    let cv  ← decodeConstantVal r maxFuel (← liftOlean (r.ctorObjPtr v 0))
    let val ← decodeExpr r maxFuel maxFuel .empty (← liftOlean (r.ctorObjPtr v 1))
    return .opaqueInfo cv val
  | 4 =>
    let v ← liftOlean (r.readCtor valPtr "QuotVal")
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "QuotVal")
    if v.hdr.other != 1 then throw (.badCtorArity v.off v.hdr.other.toNat 1 "QuotVal")
    let cv ← decodeConstantVal r maxFuel (← liftOlean (r.ctorObjPtr v 0))
    let b  ← liftOlean (r.ctorScalarByte v 0)
    let qk ← match b with
      | 0 => pure KQuotKind.type
      | 1 => pure KQuotKind.ctor
      | 2 => pure KQuotKind.lift
      | 3 => pure KQuotKind.ind
      | other => throw (.unexpectedTag v.off other "QuotKind")
    return .quotInfo cv qk
  | 5 =>
    let v ← liftOlean (r.readCtor valPtr "InductiveVal")
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "InductiveVal")
    if v.hdr.other != 6 then throw (.badCtorArity v.off v.hdr.other.toNat 6 "InductiveVal")
    if v.scalarLen < 3 then throw (.badScalarSize v.off v.scalarLen 3 "InductiveVal")
    let cv     ← decodeConstantVal r maxFuel (← liftOlean (r.ctorObjPtr v 0))
    let nPar   ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 1)))
    let nIdx   ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 2)))
    let allNms ← decodeList r (decodeName r maxFuel .empty) maxFuel .empty (← liftOlean (r.ctorObjPtr v 3)) []
    let ctors  ← decodeList r (decodeName r maxFuel .empty) maxFuel .empty (← liftOlean (r.ctorObjPtr v 4)) []
    let nNest  ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 5)))
    let isRec  := (← liftOlean (r.ctorScalarByte v 0)) != 0
    return .inductInfo {
      name := cv.name, levelParams := cv.levelParams, type := cv.type,
      all := allNms, ctors := ctors,
      numParams := nPar, numIndices := nIdx,
      isRec := isRec, numNested := nNest }
  | 6 =>
    let v ← liftOlean (r.readCtor valPtr "ConstructorVal")
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "ConstructorVal")
    if v.hdr.other != 5 then throw (.badCtorArity v.off v.hdr.other.toNat 5 "ConstructorVal")
    let cv     ← decodeConstantVal r maxFuel (← liftOlean (r.ctorObjPtr v 0))
    let indNm  ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr v 1))
    let cidx   ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 2)))
    let nPar   ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 3)))
    let nFlds  ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 4)))
    return .ctorInfo {
      name := cv.name, levelParams := cv.levelParams, type := cv.type,
      induct := indNm, cidx := cidx, numParams := nPar, numFields := nFlds }
  | 7 =>
    let v ← liftOlean (r.readCtor valPtr "RecursorVal")
    if v.hdr.tag != 0 then throw (.unexpectedTag v.off v.hdr.tag "RecursorVal")
    if v.hdr.other != 7 then throw (.badCtorArity v.off v.hdr.other.toNat 7 "RecursorVal")
    if v.scalarLen < 2 then throw (.badScalarSize v.off v.scalarLen 2 "RecursorVal")
    let cv     ← decodeConstantVal r maxFuel (← liftOlean (r.ctorObjPtr v 0))
    let allNms ← decodeList r (decodeName r maxFuel .empty) maxFuel .empty (← liftOlean (r.ctorObjPtr v 1)) []
    let nPar   ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 2)))
    let nIdx   ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 3)))
    let nMot   ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 4)))
    let nMin   ← liftOlean (r.readNat (← liftOlean (r.ctorObjPtr v 5)))
    let rules  ← decodeList r (decodeRecRule r maxFuel) maxFuel .empty (← liftOlean (r.ctorObjPtr v 6)) []
    let isK    := (← liftOlean (r.ctorScalarByte v 0)) != 0
    return .recInfo {
      name := cv.name, levelParams := cv.levelParams, type := cv.type,
      all := allNms, numParams := nPar, numIndices := nIdx,
      numMotives := nMot, numMinors := nMin, rules := rules, k := isK }
  | otherTag => throw (.unexpectedTag ci.off otherTag "ConstantInfo")

/-- Shared by the packed directory and the persistent catalog. Stop at
the ConstantVal pointer, before touching the TheoremVal proof field. -/
def Cursor.pullCursorConstant (r : OleanRegion) (fuel : Nat) (p : UInt64) (m : DecodeCache) :
    Except OleanDecodeError (DecodedConstant × DecodeCache) := do
  let c ← r.readCtor p "ConstantInfo"
  if c.hdr.tag == 2 then
    if c.hdr.other != 1 then throw (.invalidPointer p)
    let t ← r.readCtor (← r.ctorObjPtr c 0) "TheoremVal"
    if t.hdr.tag != 0 || t.hdr.other != 3 then throw (.invalidPointer t.off.toUInt64)
    let (cv,m) ← (decodeConstantVal r fuel (← r.ctorObjPtr t 0)).run m
    return (.thmSignature cv,m)
  (decodeConstantInfo r fuel p).run m

private def decodeConstListAux (r : OleanRegion) (maxFuel : Nat) :
    List UInt64 → List DecodedConstant → OleanM (List DecodedConstant)
  | [], revAcc => return revAcc.reverse
  | p :: rest, revAcc => do
    let dc ← decodeConstantInfo r maxFuel p
    decodeConstListAux r maxFuel rest (dc :: revAcc)

private def decodeExternEntry (r : OleanRegion) (maxFuel : Nat) (p : UInt64) :
    OleanM (Option (KName × String)) := do
  if (p &&& 1) == 1 then
    return none
  let c ← liftOlean (r.readCtor p "ExternEntry")
  if c.hdr.tag == 2 then
    if c.hdr.other != 2 then throw (.badCtorArity c.off c.hdr.other.toNat 2 "ExternEntry.standard")
    let backend ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr c 0))
    let fnName  ← decodeStringCached r (← liftOlean (r.ctorObjPtr c 1))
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

private def decodeExternAttrItemsAux (r : OleanRegion) (maxFuel : Nat) :
    List UInt64 → List (KName × String) → OleanM (List (KName × String))
  | [], revAcc => return revAcc.reverse
  | it :: rest, revAcc => do
    let pair ← liftOlean (r.readCtor it "ExternAttrItem")
    if pair.hdr.tag == 0 && pair.hdr.other.toNat >= 2 then
      let declNm ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr pair 0))
      let entries ← decodeList r (decodeExternEntry r maxFuel) maxFuel .empty (← liftOlean (r.ctorObjPtr pair 1)) []
      match pickExternSym entries with
      | some sym => decodeExternAttrItemsAux r maxFuel rest ((declNm, sym) :: revAcc)
      | none     => decodeExternAttrItemsAux r maxFuel rest revAcc
    else decodeExternAttrItemsAux r maxFuel rest revAcc

private def decodeCsimpItemsAux (r : OleanRegion) (maxFuel : Nat) :
    List UInt64 → List KCsimpRule → OleanM (List KCsimpRule)
  | [], revAcc => return revAcc.reverse
  | it :: rest, revAcc => do
    let wrap ← liftOlean (r.readCtor it "ScopedEntry")
    let innerPtr? ←
      if wrap.hdr.tag == 0 && wrap.hdr.other.toNat >= 1 then
        pure (some (← liftOlean (r.ctorObjPtr wrap 0)))
      else if wrap.hdr.tag == 1 && wrap.hdr.other.toNat >= 2 then
        pure (some (← liftOlean (r.ctorObjPtr wrap 1)))
      else pure none
    match innerPtr? with
    | none => decodeCsimpItemsAux r maxFuel rest revAcc
    | some ip =>
      let entry ← liftOlean (r.readCtor ip "CSimp.Entry")
      if entry.hdr.tag == 0 && entry.hdr.other.toNat >= 3 then
        let src ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr entry 0))
        let tgt ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr entry 1))
        let thm ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr entry 2))
        decodeCsimpItemsAux r maxFuel rest ({ srcConst := src, targetConst := tgt, proofThm := thm } :: revAcc)
      else decodeCsimpItemsAux r maxFuel rest revAcc

private def decodeOverrides (r : OleanRegion) (maxFuel : Nat) :
    List UInt64 → List (KName × KName) → OleanM (List (KName × KName))
  | [], acc => return acc.reverse
  | p :: rest, acc => do
    let pair ← liftOlean (r.readCtor p "implementedByAttr")
    if pair.hdr.tag != 0 || pair.hdr.other != 2 then
      throw (.badCtorArity pair.off pair.hdr.other.toNat 2 "implementedByAttr")
    let src ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr pair 0))
    let dst ← decodeName r maxFuel .empty (← liftOlean (r.ctorObjPtr pair 1))
    decodeOverrides r maxFuel rest ((src,dst) :: acc)

private def ruleExtension (n : KName) : Bool :=
  let ns := KName.mkStr3 "Sinter" "Elab" "Rules"
  let old := KName.num (.str (.str (.str (.mkSimple "_private") "Sinter") "Elab") "Rules") 0
  n == .str ns "sinterRuleExt" ||
    n == .str (.str (.str (.str old "Sinter") "Elab") "Rules") "registry"

private def readRuleTag (r : OleanRegion) (fuel : Nat) (p : UInt64) :
    OleanM (Option RuleTag) := do
  let wrap ← liftOlean (r.readCtor p "ScopedEntry")
  -- Namespace-scoped entries require an open scope at the use site.
  -- A standalone job can only activate global entries.
  if wrap.hdr.tag == 1 then return none
  unless wrap.hdr.tag == 0 && wrap.hdr.other == 1 do
    throw (.unexpectedTag wrap.off wrap.hdr.tag "Sinter scoped rule")
  let item ← liftOlean (r.readCtor (← liftOlean (r.ctorObjPtr wrap 0)) "Sinter rule")
  unless item.hdr.tag == 0 && item.hdr.other == 2 do
    throw (.badCtorArity item.off item.hdr.other.toNat 2 "Sinter rule")
  let name ← decodeName r fuel .empty (← liftOlean (r.ctorObjPtr item 0))
  let head ← decodeName r fuel .empty (← liftOlean (r.ctorObjPtr item 1))
  let phase ← liftOlean (r.ctorScalarByte item 0)
  let inlineFlag ← liftOlean (r.ctorScalarByte item 1)
  if phase > 2 then throw (.unexpectedTag item.off phase "Sinter phase")
  if inlineFlag > 1 then throw (.unexpectedTag item.off inlineFlag "Sinter inline flag")
  return some ⟨name,head,phase,inlineFlag == 1⟩

/-- Init's bootstrap string stubs are used by Format before the full
    string library is available. Follow their Lean implementations as
    operational edges so demand loading and the usual telescope check
    apply. Never erase an opaque stub's Inhabited placeholder. -/
private def stringImplementation? (n : KName) (sym : String) : Option KName := do
  let .str (.str (.str .anonymous "String") "Internal") method := n | none
  match method, sym with
  | "pushn", "lean_string_pushn" | "posOf", "lean_string_posof"
  | "offsetOfPos", "lean_string_offsetofpos" | "isEmpty", "lean_string_isempty"
  | "intercalate", "lean_string_intercalate" | "foldl", "lean_string_foldl" =>
    return .mkStr3 "String" "Internal" (method ++ "Impl")
  | "next", "lean_string_utf8_next" | "extract", "lean_string_utf8_extract"
  | "atEnd", "lean_string_utf8_at_end" | "get", "lean_string_utf8_get" =>
    return .str (.mkStr3 "String" "Pos" "Raw") method
  | _, _ => none

private def decodeModuleEntries (r : OleanRegion) (maxFuel : Nat) (entriesArrPtr : UInt64)
    (compileRules := true) :
    OleanM (List (KName × String) × List KCsimpRule × List (KName × KName) × List RuleTag) :=
  ⟨fun initial => do
    let extPairs ← r.arrayView entriesArrPtr
    let mut cache := initial
    let mut externs := []
    let mut rules := []
    let mut impl := []
    let mut tags := []
    for h : i in [:extPairs.size] do
      let pair ← r.readCtor (extPairs.get i h.upper) "ModuleData.entry"
      if pair.hdr.tag != 0 then throw (.unexpectedTag pair.off pair.hdr.tag "ModuleData.entry")
      if pair.hdr.other < 2 then continue
      let (nm,next) ← readSymbol r maxFuel .empty (← r.ctorObjPtr pair 0) cache
      cache := next
      let items := fun _ : Unit => do r.readArray (← r.ctorObjPtr pair 1)
      if nm == KName.mkStr2 "Lean" "externAttr" then
        let (xs,next) ← (decodeExternAttrItemsAux r maxFuel (← items ()) []).run cache
        externs := externs ++ xs
        cache := next
      else if compileRules && nm == KName.str (KName.mkStr3 "Lean" "Compiler" "CSimp") "ext" then
        let (xs,next) ← (decodeCsimpItemsAux r maxFuel (← items ()) []).run cache
        rules := rules ++ xs
        cache := next
      else if nm == KName.mkStr3 "Lean" "Compiler" "implementedByAttr" then
        let (xs,next) ← (decodeOverrides r maxFuel (← items ()) []).run cache
        impl := impl ++ xs
        cache := next
      else if ruleExtension nm then
        let (xs,next) ← ((← items ()).filterMapM (readRuleTag r maxFuel)).run cache
        tags := tags ++ xs
        cache := next
    for (n,sym) in externs do
      if let some target := stringImplementation? n sym then
        unless impl.any (·.1 == n) do impl := (n,target) :: impl
    return ((externs,rules,impl,tags),cache)⟩

private def insertCtorByCidx (c : KCtorVal) : List KCtorVal → List KCtorVal
  | [] => [c]
  | x :: xs => if c.cidx ≤ x.cidx then c :: x :: xs else x :: insertCtorByCidx c xs

private def sortCtorsByCidx (cs : List KCtorVal) : List KCtorVal :=
  cs.foldr insertCtorByCidx []

/-- Keep tiny tables as association lists so kernel reduction does
    not need machine hash operations. Promote once after eight inserts. -/
private inductive Table (α : Type) where
  | small (entries : List (KName × α))
  | large (entries : NameMap α)

private def Table.insert {α} (t : Table α) (k : KName) (v : α) : Table α :=
  match t with
  | .small xs =>
    if xs.length < 8 then .small ((k,v)::xs)
    else .large (xs.foldr (fun p (m : NameMap α) => m.insert p.1 p.2) {} |>.insert k v)
  | .large m => .large (m.insert k v)

private def Table.lookup {α} (t : Table α) (k : KName) : Option α :=
  match t with
  | .small xs => xs.lookup k
  | .large m => m.find? k

private def Table.contains {α} (t : Table α) (k : KName) : Bool :=
  match t with
  | .small xs => (xs.lookup k).isSome
  | .large m => m.ids.contains k

/-- Group aliases with a single name probe per catalog slot. -/
private def Table.prepend {α} (t : Table (List α)) (k : KName) (v : α) : Table (List α) :=
  match t with
  | .small _ => t.insert k (v :: (t.lookup k).getD [])
  | .large m =>
    let (i,ids) := m.ids.intern k
    let vs := if i.toNat == m.values.size then m.values.push [v]
      else m.values.modify i.toNat (v :: ·)
    .large ⟨ids,vs⟩

private abbrev Names := Table Unit
private abbrev ExternIndex := Table String

/-- Keep the first metadata entry for each name. -/
private def externIndex (xs : List (KName × String)) : ExternIndex :=
  xs.foldr (fun p (m : ExternIndex) => m.insert p.1 p.2) (.small [])

private def lookupExtern (externs : ExternIndex) (nm : KName) : Option String :=
  externs.lookup nm

/-- Keep file order in each bucket, including recursors which belong
    to multiple types. Mutually recursive blocks use the original order
    across the whole block. -/
private def byName {α : Type} (xs : List α) (keys : α → List KName) :
    Table (List α) :=
  xs.foldr (fun x (index : Table (List α)) =>
    (keys x).eraseDups.foldl (fun m k => m.insert k (x :: (m.lookup k).getD [])) index) (.small [])

private def assembleKEnv (isModule : Bool) (consts : List DecodedConstant)
    (externs : ExternIndex) (csimps : List KCsimpRule) (extraThms : Names := .small []) : KEnv :=
  let allInds : List KIndTypeVal := consts.filterMap fun | .inductInfo iv => some iv | _ => none
  let allCtors : List KCtorVal   := consts.filterMap fun | .ctorInfo cv => some cv | _ => none
  let allRecs : List KRecVal     := consts.filterMap fun | .recInfo rv => some rv | _ => none
  let thmNames := consts.foldl (init := extraThms) fun m c => match c with
    | .thmInfo cv _ => m.insert cv.name ()
    | _ => m
  let unsafeNames := consts.foldl (init := (.small [] : Names)) fun m c => match c with
    | .defnInfo d _ 2 => m.insert d.name ()
    | _ => m
  let inds := byName allInds (fun iv => [iv.name])
  let ctors := byName allCtors (fun cv => [cv.induct])
  let recs := byName allRecs (·.all)
  let (indDeclsRev, _, usedRecs) := allInds.foldl
    (init := (([] : List KDecl), (.small [] : Names), (.small [] : Names)))
    fun (acc, seenInds, seenRecs) iv =>
      if seenInds.contains iv.name then (acc, seenInds, seenRecs)
      else
        let blockNames := (if iv.all.isEmpty then [iv.name] else iv.all).eraseDups
        let (bInds, cs, bRecs, seenRecs') : List KIndTypeVal × List KCtorVal × List KRecVal × Names :=
          match blockNames with
          | [n] =>
            let rs : List KRecVal := ((recs.lookup n).getD []).filter fun rv => !seenRecs.contains rv.name
            let sr' : Names := rs.foldl (fun (m : Names) (x : KRecVal) => m.insert x.name ()) seenRecs
            ((inds.lookup n).getD [], (ctors.lookup n).getD [], rs, sr')
          | _ =>
            let bi : List KIndTypeVal := blockNames.flatMap fun n => (inds.lookup n).getD []
            let bc : List KCtorVal := blockNames.flatMap fun n => (ctors.lookup n).getD []
            let (brRev, sr') := blockNames.foldl (init := (([] : List KRecVal), seenRecs)) fun (rAcc, sr) n =>
              ((recs.lookup n).getD []).foldl (init := (rAcc, sr)) fun (rAcc, (sr : Names)) (rv : KRecVal) =>
                if sr.contains rv.name then (rAcc, sr)
                else (rv :: rAcc, sr.insert rv.name ())
            (bi, bc, brRev.reverse, sr')
        let seenInds' : Names := bInds.foldl (fun (m : Names) (x : KIndTypeVal) => m.insert x.name ()) seenInds
        (.indBlock bInds (sortCtorsByCidx cs) bRecs :: acc, seenInds', seenRecs')
  let auxRecDecls : List KDecl :=
    (allRecs.filter fun rv => !usedRecs.contains rv.name).map KDecl.auxRec
  let otherDecls : List KDecl := consts.filterMap fun
    | .axiomInfo cv | .thmSignature cv => some (.axiomDecl cv.name cv.levelParams cv.type)
    | .defnInfo cv val safety =>
      if safety == 1 then some (.defn cv.name cv.levelParams cv.type val (lookupExtern externs cv.name))
      else some (.opaqueDecl cv.name cv.levelParams cv.type none)
    | .thmInfo cv val => some (.thm cv.name cv.levelParams cv.type val)
    | .opaqueInfo cv val =>
      match lookupExtern externs cv.name with
      | some sym => some (.defn cv.name cv.levelParams cv.type val (some sym))
      | none =>
        -- Lean installs an Inhabited fallback for partial declarations. It is
        -- never the operational implementation, nor a total erasure witness.
        let hidden := unsafeNames.contains (.str cv.name "_unsafe_rec")
        some (.opaqueDecl cv.name cv.levelParams cv.type (if hidden then none else some val))
    | .quotInfo cv qk => some (.quotDecl cv.name cv.levelParams cv.type qk)
    | .inductInfo _ | .ctorInfo _ | .recInfo _ => none
  -- Module-system public `.olean` files strip theorem proofs into `axiomInfo`; keep all
  -- `@[csimp]` entries on non-module `.olean`s and only proof-bearing ones on stripped modules.
  let activeCsimps :=
    if !isModule then csimps
    else csimps.filter fun r => thmNames.contains r.proofThm
  { decls := indDeclsRev.reverse ++ auxRecDecls ++ otherDecls
    csimpRules := activeCsimps }

/-- Decoded `.olean` v4 module metadata together with its typed kernel environment. -/
structure DecodedOleanModule where
  header      : OleanV4Header
  isModule    : Bool
  constCount  : Nat
  externCount : Nat
  csimpCount  : Nat
  kenv        : KEnv
  operational : OperationalBodies := {}
  deriving Repr

private structure ModuleArrays (r : OleanRegion) where
  isMod : Bool
  names : r.WordView
  infos : r.WordView
  same : names.size = infos.size

private def moduleArrays (region : OleanRegion)
    (root : OleanRegion.CompactCtor) : OleanM (ModuleArrays region) := do
  if root.hdr.tag != 0 then
    throw (.unexpectedTag root.off root.hdr.tag "ModuleData")
  if root.hdr.other != 7 then
    throw (.badCtorArity root.off root.hdr.other.toNat 7 "ModuleData")
  if root.scalarLen < 1 then
    throw (.badScalarSize root.off root.scalarLen 1 "ModuleData")
  let isMod := (← liftOlean (region.ctorScalarByte root 0)) != 0
  let cn ← liftOlean (region.arrayView (← liftOlean (region.ctorObjPtr root 1)))
  let ci ← liftOlean (region.arrayView (← liftOlean (region.ctorObjPtr root 2)))
  if h : cn.size = ci.size then return ⟨isMod, cn, ci, h⟩
  else throw (.constCountMismatch cn.size ci.size)

def finishModule (region : OleanRegion) (isMod : Bool) (count : Nat)
    (consts : List DecodedConstant) (externs : List (KName × String))
    (csimps : List KCsimpRule) (implementedBy : List (KName × KName))
    (extraThms : Names := .small []) (directives : List RuleTag := []) : DecodedOleanModule :=
  let externCount := externs.length
  let externs := externIndex externs
  let kenv := assembleKEnv isMod consts externs csimps extraThms
  let bodies := consts.filterMap fun
    | .defnInfo cv val safety =>
      if safety == 1 then none
      else some (KDecl.defn cv.name cv.levelParams cv.type val (lookupExtern externs cv.name))
    | _ => none
  {
    header := region.hdr
    isModule := isMod
    constCount := count
    externCount := externCount
    csimpCount := csimps.length
    operational := { implementedBy, bodies, directives
                     erasedTheorems := consts.filterMap fun
                       | .thmSignature d => some d.name
                       | _ => none }
    kenv := kenv }

private def decodeModuleAfterRoot (region : OleanRegion) (maxFuel : Nat)
    (root : OleanRegion.CompactCtor) : OleanM DecodedOleanModule := do
  let ⟨isMod, _, ciPtrs,_⟩ ← moduleArrays region root
  let consts ← decodeConstListAux region maxFuel ciPtrs.toList []
  let (externs, csimps, implementedBy, tags) ← decodeModuleEntries region maxFuel (← liftOlean (region.ctorObjPtr root 4))
  return finishModule region isMod ciPtrs.size consts externs csimps implementedBy (directives := tags)

/-- Decode a complete `.olean` v4 binary into `DecodedOleanModule` with proved bounds safety,
    linear-time DAG memoization, and immediate cycle refusal. -/
private def decodeWith (header : ByteArray → Option OleanV4Header) (reader : ByteReader) (bin : ByteArray) : Except OleanDecodeError DecodedOleanModule := do
  match header bin with
  | none => .error .invalidHeader
  | some hdr =>
    if 96 + hdr.payloadBytes.toNat ≤ bin.size then
      let region : OleanRegion := ⟨bin, hdr, reader, []⟩
      -- At most one distinct pointer per aligned word on a recursion path.
      let maxFuel := bin.size / 8
      let root ← region.readCtor hdr.rootObjectPtr "ModuleData"
      match (decodeModuleAfterRoot region maxFuel root).run {} with
      | .ok (res, _) => return res
      | .error err   => throw err
    else
      .error (.truncatedPayload (96 + hdr.payloadBytes.toNat) bin.size)

/-- Use direct byte loads in executable code, including self-compilation. -/
def decodeOleanModuleData (bin : ByteArray) : Except OleanDecodeError DecodedOleanModule :=
  decodeWith parseOleanV4Header directByte bin

/-- Compaction may intern the entire root in an earlier part. Check each
    pointer against only its own and already validated address windows.
    Standalone headers still require a local root. -/
def companionHeader (bin : ByteArray) (prev : List OleanV4Header) :
    Except OleanDecodeError OleanV4Header := do
  let some h := decodeHeader (bin.extract 0 104).data.toList | throw .invalidHeader
  unless h.validFields && fitsRegion h.baseAddr h.payloadBytes && bin.size == 104 + h.payloadBytes.toNat &&
      (h :: prev).any (checkCompactPtr · h.rootObjectPtr) do throw .invalidHeader
  if let last :: _ := prev then
    unless last.commit == h.commit && last.toolchain == h.toolchain &&
        last.baseAddr.toNat + 104 + last.payloadBytes.toNat ≤ h.baseAddr.toNat do
      throw .invalidHeader
  return h

private def companionRegion (pub server priv : ByteArray) : Except OleanDecodeError OleanRegion := do
  let a ← companionHeader pub []
  let b ← companionHeader server [a]
  let c ← companionHeader priv [b,a]
  return ⟨pub ++ server ++ priv, c, directByte, [(a,0),(b,pub.size),(c,pub.size + server.size)]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
/-- A header-only sibling may reuse a prior root but never a later one,
    a misaligned address or a word in the predecessor's header. -/
theorem tooth_companion_roots :
    let make := fun p => encodeOleanV4Header { smallHeader with
      baseAddr := smallHeader.baseAddr + 65536, payloadBytes := 8, rootObjectPtr := p } ++
      ByteArray.mk ⟨List.replicate 8 0⟩
    let accepts := fun p => (companionHeader (make p) [smallHeader]).isOk
    accepts smallHeader.rootObjectPtr = true ∧
    (parseOleanV4Header (make smallHeader.rootObjectPtr)).isNone = true ∧
    accepts (smallHeader.rootObjectPtr + 1) = false ∧
    accepts (smallHeader.baseAddr + 96) = false ∧
    accepts (smallHeader.rootObjectPtr + 131072) = false := by decide +kernel

/-- Decode the private ModuleData using the exact companion regions.
    The files remain unmodified and address gaps allocate no memory. -/
def decodeOleanParts (pub server priv : ByteArray) : Except OleanDecodeError DecodedOleanModule := do
  let region ← companionRegion pub server priv
  let c := region.hdr
  let bytes := region.bin
  let root ← region.readCtor c.rootObjectPtr "ModuleData"
  match (decodeModuleAfterRoot region (bytes.size / 8) root).run {} with
  | .error err => throw err
  | .ok (m,_) => return m

/-- Primary total, proved-bounds-safe `.olean` v4 compacted object-graph decoder into `KEnv`. -/
def decodeOleanToKEnv (bin : ByteArray) : Except OleanDecodeError KEnv :=
  (decodeOleanModuleData bin).map (·.kenv)

/-- Kernel normalization of large concrete samples can share one packed
    numeral instead of reducing many independent traversals of a list. -/
def decodePacked (bin : ByteArray) : Except OleanDecodeError KEnv :=
  (decodeWith parseArrayHeader OleanRegion.packedRead bin).map (·.kenv)

theorem decodePacked_eq : decodeOleanToKEnv = decodePacked := by
  funext b
  unfold decodeOleanToKEnv decodeOleanModuleData decodePacked
  rw [OleanRegion.rdU8Safe_eq, parsePrefix_eq]

private def insertNonAxiomNames (m : Names) : KDecl → Names
  | .axiomDecl ..     => m
  | .defn nm ..       => m.insert nm ()
  | .thm nm ..        => m.insert nm ()
  | .auxRec rv        => m.insert rv.name ()
  | .quotDecl nm ..   => m.insert nm ()
  | .opaqueDecl nm .. => m.insert nm ()
  | .indBlock ts cs rs =>
    let m := ts.foldl (fun acc iv => acc.insert iv.name ()) m
    let m := cs.foldl (fun acc cv => acc.insert cv.name ()) m
    rs.foldl (fun acc rv => acc.insert rv.name ()) m

/-- Merge multiple decoded `KEnv`s (e.g., `Init/Prelude.olean` + user `.olean`s), letting concrete
    definitions/theorems/inductives override stripped module-system `axiomDecl` stubs of the same name. -/
def mergeKEnvs (envs : List KEnv) : KEnv :=
  let rawDecls  := envs.flatMap (·.decls)
  let rawCsimps := envs.flatMap (·.csimpRules)
  let nonAxiomNames := rawDecls.foldl insertNonAxiomNames (.small [])
  let filtered := rawDecls.filter fun d =>
    match d with
    | .axiomDecl nm .. => !nonAxiomNames.contains nm
    | _ => true
  { decls := filtered, csimpRules := rawCsimps }

/-! ## Indexed decoding

A slot is a file-local index into the original constant array. Keep *all*
occurrences of a name so merging public and proof-bearing modules still
uses the same precedence as eager decoding. -/
private structure Slot where
  file : Nat
  ordinal : Nat
  ptr : UInt64

-- Keep file-local tables for the resident library. During one demand walk,
-- route each exact name to the modules that mention it, newest first.
private structure Imported where
  isEmpty : Bool := true
  slots : Std.HashMap KName (List Slot) := {}
  edges : Std.HashMap KName (List KName) := {}

private structure ConeIndex where
  slots : Table (List Slot) := .small []
  edges : Table (List KName) := .small []
  budget : Nat := 0
  imported : Imported := {}

-- Small association lists can contain shadowed rows. Take just the first
-- binding, exactly as Table.lookup does.
@[specialize] private def Table.foldVisible {α β} (t : Table α) (init : β)
    (step : β → KName → α → β) : β := Id.run do
  let mut out := init
  match t with
  | .small rows =>
    let mut seen := []
    for (n,v) in rows do
      if seen.contains n then continue
      seen := n :: seen
      out := step out n v
  | .large m =>
    for n in m.ids.names, v in m.values do out := step out n v
  return out

private def Imported.add (acc : Imported) (file : Nat) (part : ConeIndex) : Imported :=
  let slots := part.slots.foldVisible acc.slots fun m n rows =>
    m.insert n (rows.map (fun s => {s with file}) ++ m.getD n [])
  let edges := part.edges.foldVisible acc.edges fun m n deps =>
    m.insert n (deps ++ m.getD n [])
  ⟨false,slots,edges⟩

private def ConeIndex.contains (idx : ConeIndex) (n : KName) : Bool :=
  idx.slots.contains n || idx.edges.contains n ||
    (!idx.imported.isEmpty && (idx.imported.slots.contains n || idx.imported.edges.contains n))

private def ConeIndex.findSlots (idx : ConeIndex) (n : KName) : List Slot :=
  let localRows := (idx.slots.lookup n).getD []
  if idx.imported.isEmpty then localRows else idx.imported.slots.getD n [] ++ localRows

private def ConeIndex.findEdges (idx : ConeIndex) (n : KName) : List KName :=
  let localRows := (idx.edges.lookup n).getD []
  if idx.imported.isEmpty then localRows else idx.imported.edges.getD n [] ++ localRows

private structure ConeFile where
  region : OleanRegion
  isMod : Bool
  count : Nat
  externs : List (KName × String)
  csimps : List KCsimpRule
  impl : List (KName × KName)
  tags : List RuleTag
  cache : DecodeCache := {}
  selected : List (Nat × DecodedConstant) := []
  order : Nat := 0
  dependencies : List KName := []
  content : UInt64 := 0
  path : String := ""

private def indexModule (r : OleanRegion) (file : Nat) (idx : ConeIndex)
    (publicRules : Option (List KCsimpRule) := none) (logical := false) :
    OleanM (ConeFile × ConeIndex) := do
  let fuel := r.bin.size / 8
  let root ← liftOlean (r.readCtor r.hdr.rootObjectPtr "ModuleData")
  let ⟨isMod, names, ptrs, same⟩ ← moduleArrays r root
  let (exts, rules, impl, tags) ← decodeModuleEntries r fuel (← liftOlean (r.ctorObjPtr root 4)) publicRules.isNone
  -- Drop code generation attributes before assembly. In particular an
  -- opaque extern's fallback must never become a transparent definition.
  let (exts,impl,tags) := if logical then ([],[],[]) else (exts,impl,tags)
  -- Automatic executable lookup retains public rewrite visibility.
  -- A private rewrite requires an explicit proof-bearing input.
  let rules := publicRules.getD rules
  let slots ← OleanM.mk fun initial => do
    let mut slots := if file == 0 && names.size > 8 then
      Table.large (.reserve names.size) else idx.slots
    let mut cache := initial
    for h : ordinal in [:names.size] do
      let np := names.get ordinal h.upper
      let p := ptrs.get ordinal (by rw [← same]; exact h.upper)
      let (n,next) ← readSymbol r fuel .empty np cache
      slots := slots.prepend n ⟨file, ordinal, p⟩
      cache := next
    return (slots,cache)
  let mut edges := idx.edges
  for tag in tags do
    edges := edges.insert tag.head (tag.name :: (edges.lookup tag.head).getD [])
  for rule in rules do
    let n := rule.srcConst
    edges := edges.insert n (rule.targetConst :: rule.proofThm :: (edges.lookup n).getD [])
  for (n, target) in impl do
    edges := edges.insert n (target :: (edges.lookup n).getD [])
  return (⟨r, isMod, names.size, exts, rules, impl, tags, {}, [], file, [], 0, ""⟩,
    ⟨slots, edges, idx.budget + names.size + rules.length + impl.length + tags.length, idx.imported⟩)

def DecodedConstant.name : DecodedConstant → KName
  | .axiomInfo d | .thmSignature d | .defnInfo d .. | .thmInfo d .. | .opaqueInfo d .. | .quotInfo d .. => d.name
  | .inductInfo d => d.name
  | .ctorInfo d => d.name
  | .recInfo d => d.name

def blockMembers (budget : Nat) : DecodedConstant → List KName
  | .inductInfo d =>
    let recName := KName.str d.name "rec"
    let extraRecs := min budget (d.numNested + d.all.length)
    d.all ++ d.ctors ++ [recName] ++
      (List.range extraRecs).map (fun i => .str d.name s!"rec_{i+1}")
  | .ctorInfo d => [d.induct]
  | .recInfo d => d.all ++ d.rules.map (·.ctor)
  | _ => []

def DecodedConstant.relevance : DecodedConstant → ConePrune.Header
  | .thmSignature .. | .thmInfo .. => {proof := true}
  | .defnInfo d .. | .opaqueInfo d .. => ConePrune.header d.type false true
  | .inductInfo d => ConePrune.header d.type false true
  | .ctorInfo d => ConePrune.header d.type true
  | .recInfo d => ConePrune.header d.type
  | .axiomInfo d | .quotInfo d .. => ConePrune.header d.type

/-- Visit one caller after its header is installed. A diagnostic replay
can share the final header table and start with a fresh visited set. -/
def DecodedConstant.visitRefs (dc : DecodedConstant) (plans : List ConePrune.Plan)
    (file : Nat) (mayLoad : KName → Bool) (w : ConePrune.Walk) (wrapper : Bool) :
    List KName × ConePrune.Walk :=
  -- Keep type references, and make the formatter body conditional on
  -- the exact panic → panicCore chain. Audits always see the original.
  let (plans,w) := match plans with
    | v::ts =>
      if wrapper then
        let panic := KName.mkSimple "panic"
        (ts,ConePrune.visit mayLoad file v (.cold panic) {w with refs := panic :: w.refs})
      else (plans,w)
    | _ => (plans,w)
  let w := match dc with
    | .thmSignature .. | .thmInfo .. => w
    | _ => plans.foldl (fun w p => ConePrune.visit mayLoad file p .live w) w
  (w.refs,{w with refs := []})

/-- A signature is sufficient to erase a theorem application. In audit
mode follow the complete type and value of every checked definition. -/
def DecodedConstant.references (dc : DecodedConstant) (plans : List ConePrune.Plan)
    (file : Nat) (unique : Bool) (mayLoad : KName → Bool) (w : ConePrune.Walk)
    (externs : List (KName × String)) (redirected : Bool) :
    List KName × ConePrune.Walk :=
  let h := if unique then dc.relevance else {}
  let cold := match dc with
    | .defnInfo d v 1 =>
      unique && !redirected && ColdPanic.recognized d.name d.levelParams d.type v &&
        (externs.lookup d.name == if d.name == .mkSimple "panicCore" then
          some "lean_panic_fn_borrowed" else none)
    | _ => false
  -- Only the last argument guarantees saturation. A forwarding wrapper
  -- also needs a verified downstream implementation before closing a gate.
  let h := if !cold then h else
    let g := if dc.name == .mkSimple "panicCore" then ConePrune.Gate.erased
      else if dc.name == .mkSimple "panic" then .cold (.mkSimple "panicCore")
      else .cold (.mkSimple "panic")
    {h with cold, mask := if w.fastPanic then h.mask.setIfInBounds (h.mask.size-1) g else h.mask}
  let w := ConePrune.register mayLoad w dc.name h
  dc.visitRefs plans file mayLoad w (cold && h.mask.size > 3)

def DecodedConstant.auditRefs (dc : DecodedConstant) (plans : List ConePrune.Plan)
    (file : Nat) (w : ConePrune.Walk) : List KName × ConePrune.Walk :=
  match dc with
  | .thmInfo .. | .defnInfo .. | .opaqueInfo .. =>
    let w := plans.foldl (fun w p => ConePrune.audit file p w) w
    (w.refs,{w with refs := []})
  | _ => ([],w)

private structure Demand where
  seen : Names := .small []
  todo : List KName := []
  pending : List KName := []
  -- Even a resolved, already visited project slot is a dependency if
  -- imported code names it. Such closures require an exact boundary.
  touchesProject : Bool := false
  walk : ConePrune.Walk := {}
  proofs : Names := .small []
  audit : ConePrune.Walk := {}

-- Charge one unit per distinct source in the index, including sources
-- of rewrites whose declaration lives outside this set of files.
private def enqueue (idx : ConeIndex) (q : Demand) (names : List KName) : Demand :=
  names.foldl (init := q) fun q n =>
    let q := if !idx.imported.isEmpty && !q.touchesProject && idx.slots.contains n then
        {q with touchesProject := true} else q
    if q.seen.contains n then q
    else if idx.contains n then
      { q with seen := q.seen.insert n (), todo := n :: q.todo }
    else { q with pending := n :: q.pending }

private def promote (idx : ConeIndex) (q : Demand) (names : List KName) : Demand :=
  names.foldl (init := q) fun q n =>
    if q.proofs.contains n then q else
    let q := if q.seen.contains n then {q with todo := n :: q.todo.filter (· != n)}
      else enqueue idx q [n]
    {q with proofs := q.proofs.insert n ()}

private def visitCone (idx : ConeIndex) (witnesses : KName → List KName)
    (mayLoad : KName → Bool) : Nat → Demand → Array ConeFile →
    Except OleanDecodeError (Demand × Array ConeFile)
  | _, q@⟨_, [], _, _, _, _, _⟩, files => return (q, files)
  | 0, _, _ => throw (.fuelExhausted 0)
  | fuel+1, ⟨seen, n :: ns, pending, backEdge, walk, proofs, audit⟩, files => do
    let edges := idx.findEdges n
    let mut q := enqueue idx ⟨seen, ns, pending, backEdge, walk, proofs, audit⟩ edges
    q := promote idx q (witnesses n)
    let mut files := files
    let slots := idx.findSlots n
    for slot in slots do
      let some f := files[slot.file]? | throw (.invalidArray slot.file)
      -- Release the array's reference before updating the memo tables.
      let cache := f.cache
      let f := { f with cache := {} }
      files := files.setIfInBounds slot.file f
      let budget := f.region.bin.size / 8
      let proof := q.proofs.contains n
      let (dc, cache) ← if proof then (decodeConstantInfo f.region budget slot.ptr).run cache
        else Cursor.pullCursorConstant f.region budget slot.ptr cache
      if dc.name != n then throw (.wrongConstantName n dc.name)
      let owner := if idx.imported.isEmpty then none else some slot.file
      let (refs,walk) := dc.references cache.refs slot.file (slots.length == 1) mayLoad
        {q.walk with owner} f.externs (!edges.isEmpty)
      q := {q with walk := {walk with resumed := [], owner := none}}
      for (src,dep) in walk.resumed do
        files := files.modify src fun origin => {origin with dependencies := dep :: origin.dependencies}
        q := enqueue idx q [dep]
      let mut refs := refs
      if proof then
        let (deps,audit) := dc.auditRefs cache.refs slot.file q.audit
        q := promote idx {q with audit} deps
        refs := deps ++ refs
      if let some impl := n.loweringDependency? then refs := refs ++ [impl]
      let extra : List KName := match dc with
        | .opaqueInfo .. | .defnInfo .. => [.str n "_unsafe_rec"]
        | _ => []
      refs := refs ++ blockMembers f.count dc ++ extra
      q := enqueue idx q refs
      let old := if proof then f.selected.filter (·.1 != slot.ordinal) else f.selected
      files := files.setIfInBounds slot.file { f with
        cache := {cache with refs := []}, selected := (slot.ordinal,dc) :: old
        dependencies := refs ++ f.dependencies }
    visitCone idx witnesses mayLoad fuel q files

private def witnessesFor (files : Array ConeFile) : KName → List KName :=
  let t := files.foldl (init := (.small [] : Table (List KName))) fun t f =>
    let t := f.csimps.foldl (fun t r => t.prepend r.srcConst r.proofThm) t
    f.tags.foldl (fun t r => if r.unfoldDef then t else t.prepend r.head r.name) t
  fun n => (t.lookup n).getD []

structure ConeViews where
  kernel : CompileEnv
  executable : CompileEnv
  operations : OpLookup

/-- Only definitions from the immutable part of this particular resolution.
    Stencil keys additionally include the specialized code and its callees. -/
abbrev DeclConeHash := UInt64 × UInt64

/-- An over-approximation of the reachable declaration cone, shared by
the immutable workers of a demand. Include every selected file/ordinal
pair (including proof and operational dependencies) in manifest order.
Keep the exact witness as well as the two routing words. -/
structure ClosedCone where
  manifest : ByteArray
  slots : Array (Nat × Nat)
  digest : DeclConeHash
  symbols : InternTable

structure LibraryUnits where
  directory : String
  names : Std.HashMap KName Unit
  closed : Option ClosedCone := none

structure DecodedCone where
  kenv : KEnv
  operational : OperationalBodies
  indexed : Nat
  decoded : Nat
  inputCount : Nat := 0
  views : Option (Thunk ConeViews) := none
  units : Option LibraryUnits := none
  -- Retain only demanded names and one-based declaration ordinals.
  -- An empty path denotes the corresponding explicit input by index.
  locations : Array (String × List (KName × Nat)) := #[]

private def selectedTheorems (selected : Array ConeFile) (initial : Names := .small []) : Names :=
  selected.foldl (init := initial) fun acc f =>
    f.selected.foldl (init := acc) fun m (_, dc) =>
      match dc with
      | .thmInfo cv _ => m.insert cv.name ()
      | _ => m

private def finishCone (seen : Names) (selected : Array ConeFile)
    (otherThms : Names := .small []) : DecodedCone := Id.run do
  -- A public rewrite may be witnessed by a theorem in another input.
  let allThms := selectedTheorems selected otherThms
  let mods := selected.toList.map fun f =>
    let consts := (List.MergeSort.Internal.mergeSortTR₂ f.selected fun x y => x.1 ≤ y.1).map Prod.snd
    finishModule f.region f.isMod f.count consts f.externs
      (f.csimps.filter fun rule => seen.contains rule.srcConst)
      (f.impl.filter fun p => seen.contains p.1)
      allThms (f.tags.filter fun t => seen.contains t.head)
  return {
    kenv := mergeKEnvs (mods.map (·.kenv))
    operational := { erasedTheorems := mods.flatMap (·.operational.erasedTheorems)
                     bodies := mods.flatMap (·.operational.bodies)
                     directives := mods.flatMap (·.operational.directives)
                     implementedBy := mods.flatMap (·.operational.implementedBy) }
    indexed := selected.foldl (fun i f => i + f.count) 0
    inputCount := selected.size
    locations := selected.map fun f => (f.path, f.selected.map fun (i,d) => (d.name,i+1))
    decoded := selected.foldl (fun i f => i + f.selected.length) 0 }

/-- Read names, pointers and attributes first. Only a demanded slot may
    instantiate an expression. Each file owns its own relocation and DAG cache. -/
def decodeOleanCone (oleans : List ByteArray) (roots : List KName) :
    Except OleanDecodeError DecodedCone := do
  let mut files : Array ConeFile := #[]
  let mut idx : ConeIndex := {}
  for bin in oleans do
    let some hdr := parseOleanV4Header bin | throw .invalidHeader
    if 96 + hdr.payloadBytes.toNat > bin.size then
      throw (.truncatedPayload (96 + hdr.payloadBytes.toNat) bin.size)
    let initial : DecodeCache := if bin.size < 8192 then {} else
      ⟨.hashed {}, .hashed {}, .hashed {}, .hashed {}, []⟩
    let ((f, next), cache) ← (indexModule ⟨bin, hdr, directByte, []⟩ files.size idx).run initial
    files := files.push { f with cache }
    idx := next
  let (q, selected) ← visitCone idx (witnessesFor files) idx.slots.contains
    (2*idx.budget+1) (enqueue idx {} roots) files
  return finishCone q.seen selected

/-- The stored Lean name hash is only a routing hint. A collision can load
    another module but cannot select a declaration: indexModule decodes full
    names and visitCone checks ConstantInfo.name before use. -/
def routeHash : KName → UInt64
  | .anonymous => 1723
  | .str n s => mixHash (routeHash n) s.hash
  | .num n i => mixHash (routeHash n) (if i < 2^64 then i.toUInt64 else 17)

private abbrev Routes := Std.HashMap UInt64 (List Nat)

/-- Public keys are routing hints. Preserve every occurrence, including
duplicate declarations, in reverse insertion order. A chain cell stores
the hash unboxed with its module ordinal and next link. -/
private inductive RouteBucket where
  | empty
  | row (key : UInt64) (owner : Nat) (prev : RouteBucket)
  deriving Inhabited

private def RouteBucket.collect (key : UInt64) (acc : List Nat) : RouteBucket → List Nat
  | .empty => acc.reverse
  | .row k i next => collect key (if key == k then i :: acc else acc) next

private abbrev ManifestRoutes := Array RouteBucket

private def bucketOf (key : UInt64) (size : Nat) := key.toUInt32.toNat % size

private def routeFiles (routes : ManifestRoutes) (key : UInt64) : List Nat :=
  ((routes[bucketOf key routes.size]?).getD .empty).collect key []

private def addOwner (routes : ManifestRoutes) (key : UInt64) (i : Nat) : ManifestRoutes :=
  routes.modify (bucketOf key routes.size) (.row key i)

private def addFiles (routes : ManifestRoutes) (i : Nat) (keys : Array UInt64) : ManifestRoutes :=
  keys.foldl (fun m k => addOwner m k i) routes

private theorem RouteBucket.collect_acc (b : RouteBucket) (key : UInt64) (acc : List Nat) :
    b.collect key acc = acc.reverse ++ b.collect key [] := by
  induction b generalizing acc with
  | empty => simp [collect]
  | row k i b ih =>
    simp only [collect]
    by_cases h : key == k
    · simp only [h, ↓reduceIte]
      rw [ih (i :: acc), ih [i]]
      simp
    · simp only [ite_eq_right h]
      exact ih acc

/-- A bucket collision changes no other result. A repeated identical
key contributes the new owner even if that ordinal is already present. -/
private theorem addOwner_lookup (routes : ManifestRoutes) (h : 0 < routes.size)
    (key query : UInt64) (i : Nat) :
    routeFiles (addOwner routes key i) query =
      if query == key then i :: routeFiles routes query else routeFiles routes query := by
  have hi : bucketOf query routes.size < routes.size := Nat.mod_lt _ h
  simp only [routeFiles,addOwner,Array.size_modify,Array.getElem?_modify,
    Array.getElem?_eq_getElem hi]
  by_cases eq : query = key
  · subst query
    simp [RouteBucket.collect, RouteBucket.collect_acc _ _ [i]]
  · have ne : (query == key) = false := by simp [eq]
    split <;> simp [RouteBucket.collect,ne]


/-- Routing after a complete file agrees with prepending its ordinal
at every matching occurrence, including duplicate names. -/
private theorem addFiles_lookup (routes : ManifestRoutes) (h : 0 < routes.size)
    (query : UInt64) (i : Nat) (keys : Array UInt64) :
    routeFiles (addFiles routes i keys) query =
      keys.toList.foldl (fun owners k => if query == k then i :: owners else owners)
        (routeFiles routes query) := by
  unfold addFiles
  rw [← Array.foldl_toList]
  generalize keys.toList = ks
  induction ks generalizing routes with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simpa [addOwner] using h), addOwner_lookup routes h k query i]

private structure Source where
  path : String
  pub : OleanRegion
  count : Nat
  isMod : Bool
  rules : List KCsimpRule

/-- A route may overapproximate visible rewrites. Deciding whether the
proof survived export is deferred until the carrier is actually opened. -/
private def catalog (path : String) (bin : ByteArray) (hdr : OleanV4Header) (compileRules : Bool) :
    OleanM (Array UInt64 × Source) := do
  let r : OleanRegion := ⟨bin,hdr,directByte,[]⟩
  let root ← liftOlean (r.readCtor r.hdr.rootObjectPtr "ModuleData")
  let ⟨isMod, names, _,_⟩ ← moduleArrays r root
  if !isMod then return (#[],⟨path,r,names.size,false,[]⟩)
  let (_,rules,impl,tags) ← decodeModuleEntries r (r.bin.size / 8)
    (← liftOlean (r.ctorObjPtr root 4)) compileRules
  let mut keys := Array.emptyWithCapacity names.size
  for h : i in [:names.size] do
    let p := names.get i h.upper
    let c ← liftOlean (inline <| r.readCtor p "Name")
    if c.hdr.other != 2 || c.scalarLen < 8 || !(c.hdr.tag == 1 || c.hdr.tag == 2) then
      throw (.unexpectedTag c.off c.hdr.tag "Name.str or Name.num")
    if h : c.off + 32 ≤ r.bin.size then
      keys := keys.push (r.rdU64LeSafe (c.off + 24) h)
    else throw (.truncatedObject c.off (c.off+32) r.bin.size)
  for n in rules.map (·.srcConst) ++ impl.map Prod.fst ++ tags.map (·.head) do
    keys := keys.push (routeHash n)
  return (keys,⟨path,r,names.size,true,rules⟩)

private def exportedRules (src : Source) : OleanM (List KCsimpRule) := do
  if src.rules.isEmpty then return []
  let r := src.pub
  let root ← liftOlean (r.readCtor r.hdr.rootObjectPtr "ModuleData")
  let ⟨_,names,ptrs,same⟩ ← moduleArrays r root
  let witnesses := src.rules.map fun rule => (routeHash rule.proofThm,rule.proofThm)
  let mut stripped : Names := .small []
  for valid : i in [:names.size] do
    let p := names.get i valid.upper
    let c ← liftOlean (inline <| r.readCtor p "Name")
    if h : c.off + 32 ≤ r.bin.size then
      let key := r.rdU64LeSafe (c.off + 24) h
      if witnesses.any (·.1 == key) then
        let n ← decodeName r (r.bin.size / 8) .empty p
        if witnesses.contains (key,n) then
          let info ← liftOlean (r.readCtor (ptrs.get i (by rw [← same]; exact valid.upper)) "ConstantInfo")
          if info.hdr.tag == 0 then stripped := stripped.insert n ()
    else throw (.truncatedObject c.off (c.off+32) r.bin.size)
  return src.rules.filter fun rule => !stripped.contains rule.proofThm

/-- Private names carry the module prefix before the first numeric
    component. Resolve only against paths already supplied by the caller. -/
private def privateModule? : KName → Option String
  | .str n _ => privateModule? n
  | .num n _ =>
    let path := n.toString
    if path.startsWith "_private." then
      some (((path.drop 9).toString.replace "." "/") ++ ".olean")
    else none
  | _ => none

def hasCompanions (path : String) : IO Bool := do
  return (← System.FilePath.pathExists (path ++ ".server")) &&
         (← System.FilePath.pathExists (path ++ ".private"))

private def checked {α : Type} (path : String) (x : Except OleanDecodeError α) : IO α :=
  match x with
  | .ok a => pure a
  | .error err => throw (IO.userError s!"{path}: {err.describe}")

private def readPublic (path : String) (snapshot : Option ByteArray := none) : IO OleanRegion := do
  let bin ← match snapshot with
    | some bytes => pure bytes
    | none => IO.FS.readBinFile path
  let some hdr := parseOleanV4Header bin | throw (IO.userError s!"{path}: invalidHeader")
  if 96 + hdr.payloadBytes.toNat > bin.size then
    throw (IO.userError s!"{path}: truncatedPayload")
  return ⟨bin,hdr,directByte,[]⟩

private def readSource (path : String) (compileRules : Bool)
    (snapshot : Option ByteArray := none) : IO (Array UInt64 × Source) := do
  let r ← readPublic path snapshot
  return (← checked path ((catalog path r.bin r.hdr compileRules).run DecodeCache.forFile)).1

/-- Project contract discovery and the cone walk share one snapshot.
An empty array records the absence of companions at the time of the read. -/
abbrev ProjectInputs := Std.HashMap String (ByteArray × Array ByteArray)

private structure PublicRow where
  keys : Array UInt64
  count : Nat
  flag : UInt8
  source : Option Source

/-- Workers only own public bytes. Drop toolchain buffers before the
join, then insert routes in manifest order, including duplicate hashes. -/
private def scanPublic (paths : Array String) (workers : Nat) (retain compileRules : Bool)
    (snapshots : Array ByteArray := #[]) (project : ProjectInputs := {}) : IO (Array PublicRow) := do
  let scan := fun (lo hi : Nat) => do
    let mut rows := #[]
    for i in [lo:hi] do
      let path := paths[i]!
      let (keys,src) ← readSource path compileRules ((project[path]?.map Prod.fst) <|> snapshots[i]?)
      let flag := if !src.isMod then 0 else if src.rules.isEmpty then 1 else 2
      rows := rows.push (PublicRow.mk keys src.count flag (if retain then some src else none))
    pure rows
  let n := min (min 64 workers) (paths.size / 16)
  if n ≤ 1 then return ← scan 0 paths.size
  let mut tasks := #[]
  for j in [:n] do
    tasks := tasks.push (← IO.asTask (scan (j * paths.size / n) ((j+1) * paths.size / n))
      (prio := .dedicated))
  let mut rows := #[]
  for task in tasks do rows := rows ++ (← IO.ofExcept task.get)
  return rows

private def addRoutes (routes : Routes) (i : Nat) (keys : Array UInt64) : Routes :=
  keys.foldl (fun m k => m.insert k (i :: m.getD k [])) routes

private def buildIndex (paths : Array String) (workers : Nat) : IO OleanCatalog.Index := do
  -- Disk routes serve jobs with either rewrite policy.
  let rows ← scanPublic paths workers false true
  let indexed := rows.foldl (fun n r => n + r.count) 0
  let mut flags := ByteArray.emptyWithCapacity paths.size
  let mut routes : Routes := Std.HashMap.emptyWithCapacity indexed
  for row in rows, i in [:paths.size] do
    routes := addRoutes routes i row.keys
    flags := flags.push row.flag
  return OleanCatalog.pack paths indexed flags routes

private def getIndex (paths : Array String) (opts : CatalogOptions) : IO (OleanCatalog.Index × String × ByteArray) := do
  let header ← OleanCatalog.manifest paths
  let path ← OleanCatalog.cachePath opts header
  if ← System.FilePath.pathExists path then
    let bytes ← IO.FS.readBinFile path
    if let some idx := OleanCatalog.decode paths header bytes then
      if opts.profile then IO.eprintln "CATALOG disk"
      return (idx,path,header)
    -- Never overwrite an unrelated file passed by mistake.
    unless bytes.isEmpty || bytes.extract 0 8 == "SINTCAT1".toUTF8 do
      throw (IO.userError s!"{path}: invalid catalog magic")
  let idx ← buildIndex paths opts.workers
  if opts.profile then IO.eprintln s!"CATALOG built {paths.size}"
  try OleanCatalog.publish path (OleanCatalog.encode header idx)
  catch err =>
    if opts.path.isSome then throw err
    if opts.profile then IO.eprintln s!"CATALOG write failed: {err}"
  return (idx,path,header)

/-- Only pinned toolchain paths may survive requests. In particular a
    package's .lake/build/lib/lean is a mutable project directory. -/
def isToolchain (path : String) : Bool :=
  path.startsWith "/" && !path.contains "/.lake/" && !path.contains "/../" &&
    ["Init", "Std", "Lean", "Lake"].any fun root =>
      path.contains ("/lib/lean/" ++ root ++ "/") || path.endsWith ("/lib/lean/" ++ root ++ ".olean")

/-- A prefix of the immutable toolchain's public files read during this
    invocation. No project state, resolution decisions or native code. -/
structure PublicPrefix where
  private mk ::
  private paths : Array String
  private stamps : Array String
  private rows : Array PublicRow

def readPrefix (paths : Array String) : IO PublicPrefix := do
  unless paths.all isToolchain do throw (IO.userError "expected a toolchain prefix")
  let stamps ← paths.mapM OleanCatalog.stamp
  let rows ← scanPublic paths 1 true true
  return ⟨paths,stamps,rows⟩

private def reusePrefix (ready : Option PublicPrefix) (paths : Array String)
    (compileRules : Bool) (project : ProjectInputs) : IO (Array PublicRow) := do
  let some a := ready | return #[]
  if !compileRules || a.paths.size > paths.size ||
     a.paths != paths.extract 0 a.paths.size then return #[]
  -- An explicit in-memory file takes priority over the path on disk.
  if !project.isEmpty && a.paths.any project.contains then return #[]
  if a.stamps != (← a.paths.mapM OleanCatalog.stamp) then return #[]
  return a.rows

private def Table.keys {α} : Table α → List KName
  | .small xs => xs.map Prod.fst
  | .large m => m.keys

/-- An exact demand boundary, including negative lookups. Edits to local
    bodies that preserve this boundary can share the same library closure.
    No project expression or declaration is retained. -/
private structure Boundary where
  pending : List KName
  seen : List KName
  slots : List KName
  edges : List KName
  theorems : List KName
  deriving BEq

private structure Imports where
  boundary : Boundary
  cone : DecodedCone
  seen : Names
  theorems : Names
  modules : Nat
  views : Option (Thunk ConeViews)
  -- Imported slots and failed lookups define the shadowing boundary.
  -- Never close over project files, expressions, or slot tables.
  independent : Option (Boundary → Bool) := none

private def indexViews (c : DecodedCone) : ConeViews :=
  let kernel := CompileEnv.indexed c.kenv
  ⟨kernel, kernel.overlay c.operational.bodies, OpLookup.indexed c.operational⟩

private def combineViews (a b : ConeViews) : ConeViews :=
  let union (x y : CompileEnv) : CompileEnv :=
    { findDecl? := fun n => x.findDecl? n <|> y.findDecl? n
      findCtor? := fun n => x.findCtor? n <|> y.findCtor? n
      findIndType? := fun n => x.findIndType? n <|> y.findIndType? n
      findRec? := fun n => x.findRec? n <|> y.findRec? n
      findCtorListForInd := fun n =>
        if (x.findIndType? n).isSome then x.findCtorListForInd n else y.findCtorListForInd n }
  ⟨union a.kernel b.kernel, union a.executable b.executable,
    ⟨fun n => a.operations.implementedBy n <|> b.operations.implementedBy n,
     fun n => a.operations.hasBody n || b.operations.hasBody n,
     (fun n => a.operations.erasedTheorem n || b.operations.erasedTheorem n), false, []⟩⟩

private def Imports.merge (imports : Imports) (project : Array ConeFile) (indexed : Nat) : DecodedCone :=
  let fresh := finishCone imports.seen project imports.theorems
  let shared := imports.cone
  { indexed, units := shared.units, decoded := shared.decoded + fresh.decoded
    locations := shared.locations ++ fresh.locations
    views := imports.views.map fun v => Thunk.mk fun _ => combineViews v.get (indexViews fresh)
    kenv := if imports.views.isSome then
      { decls := shared.kenv.decls ++ fresh.kenv.decls
        csimpRules := shared.kenv.csimpRules ++ fresh.kenv.csimpRules }
      else mergeKEnvs [shared.kenv,fresh.kenv]
    operational := { erasedTheorems := shared.operational.erasedTheorems ++ fresh.operational.erasedTheorems
                     bodies := shared.operational.bodies ++ fresh.operational.bodies
                     directives := shared.operational.directives ++ fresh.operational.directives
                     implementedBy := shared.operational.implementedBy ++ fresh.operational.implementedBy } }

private structure Library where
  compileRules : Bool
  key : Option String
  manifest : Option (String × String)
  directory : String
  header : ByteArray
  index : OleanCatalog.Index
  eager : List Nat
  -- A ConeFile owns the ByteArray(s) as well as their checked relocation
  -- window. Explicit private inputs use a different rewrite policy.
  loaded : IO.Ref (Array (Option (ConeFile × ConeIndex)))
  closures : IO.Ref (List Imports)
  -- Immutable masks let subsequent project walks finish their deferred
  -- arguments before probing the existing closure cache. No project data.
  masks : IO.Ref (Std.HashMap KName ConePrune.Header)

structure ToolchainOleanCatalog where
  libraries : List Library := []

private def libraryFor (ref : IO.Ref ToolchainOleanCatalog) (opts : CatalogOptions)
    (inputs : List String) : IO (Option Library × List String) := do
  let manifest ← opts.libList.mapM fun path => do pure (path, ← OleanCatalog.stamp path)
  if manifest.isSome && opts.enabled != some false then
    for lib in (← ref.get).libraries do
      if lib.compileRules == opts.compileRules && lib.key == opts.path && lib.manifest == manifest then return (some lib, inputs)
  let (paths, rest) ← match opts.libList with
    | some path => do
      let paths := ((← IO.FS.lines path).filter (!·.isEmpty))
      unless paths.all isToolchain do
        throw (IO.userError "--lib-list expects absolute toolchain .olean paths")
      pure (paths, inputs)
    | none => do
      if !opts.enabled.getD (opts.path.isSome || inputs.length > 16) then return (none, inputs)
      let libs := inputs.dropLast.takeWhile isToolchain
      pure (libs.toArray, inputs.drop libs.length)
  if paths.isEmpty || opts.enabled == some false || paths.size > 65535 then
    return (none, paths.toList ++ rest)
  for lib in (← ref.get).libraries do
    if lib.compileRules == opts.compileRules && lib.key == opts.path && lib.manifest == manifest && lib.index.paths == paths then
      return (some lib,rest)
  let (index,path,header) ← getIndex paths opts
  let eager := (List.range paths.size).filter fun i => index.flags[i]! == 0
  let lib : Library := ⟨opts.compileRules,opts.path,manifest,path ++ ".units",header,index,eager,← IO.mkRef (Array.replicate paths.size none), ← IO.mkRef [], ← IO.mkRef {}⟩
  ref.modify fun s => { libraries := lib :: s.libraries.take 3 }
  return (some lib,rest)

private def openSource (src : Source) (explicit compileRules : Bool) (file : Nat) (idx : ConeIndex)
    (logical := false) (siblings : Option (Array ByteArray) := none) :
    IO (ConeFile × ConeIndex × Nat) := do
  let path := src.path
  let r ← match siblings with
    | some parts => do
      if !explicit && (!src.isMod || parts.isEmpty) then pure src.pub
      else
        let #[server,priv] := parts | throw (IO.userError s!"{path}: missing companions")
        checked path (companionRegion src.pub.bin server priv)
    | none => do
      if explicit || (src.isMod && (← hasCompanions path)) then
        let server ← IO.FS.readBinFile (path ++ ".server")
        let priv ← IO.FS.readBinFile (path ++ ".private")
        checked path (companionRegion src.pub.bin server priv)
      else pure src.pub
  let initial := DecodeCache.forFile
  let visible ← if !compileRules then pure (some []) else
    if r.parts.isEmpty || explicit then pure none
    else do pure (some (← checked path ((exportedRules src).run DecodeCache.forFile)).1)
  let ((f,next),cache) ← checked path ((indexModule r file idx visible logical).run initial)
  return ({ f with cache, path },next,if r.parts.isEmpty then 0 else 2)

/-- Share a closure across distinct projects when the same library
    requests led to it. A new slot must neither shadow a loaded library
    slot nor satisfy a previously unresolved reference. Keep the stricter
    exact boundary for projects contributing rewrites or proof witnesses. -/
private def independentBoundary (catalog : OleanCatalog.Index) (idx : ConeIndex)
    (q : Demand) (key : Boundary) (imports : Array ConeFile) : Option (Boundary → Bool) := do
  guard (!q.touchesProject && key.edges.isEmpty)
  let imported : ConeIndex := { imported := idx.imported }
  guard (key.slots.all fun n => !imported.contains n)
  -- A public rewrite can acquire a witness from a different input.
  -- Protect even stripped theorem names that lack a loaded declaration.
  let proofs := imports.foldl (init := (Table.small [] : Names)) fun ps f =>
    f.csimps.foldl (fun ps r => ps.insert r.proofThm ()) ps
  guard (key.theorems.all fun n => !proofs.contains n)
  let negative := q.pending.foldl (fun (t : Names) n => t.insert n ()) proofs
  let requests := fun (b : Boundary) => b.pending.filter fun n =>
    let owner := match n with | .str p "_unsafe_rec" => p | _ => n
    imported.contains n || (privateModule? owner).any (fun suffix =>
      catalog.paths.any fun p => p == suffix || p.endsWith ("/" ++ suffix)) ||
      !(catalog.lookup (routeHash owner)).isEmpty
  let deps := requests key
  return fun b => b.edges.isEmpty &&
    (b.slots.all fun n => !imported.contains n && !negative.contains n) &&
    requests b == deps

/-- Resolve the negative boundary per source file. A reference from a
project declaration to its own helpers is harmless. A reference in the
opposite direction, even to a previously visited slot, blocks import.
Include rewrite witnesses and implicit operational companions. -/
private def independentFiles (imports project : Array ConeFile) (idx : ConeIndex) : Bool :=
  let external := fun n => !idx.slots.contains n && !idx.edges.contains n
  project.all (fun f => f.tags.isEmpty) &&
    imports.all fun f =>
      f.selected.all (fun (_,dc) => external dc.name) &&
      f.dependencies.all external &&
      f.csimps.all (fun r => external r.srcConst && external r.targetConst && external r.proofThm) &&
      f.impl.all (fun p => external p.1 && external p.2) &&
      f.tags.all (fun t => external t.head && external t.name)

private def immutableUnits (lib : Library) (imports : Array ConeFile)
    (idx : ConeIndex) (independent := false) : LibraryUnits := Id.run do
  let mut symbols : InternTable := {}
  let mut slots := #[]
  let mut a := hash lib.header
  let mut b := mixHash 0xd1b54a32d192ed03 a
  let mut names : Std.HashMap KName Unit := {}
  for f in imports do
    if independent && !f.selected.isEmpty then
      a := mixHash a f.content
      b := mixHash f.content b
    for (ord,dc) in f.selected.mergeSort (fun x y => x.1 ≤ y.1) do
      if independent then
        symbols := (symbols.intern dc.name).2
        slots := slots.push (f.order,ord)
        a := mixHash (mixHash a f.order.toUInt64) ord.toUInt64
        b := mixHash dc.name.indexHash (mixHash ord.toUInt64 b)
      if idx.slots.contains dc.name || idx.edges.contains dc.name then continue
      match dc with
      | .defnInfo .. | .opaqueInfo .. => names := names.insert dc.name ()
      | _ => pure ()
  return ⟨lib.directory, names,
    if independent then some ⟨lib.header,slots,(a,b),symbols⟩ else none⟩

/-- Resolve a demand against the packed library directory and the fresh
    project index. Selections, proof visibility and DAG state are job-local. -/
def decodeOleanConeLazy (ref : IO.Ref ToolchainOleanCatalog) (opts : CatalogOptions)
    (inputs required : List String) (roots : List KName)
    (snapshots : Array ByteArray := #[]) (logical := false) (project : ProjectInputs := {}) (early : Option PublicPrefix := none) : IO DecodedCone := do
  let start ← IO.monoNanosNow
  -- A logical cone must not reuse an executable catalog or its headers.
  let opts := if logical then
      {opts with enabled := some false, compileRules := false, fastPanic := false}
    else opts
  let (lib, localPaths) ← libraryFor ref opts inputs
  let paths := lib.map (·.index.paths) |>.getD #[]
  let mut sources : Array Source := #[]
  let mut load := (lib.map (·.eager)).getD []
  let mut indexed := (lib.map (·.index.indexed)).getD 0
  let mut reads := 0
  let snapshots := if localPaths.length == snapshots.size then snapshots else #[]
  if !required.isEmpty then
    for path in paths, i in [:paths.size] do
      if required.contains path then load := i :: load
  let files := localPaths.toArray
  let prior ← if lib.isNone && snapshots.isEmpty && !logical then
      reusePrefix early files opts.compileRules project
    else pure #[]
  let rest := if prior.isEmpty then files else files.extract prior.size files.size
  let tail ← scanPublic rest opts.workers true opts.compileRules snapshots project
  let rows := if prior.isEmpty then tail else prior ++ tail
  if opts.profile && early.isSome then IO.eprintln s!"PREPARED publicModules={prior.size}"
  -- Use the observed route counts, including rewrite heads. A fresh
  -- import can contribute the entire toolchain in this batch.
  let capacity := rows.foldl (fun n row => n + row.keys.size) 0
  -- Roughly two entries per bucket. Keep one bucket for the empty manifest.
  let mut routes : ManifestRoutes := Array.replicate (capacity / 2 + 1) .empty
  for row in rows do
    let i := paths.size + sources.size
    let some src := row.source | throw (IO.userError "missing public module")
    reads := reads + 1
    routes := addFiles routes i row.keys
    indexed := indexed + src.count
    if !src.isMod || required.contains src.path then load := i :: load
    sources := sources.push src
  if opts.profile then IO.eprintln s!"PROFILE publicIndex {(← IO.monoNanosNow) - start} ns"
  let mut companionPairs := 0
  let mut files : Array ConeFile := #[]
  let mut idx : ConeIndex := {}
  let mut loaded : Std.HashMap Nat Unit := {}
  let mut q : Demand := { pending := roots, walk := {fastPanic := opts.fastPanic} }
  let count := paths.size + sources.size
  let mut boundary : Option (Boundary × Nat) := none
  -- Once a private suffix has been routed, all matching manifest paths
  -- have been loaded. Keep duplicate requests within the same round so
  -- they retain their original precedence over other routes.
  let mut routed : Std.HashMap String Unit := {}
  let mut deferred := false
  for round in [:count+1] do
    let prior := routed
    for n in q.pending do
      let owner := match n with | .str p "_unsafe_rec" => p | _ => n
      let key := routeHash owner
      for i in routeFiles routes key ++ (lib.map (·.index.lookup key)).getD [] do
        if !loaded.contains i then load := i :: load
      if let some suffix := privateModule? owner then
        if prior.contains suffix then continue
        routed := routed.insert suffix ()
        let tailPath := "/" ++ suffix
        for i in [:count] do
          if loaded.contains i then continue
          let path := if i < paths.size then paths[i]! else (sources[i-paths.size]?).map (·.path) |>.getD ""
          if path == suffix || path.endsWith tailPath then load := i :: load
    if load.isEmpty then break
    for i in load do
      if loaded.contains i then continue
      if i < paths.size then
        let some lib := lib | throw (IO.userError "missing catalog")
        let path := paths[i]!
        let explicit := required.contains path
        let cached ← if explicit then pure none else do pure (← lib.loaded.get)[i]!
        let (f,part) ← match cached with
          | some pair => pure pair
          | none => do
            -- Only carriers need another public witness visibility check.
            let flag := lib.index.flags[i]!
            let src ← if flag == 2 && opts.compileRules then Prod.snd <$> readSource path true
              else do pure (Source.mk path (← readPublic path) 0 (flag != 0) [])
            let (raw,part,extra) ← openSource src explicit opts.compileRules 0 {}
            companionPairs := companionPairs + extra / 2
            let f := {raw with content := hash raw.region.bin}
            reads := reads + 1 + extra
            unless explicit do lib.loaded.modify (·.set! i (some (f,part)))
            pure (f,part)
        idx := { idx with budget := idx.budget + part.budget
                          imported := idx.imported.add files.size part }
        files := files.push { f with order := i }
      else
        let some src := sources[i-paths.size]? | throw (IO.userError "missing module")
        let (f,next,extra) ← openSource src (required.contains src.path) opts.compileRules files.size idx logical
          (project[src.path]?.map Prod.snd)
        companionPairs := companionPairs + extra / 2
        reads := reads + extra
        files := files.push { f with order := i }
        idx := next
      loaded := loaded.insert i ()
    load := []
    -- Do not open a proof argument while the callee's module is still
    -- on disk. A failed route or a hash collision must eventually fall
    -- back to ordinary demand, including for missing builtin signatures.
    let mayLoad := fun n =>
      if idx.slots.contains n || idx.imported.slots.contains n then true
      else
        let key := routeHash n
        (routeFiles routes key ++ (lib.map (·.index.lookup key)).getD []).any (fun i => !loaded.contains i) ||
        (privateModule? n).any (fun suffix => !routed.contains suffix && (List.range count).any fun i =>
          if loaded.contains i then false else
          let path := if i < paths.size then paths[i]! else (sources[i-paths.size]?).map (·.path) |>.getD ""
          path == suffix || path.endsWith ("/" ++ suffix))
    let mut walk := q.walk
    if round == 0 && !opts.fastPanic && files.size == sources.size &&
        idx.imported.isEmpty && required.isEmpty then
      if let some lib := lib then
        let mut masks ← lib.masks.get
        if !masks.isEmpty then
          for n in idx.slots.keys ++ idx.edges.keys do masks := masks.erase n
          walk := {walk with headers := masks}
    for n in walk.waiting.keys do
      unless mayLoad n do walk := ConePrune.register mayLoad walk n {}
    let ready := enqueue idx {q with pending := [], walk := {walk with refs := []}} (walk.refs ++ q.pending)
    let (next,selected) ← checked "input cone"
      (visitCone idx (witnessesFor files) mayLoad (2*idx.budget+1) ready files)
    files := selected
    q := next
    -- A deferred argument may change without changing the head names.
    if round == 0 && !opts.fastPanic && files.size == sources.size &&
        idx.imported.isEmpty && required.isEmpty then
      if let some lib := lib then
        if !q.walk.waiting.isEmpty then
          deferred := true
          continue
        let key : Boundary := ⟨q.pending,q.seen.keys,idx.slots.keys,idx.edges.keys,(selectedTheorems files).keys⟩
        if let some hit := (← lib.closures.get).find? (fun c =>
            c.boundary == key || c.independent.any (· key)) then
          if opts.profile then
            IO.eprintln s!"CONE inputs={count} modules={files.size+hit.modules} reads={reads} reused"
          let project := (List.MergeSort.Internal.mergeSortTR₂ files.toList (fun a b => a.order ≤ b.order)).toArray
          return { hit.merge project indexed with inputCount := count }
        boundary := some (key,files.foldl (fun k f => k + f.selected.length) 0)
  if opts.profile then IO.eprintln s!"CONE inputs={count} modules={files.size} reads={reads} companionPairs={companionPairs}"
  let selected := (List.MergeSort.Internal.mergeSortTR₂ files.toList (fun a b => a.order ≤ b.order)).toArray
  if let some lib := lib then
    if deferred then
      let mut masks : Std.HashMap KName ConePrune.Header := {}
      for f in selected do
        if f.order ≥ paths.size then continue
        for (_,dc) in f.selected do
          if idx.slots.contains dc.name || idx.edges.contains dc.name then continue
          if let some h := q.walk.headers[dc.name]? then masks := masks.insert dc.name h
      lib.masks.set masks
      -- Replay only the project with the immutable headers. This produces
      -- the same request boundary as the next job, without retaining any
      -- project expression or declaring a hit on unresolved arguments.
      let project := (files.extract 0 sources.size).map fun f =>
        {f with selected := [], dependencies := []}
      let localIdx := {idx with imported := {}}
      let ready := enqueue localIdx {walk := {headers := masks}} roots
      let mayLoad := fun n => localIdx.slots.contains n ||
        !(lib.index.lookup (routeHash n)).isEmpty || (privateModule? n).isSome
      if let .ok (replay,localFiles) := visitCone localIdx (witnessesFor project) mayLoad
          (2*idx.budget+1) ready project then
        let localRows := localFiles.foldl (fun k f => k + f.selected.length) 0
        if replay.walk.waiting.isEmpty && replay.seen.keys.all q.seen.contains &&
            (selectedTheorems localFiles).keys == (selectedTheorems (files.extract 0 sources.size)).keys then
          let key : Boundary := ⟨replay.pending,replay.seen.keys,idx.slots.keys,idx.edges.keys,
            (selectedTheorems localFiles).keys⟩
          boundary := some (key,localRows)
  if let some (key,initial) := boundary then
    if let some lib := lib then
      let (imports,project) := selected.partition (·.order < paths.size)
      -- Decline to memoize if an imported dependency walked back into
      -- project code or activated another project rewrite.
      if project.foldl (fun k f => k + f.selected.length) 0 == initial &&
          key.edges.all (fun n => !q.seen.contains n || key.seen.contains n) then
        let shared := finishCone q.seen imports (selectedTheorems project)
        -- Across disjoint declaration sets, a project axiom cannot mask a
        -- library definition (or conversely). Preserve first-hit order.
        let separate := imports.all fun f => f.selected.all fun (_,dc) => !idx.slots.contains dc.name
        let isolated := separate && independentFiles imports project idx
        let shared := {shared with units := some (immutableUnits lib imports idx isolated)}
        let views := if separate then some (Thunk.mk fun _ => indexViews shared) else none
        let hit : Imports := ⟨key,shared,q.seen,selectedTheorems imports,imports.size,views,
          independentBoundary lib.index idx q key imports⟩
        lib.closures.modify fun xs => hit :: xs.take 63
        return { hit.merge project indexed with inputCount := count }
  let units := lib.map fun l =>
    let (imports,project) := selected.partition (·.order < paths.size)
    immutableUnits l imports idx (required.isEmpty && independentFiles imports project idx)
  let cone := finishCone q.seen selected
  return { cone with indexed, inputCount := count, units
                     operational := {cone.operational with fastPanic := opts.fastPanic} }

def decodeOleanFiles (inputs required : List String) (roots : List KName) : IO DecodedCone := do
  decodeOleanConeLazy (← IO.mkRef {}) { enabled := some false } inputs required roots

def decodeOleanConeToKEnv (oleans : List ByteArray) (roots : List KName) :
    Except OleanDecodeError KEnv :=
  (decodeOleanCone oleans roots).map (·.kenv)

/-- Every successful decode passes the independent file window check and
    has a persistent in-bounds root header. -/
theorem decodeOleanToKEnv_implies_validateOleanV4 {bin : ByteArray} {env : KEnv}
    (hOk : decodeOleanToKEnv bin = .ok env) :
    ∃ hdr ch, validateOleanV4 bin = some (hdr, ch) := by
  unfold decodeOleanToKEnv decodeOleanModuleData decodeWith at hOk
  cases hp : parseOleanV4Header bin with
  | none => rw [hp] at hOk; contradiction
  | some hdr =>
    rw [hp] at hOk
    by_cases hs : 96 + hdr.payloadBytes.toNat ≤ bin.size
    · simp only [hs, ite_true, OleanRegion.readCtor, Bind.bind, Except.bind] at hOk
      cases hr : (OleanRegion.mk bin hdr directByte []).readObjHdr hdr.rootObjectPtr with
      | error e => rw [hr] at hOk; contradiction
      | ok pair =>
        refine ⟨hdr, pair.2, ?_⟩
        simp [validateOleanV4, hp, Nat.not_lt.mpr hs, readCompactObject, hr, Except.toOption]
    · simp only [hs, ite_false] at hOk
      contradiction

theorem decodeOleanToKEnv_rejects_bad_header {bin : ByteArray}
    (hBad : parseOleanV4Header bin = none) :
    decodeOleanToKEnv bin = .error .invalidHeader := by
  unfold decodeOleanToKEnv decodeOleanModuleData decodeWith
  rw [hBad]
  rfl

/-! ## Synthetic Real-Layout `.olean` v4 Builder, End-to-End Round-Trip & `#tooth` Adversarial Refusals -/

namespace OleanTestBuilder

def testBase : UInt64 := 0x31fc9d500000

/-- Linear-time compacted region builder matching Lean 4.37.1's exact on-disk layout. -/
structure Buf where
  bytesRev : List UInt8 := [] -- reversed payload starting at file offset 104 (`testBase + 104`)
  len      : Nat := 0

def Buf.nextOff (b : Buf) : Nat := 104 + b.len
def Buf.nextPtr (b : Buf) : UInt64 := testBase + (b.nextOff).toUInt64

def u16Le (w : UInt16) : List UInt8 :=
  [(w &&& 0xFF).toUInt8, ((w >>> 8) &&& 0xFF).toUInt8]

def u64Le (w : UInt64) : List UInt8 :=
  u32LeBytes w.toUInt32 ++ u32LeBytes (w >>> 32).toUInt32

def pad8 (bs : List UInt8) : List UInt8 :=
  let rem := bs.length % 8
  if rem == 0 then bs else bs ++ List.replicate (8 - rem) 0

def boxScalar (n : Nat) : UInt64 := ((n.toUInt64) <<< 1) ||| 1

def Buf.emitRaw (b : Buf) (bs : List UInt8) : UInt64 × Buf :=
  let ptr := b.nextPtr
  let p := pad8 bs
  (ptr, { bytesRev := p.reverse ++ b.bytesRev, len := b.len + p.length })

def Buf.emitCtor (b : Buf) (tag : UInt8) (objs : List UInt64) (scalars : List UInt8 := []) : UInt64 × Buf :=
  let rawSz := 8 + 8 * objs.length + scalars.length
  let csSz := if rawSz % 8 == 0 then rawSz else rawSz + (8 - rawSz % 8)
  let hdr := [0, 0, 0, 0] ++ u16Le csSz.toUInt16 ++ [objs.length.toUInt8, tag]
  let objBytes := objs.flatMap u64Le
  b.emitRaw (hdr ++ objBytes ++ scalars)

def Buf.emitArray (b : Buf) (elems : List UInt64) : UInt64 × Buf :=
  let hdr := [0, 0, 0, 0, 1, 0, 0, 246]
  let sz := elems.length.toUInt64
  b.emitRaw (hdr ++ u64Le sz ++ u64Le sz ++ elems.flatMap u64Le)

def Buf.emitString (b : Buf) (s : String) : UInt64 × Buf :=
  let utf8 := s.toUTF8.data.toList
  let sz := (utf8.length + 1).toUInt64
  let hdr := [0, 0, 0, 0, 1, 0, 0, 249]
  b.emitRaw (hdr ++ u64Le sz ++ u64Le sz ++ u64Le s.length.toUInt64 ++ utf8 ++ [0])

def Buf.emitMpz (b : Buf) (limbs : List UInt64) : UInt64 × Buf :=
  let ptr := b.nextPtr
  let limbPtr := ptr + 24
  let csSz := 24 + 8 * limbs.length
  let hdr := [0, 0, 0, 0] ++ u16Le csSz.toUInt16 ++ [0, 250]
  let n := limbs.length.toUInt32
  b.emitRaw (hdr ++ u32LeBytes n ++ u32LeBytes n ++ u64Le limbPtr ++ limbs.flatMap u64Le)

def Buf.emitList (b : Buf) (elems : List UInt64) : UInt64 × Buf :=
  elems.foldr (init := (boxScalar 0, b)) fun el (tl, cur) => cur.emitCtor 1 [el, tl]

def Buf.emitNameStr (b : Buf) (pre : UInt64) (s : String) : UInt64 × Buf :=
  let (sp, b) := b.emitString s
  b.emitCtor 1 [pre, sp] (List.replicate 8 0)

def Buf.emitNameNum (b : Buf) (pre : UInt64) (n : Nat) : UInt64 × Buf :=
  b.emitCtor 2 [pre, boxScalar n] (List.replicate 8 0)

def Buf.finalize (b : Buf) (rootPtr : UInt64) : ByteArray :=
  let payloadBytes := (8 + b.len).toUInt64
  let hdr : OleanV4Header := {
    toolchain := [52, 46, 51, 55, 46, 49] ++ List.replicate 27 0
    commit := "6be762c4573d467cf3159beda61a8e74cc269a36".toUTF8.data.toList
    baseAddr := testBase
    payloadBytes := payloadBytes
    rootObjectPtr := rootPtr }
  ByteArray.mk ⟨(encodeOleanV4Header hdr).data.toList ++ b.bytesRev.reverse⟩

/-- Compact byte-authentic Lean 4.37.1 `.olean` v4 image of `sampleLeanPlugin` (`Mach.inc`
    wrapped in `Expr.mdata` + `Mach.bump`), proving exact `.olean -> KEnv -> X64/Arm64 plugin`! -/
def samplePluginOleanV4 : ByteArray :=
  let b : Buf := {}
  let anon := boxScalar 0
  let (nMach, b)   := b.emitNameStr anon "Mach"
  let (nInc, b)    := b.emitNameStr nMach "inc"
  let (nBump, b)   := b.emitNameStr nMach "bump"
  let (nNat, b)    := b.emitNameStr anon "Nat"
  let (nNatAdd, b) := b.emitNameStr nNat "add"
  let (nX, b)      := b.emitNameStr anon "x"
  let usEmpty := boxScalar 0
  let (eNat, b)     := b.emitCtor 4 [nNat, usEmpty] (List.replicate 8 0)
  let (eNatAdd, b)  := b.emitCtor 4 [nNatAdd, usEmpty] (List.replicate 8 0)
  let (eB0, b)      := b.emitCtor 0 [boxScalar 0] (List.replicate 8 0)
  let (lit1, b)     := b.emitCtor 0 [boxScalar 1]
  let (eLit1, b)    := b.emitCtor 9 [lit1] (List.replicate 8 0)
  let (eTyNatNat, b) := b.emitCtor 7 [nX, eNat, eNat] (List.replicate 16 0)
  let (eAdd1, b)    := b.emitCtor 5 [eNatAdd, eB0] (List.replicate 8 0)
  let (eAdd2, b)    := b.emitCtor 5 [eAdd1, eLit1] (List.replicate 8 0)
  let (eIncRaw, b)  := b.emitCtor 6 [nX, eNat, eAdd2] (List.replicate 16 0)
  let (eIncVal, b)  := b.emitCtor 10 [boxScalar 0, eIncRaw] (List.replicate 8 0)
  let (eIncC, b)    := b.emitCtor 4 [nInc, usEmpty] (List.replicate 8 0)
  let (eApp1, b)    := b.emitCtor 5 [eIncC, eB0] (List.replicate 8 0)
  let (eApp2, b)    := b.emitCtor 5 [eIncC, eApp1] (List.replicate 8 0)
  let (eBumpVal, b) := b.emitCtor 6 [nX, eNat, eApp2] (List.replicate 16 0)
  let mkDefn (b : Buf) (nm ty val : UInt64) : UInt64 × Buf :=
    let (cv, b) := b.emitCtor 0 [nm, usEmpty, ty]
    let (allL, b) := b.emitList [nm]
    let (dv, b) := b.emitCtor 0 [cv, val, boxScalar 1, allL] [1, 0, 0, 0, 0, 0, 0, 0]
    b.emitCtor 1 [dv]
  let (ciInc, b)  := mkDefn b nInc eTyNatNat eIncVal
  let (ciBump, b) := mkDefn b nBump eTyNatNat eBumpVal
  let (emptyArr, b) := b.emitArray []
  let (cnArr, b) := b.emitArray [nInc, nBump]
  let (ciArr, b) := b.emitArray [ciInc, ciBump]
  let (rootPtr, b) := b.emitCtor 0 [emptyArr, cnArr, ciArr, emptyArr, emptyArr, boxScalar 0, boxScalar 0] [0, 0, 0, 0, 0, 0, 0, 0]
  b.finalize rootPtr

/-- Byte-authentic Lean 4.37.1 `.olean` v4 image containing:
    - `inductive Token | mk` + `Token.rec` (with `RecursorRule`),
    - 128-bit `LeanMPZ` (`123456789012345678901234567890`), `LeanString` (`"hi"`),
    - `thm`, `opaque` + `Lean.externAttr` (`"lean_nat_add"`), `quotInfo` (`Quot.mk`),
      and `Lean.Compiler.CSimp.ext`. -/
def sampleFullOleanV4 : ByteArray :=
  let b : Buf := {}
  let anon := boxScalar 0
  let (nNat, b)     := b.emitNameStr anon "Nat"
  let (nTok, b)     := b.emitNameStr anon "Token"
  let (nTokMk, b)   := b.emitNameStr nTok "mk"
  let (nTokRec, b)  := b.emitNameStr nTok "rec"
  let (nU, b)       := b.emitNameStr anon "u"
  let (nBig, b)     := b.emitNameStr anon "bigNat"
  let (nStr, b)     := b.emitNameStr anon "greeting"
  let (nExt, b)     := b.emitNameStr anon "extAdd"
  let (nQ, b)       := b.emitNameStr anon "Quot"
  let (nQMk, b)     := b.emitNameStr nQ "mk"
  let (nSlow, b)    := b.emitNameStr anon "slowBump"
  let (nFast, b)    := b.emitNameStr anon "fastBump"
  let (nThm, b)     := b.emitNameStr anon "slowBump_eq_fastBump"
  let (nLean, b)    := b.emitNameStr anon "Lean"
  let (nExtAttr, b) := b.emitNameStr nLean "externAttr"
  let (nComp, b)    := b.emitNameStr nLean "Compiler"
  let (nCSimp, b)   := b.emitNameStr nComp "CSimp"
  let (nCExt, b)    := b.emitNameStr nCSimp "ext"
  let (nAll, b)     := b.emitNameStr anon "all"
  let lvlZero := boxScalar 0
  let (lvlOne, b) := b.emitCtor 1 [lvlZero] (List.replicate 8 0)
  let (lvlParamU, b) := b.emitCtor 4 [nU] (List.replicate 8 0)
  let usEmpty := boxScalar 0
  let (eNat, b) := b.emitCtor 4 [nNat, usEmpty] (List.replicate 8 0)
  let (eB0, b) := b.emitCtor 0 [boxScalar 0] (List.replicate 8 0)
  -- `bigNat := 123456789012345678901234567890` via real 2-limb LeanMPZ!
  let (mpzBig, b) := b.emitMpz [0xc373e0ee4e3f0ad2, 0x000000018ee90ff6]
  let (litBig, b) := b.emitCtor 0 [mpzBig]
  let (eBigVal, b) := b.emitCtor 9 [litBig] (List.replicate 8 0)
  -- `greeting := "hi"`
  let (sHi, b) := b.emitString "hi"
  let (litHi, b) := b.emitCtor 1 [sHi]
  let (eHiVal, b) := b.emitCtor 9 [litHi] (List.replicate 8 0)
  -- `Token` inductive + `Token.mk` + `Token.rec`
  let (eType0, b) := b.emitCtor 3 [lvlOne] (List.replicate 8 0)
  let (eTok, b) := b.emitCtor 4 [nTok, usEmpty] (List.replicate 8 0)
  let (eSortU, b) := b.emitCtor 3 [lvlParamU] (List.replicate 8 0)
  let (lpsU, b) := b.emitList [nU]
  let (allTok, b) := b.emitList [nTok]
  let (ctorsTok, b) := b.emitList [nTokMk]
  let (cvTok, b) := b.emitCtor 0 [nTok, usEmpty, eType0]
  let (ivTok, b) := b.emitCtor 0 [cvTok, boxScalar 0, boxScalar 0, allTok, ctorsTok, boxScalar 0] [0, 0, 0, 0, 0, 0, 0, 0]
  let (ciTok, b) := b.emitCtor 5 [ivTok]
  let (cvTokMk, b) := b.emitCtor 0 [nTokMk, usEmpty, eTok]
  let (ctTokMk, b) := b.emitCtor 0 [cvTokMk, nTok, boxScalar 0, boxScalar 0, boxScalar 0] [0, 0, 0, 0, 0, 0, 0, 0]
  let (ciTokMk, b) := b.emitCtor 6 [ctTokMk]
  let (ruleTok, b) := b.emitCtor 0 [nTokMk, boxScalar 0, eB0]
  let (rulesTok, b) := b.emitList [ruleTok]
  let (cvTokRec, b) := b.emitCtor 0 [nTokRec, lpsU, eSortU]
  let (rvTok, b) := b.emitCtor 0 [cvTokRec, allTok, boxScalar 0, boxScalar 0, boxScalar 1, boxScalar 1, rulesTok] [1, 0, 0, 0, 0, 0, 0, 0]
  let (ciTokRec, b) := b.emitCtor 7 [rvTok]
  let mkDefn (b : Buf) (nm ty val : UInt64) : UInt64 × Buf :=
    let (cv, b) := b.emitCtor 0 [nm, usEmpty, ty]
    let (dv, b) := b.emitCtor 0 [cv, val, boxScalar 1, usEmpty] [1, 0, 0, 0, 0, 0, 0, 0]
    b.emitCtor 1 [dv]
  let (ciBig, b)  := mkDefn b nBig eNat eBigVal
  let (ciStr, b)  := mkDefn b nStr eNat eHiVal
  -- `thmInfo`
  let (cvThm, b)    := b.emitCtor 0 [nThm, usEmpty, eType0]
  let (tvThm, b)    := b.emitCtor 0 [cvThm, eB0, usEmpty]
  let (ciThm, b)    := b.emitCtor 2 [tvThm]
  -- `extAdd` (opaqueInfo + Lean.externAttr "lean_nat_add")
  let (cvExt, b)    := b.emitCtor 0 [nExt, usEmpty, eNat]
  let (ovExt, b)    := b.emitCtor 0 [cvExt, eB0, usEmpty] [0, 0, 0, 0, 0, 0, 0, 0]
  let (ciExt, b)    := b.emitCtor 3 [ovExt]
  -- `Quot.mk` (quotInfo, kind = 1)
  let (cvQMk, b)    := b.emitCtor 0 [nQMk, usEmpty, eType0]
  let (qvQMk, b)    := b.emitCtor 0 [cvQMk] [1, 0, 0, 0, 0, 0, 0, 0]
  let (ciQMk, b)    := b.emitCtor 4 [qvQMk]
  -- Arrays for ModuleData
  let (emptyArr, b) := b.emitArray []
  let (cnArr, b) := b.emitArray [nTok, nTokMk, nTokRec, nBig, nStr, nThm, nExt, nQMk]
  let (ciArr, b) := b.emitArray [ciTok, ciTokMk, ciTokRec, ciBig, ciStr, ciThm, ciExt, ciQMk]
  -- ModuleData.entries: Lean.externAttr + Lean.Compiler.CSimp.ext
  let (sLeanNatAdd, b) := b.emitString "lean_nat_add"
  let (extStd, b)      := b.emitCtor 2 [nAll, sLeanNatAdd]
  let (extList, b)     := b.emitList [extStd]
  let (extPair, b)     := b.emitCtor 0 [nExt, extList]
  let (extItemsArr, b) := b.emitArray [extPair]
  let (extModEntry, b) := b.emitCtor 0 [nExtAttr, extItemsArr]
  let (csimpCore, b)   := b.emitCtor 0 [nSlow, nFast, nThm]
  let (csimpWrap, b)   := b.emitCtor 0 [csimpCore]
  let (csimpArr, b)    := b.emitArray [csimpWrap]
  let (csimpModEnt, b) := b.emitCtor 0 [nCExt, csimpArr]
  let (entriesArr, b)  := b.emitArray [extModEntry, csimpModEnt]
  let (rootPtr, b) := b.emitCtor 0 [emptyArr, cnArr, ciArr, emptyArr, entriesArr, boxScalar 0, boxScalar 0] [0, 0, 0, 0, 0, 0, 0, 0]
  b.finalize rootPtr

/-- Build a minimal ModuleData wrapping a single `defnInfo` whose name/value pointer is crafted
    adversarially for `#tooth` refusal proofs. -/
def mkAdversarialSingleDefOlean (buildBody : Buf → UInt64 × UInt64 × Buf) : ByteArray :=
  let b : Buf := {}
  let (nmPtr, valPtr, b) := buildBody b
  let (eSort0, b) := b.emitCtor 3 [boxScalar 0] (List.replicate 8 0)
  let (cv, b) := b.emitCtor 0 [nmPtr, boxScalar 0, eSort0]
  let (dv, b) := b.emitCtor 0 [cv, valPtr, boxScalar 1, boxScalar 0] [1, 0, 0, 0, 0, 0, 0, 0]
  let (ci, b) := b.emitCtor 1 [dv]
  let (emptyArr, b) := b.emitArray []
  let (cnArr, b) := b.emitArray [nmPtr]
  let (ciArr, b) := b.emitArray [ci]
  let (rootPtr, b) := b.emitCtor 0 [emptyArr, cnArr, ciArr, emptyArr, emptyArr, boxScalar 0, boxScalar 0] [0, 0, 0, 0, 0, 0, 0, 0]
  b.finalize rootPtr

/-- #tooth payload 1: `Name.str` whose `pre` pointer points to ITSELF! -/
def selfCyclicNameOlean : ByteArray :=
  mkAdversarialSingleDefOlean fun b =>
    let (sA, b) := b.emitString "loop"
    let selfPtr := b.nextPtr
    let (nmCycle, b) := b.emitCtor 1 [selfPtr, sA] (List.replicate 8 0)
    let (eB0, b) := b.emitCtor 0 [boxScalar 0] (List.replicate 8 0)
    (nmCycle, eB0, b)

/-- #tooth payload 2: 2-node cyclic `Expr.app` (`A → B → A`)! -/
def twoCycleExprOlean : ByteArray :=
  mkAdversarialSingleDefOlean fun b =>
    let (nm, b) := b.emitNameStr (boxScalar 0) "cyc"
    let ptrA := b.nextPtr
    let ptrB := ptrA + 32
    let (_, b) := b.emitCtor 5 [ptrB, ptrB] (List.replicate 8 0)
    let (_, b) := b.emitCtor 5 [ptrA, ptrA] (List.replicate 8 0)
    (nm, ptrA, b)

/-- #tooth payload 3: out-of-window pointer (`testBase + 0x100000`). -/
def outOfWindowPtrOlean : ByteArray :=
  mkAdversarialSingleDefOlean fun b =>
    let (nm, b) := b.emitNameStr (boxScalar 0) "oob"
    (nm, testBase + 0x100000, b)

/-- #tooth payload 4: unaligned even pointer (`testBase + 106`). -/
def unalignedPtrOlean : ByteArray :=
  mkAdversarialSingleDefOlean fun b =>
    let (nm, b) := b.emitNameStr (boxScalar 0) "unaligned"
    (nm, testBase + 106, b)

/-- #tooth payload 5: null pointer (`0`). -/
def nullPtrOlean : ByteArray :=
  mkAdversarialSingleDefOlean fun b =>
    let (nm, b) := b.emitNameStr (boxScalar 0) "nullp"
    (nm, 0, b)

/-- #tooth payload 6: non-persistent object (`rc = 1` instead of `0`). -/
def nonPersistentRcOlean : ByteArray :=
  mkAdversarialSingleDefOlean fun b =>
    let (nm, b) := b.emitNameStr (boxScalar 0) "rc1"
    -- Emit an `Expr.bvar` header with `rc = 1` instead of `0`
    let (badExpr, b) := b.emitRaw ([1, 0, 0, 0, 24, 0, 1, 0] ++ u64Le (boxScalar 0) ++ List.replicate 8 0)
    (nm, badExpr, b)

/-- #tooth payload 7: truncated `LeanArray` (`size = 999` exceeding region) and overflow `size = 0x2000000000000000`. -/
def truncatedArrayOlean (fakeSize : UInt64) : ByteArray :=
  let b : Buf := {}
  let (emptyArr, b) := b.emitArray []
  let (badArr, b) := b.emitRaw ([0, 0, 0, 0, 1, 0, 0, 246] ++ u64Le fakeSize ++ u64Le fakeSize)
  let (rootPtr, b) := b.emitCtor 0 [emptyArr, badArr, badArr, emptyArr, emptyArr, boxScalar 0, boxScalar 0] [0, 0, 0, 0, 0, 0, 0, 0]
  b.finalize rootPtr

/-- #tooth payload 8: truncated `LeanString` (`size = 500` exceeding region) and non-NUL `LeanString`. -/
def badStringOlean (fakeSize : UInt64) (lastByte : UInt8) : ByteArray :=
  mkAdversarialSingleDefOlean fun b =>
    let (nm, b) := b.emitNameStr (boxScalar 0) "badstr"
    let (badS, b) := b.emitRaw ([0, 0, 0, 0, 1, 0, 0, 249] ++
      u64Le fakeSize ++ u64Le fakeSize ++ u64Le 1 ++ [0x41, lastByte])
    let (lit, b) := b.emitCtor 1 [badS]
    let (eLit, b) := b.emitCtor 9 [lit] (List.replicate 8 0)
    (nm, eLit, b)

/-- #tooth payload 9: negative `LeanMPZ` (`mp_size = -1 = 0xFFFFFFFF`). -/
def negativeMpzOlean : ByteArray :=
  mkAdversarialSingleDefOlean fun b =>
    let (nm, b) := b.emitNameStr (boxScalar 0) "negmpz"
    let limbPtr := b.nextPtr + 24
    let (badMpz, b) := b.emitRaw ([0, 0, 0, 0, 32, 0, 0, 250] ++
      u32LeBytes 1 ++ u32LeBytes 0xFFFFFFFF ++ u64Le limbPtr ++ u64Le 1)
    let (lit, b) := b.emitCtor 0 [badMpz]
    let (eLit, b) := b.emitCtor 9 [lit] (List.replicate 8 0)
    (nm, eLit, b)

end OleanTestBuilder

private def sampleChecks (decode : ByteArray → Except OleanDecodeError KEnv) : Prop :=
    (match decode OleanTestBuilder.sampleFullOleanV4 with
     | .ok env =>
       let hasBigNat := match env.findDecl? (KName.mkSimple "bigNat") with
         | some (.defn _ [] _ (.lit (.natVal 123456789012345678901234567890)) none) => true
         | _ => false
       let hasGreeting := match env.findDecl? (KName.mkSimple "greeting") with
         | some (.defn _ [] _ (.lit (.strVal "hi")) none) => true
         | _ => false
       let hasExtern := match env.findDecl? (KName.mkSimple "extAdd") with
         | some (.defn _ [] _ _ (some "lean_nat_add")) => true
         | _ => false
       let hasInd := (env.findIndType? (KName.mkSimple "Token")).isSome &&
         (env.findCtor? (KName.mkStr2 "Token" "mk")).isSome &&
         (env.findRec? (KName.mkStr2 "Token" "rec")).isSome
       let hasQuot := match env.findDecl? (KName.mkStr2 "Quot" "mk") with
         | some (.quotDecl _ [] _ .ctor) => true
         | _ => false
       let hasCsimp := env.csimpRules == [{
         srcConst := KName.mkSimple "slowBump",
         targetConst := KName.mkSimple "fastBump",
         proofThm := KName.mkSimple "slowBump_eq_fastBump" }]
       hasBigNat && hasGreeting && hasExtern && hasInd && hasQuot && hasCsimp
     | .error _ => false) = true

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 131072 in
/-- **Full-Construct `.olean` v4 Decoder Round-Trip Witness:**
    Decodes `sampleFullOleanV4` (128-bit `LeanMPZ` = `123456789012345678901234567890`,
    `LeanString` = `"hi"`, `inductive Token | mk` + `Token.rec` + `RecursorRule`, `thm`,
    `Quot.mk`, `opaque` + `Lean.externAttr` `"lean_nat_add"`, and `Lean.Compiler.CSimp.ext`). -/
theorem sampleFullOleanV4_decodes_all_constructs : sampleChecks decodeOleanToKEnv := by
  refine Eq.mpr (congrArg sampleChecks decodePacked_eq) ?_
  unfold sampleChecks
  decide +kernel

private def refusals (decode : ByteArray → Except OleanDecodeError KEnv) : Prop :=
    (match decode OleanTestBuilder.selfCyclicNameOlean with
     | .error (.cyclicPointer _) => true | _ => false) = true ∧
    (match decode OleanTestBuilder.twoCycleExprOlean with
     | .error (.cyclicPointer _) => true | _ => false) = true ∧
    (match decode OleanTestBuilder.outOfWindowPtrOlean with
     | .error (.invalidPointer _) => true | _ => false) = true ∧
    (match decode OleanTestBuilder.unalignedPtrOlean with
     | .error (.invalidPointer _) => true | _ => false) = true ∧
    (match decode OleanTestBuilder.nullPtrOlean with
     | .error .nullPointer => true | _ => false) = true ∧
    (match decode OleanTestBuilder.nonPersistentRcOlean with
     | .error (.nonPersistentRc _ 1) => true | _ => false) = true ∧
    (match decode (OleanTestBuilder.truncatedArrayOlean 999) with
     | .error (.invalidArray _) => true | _ => false) = true ∧
    (match decode (OleanTestBuilder.truncatedArrayOlean 0x2000000000000000) with
     | .error (.invalidArray _) => true | _ => false) = true ∧
    (match decode (OleanTestBuilder.badStringOlean 500 0) with
     | .error (.invalidString _) => true | _ => false) = true ∧
    (match decode (OleanTestBuilder.badStringOlean 2 0x42) with
     | .error (.invalidString _) => true | _ => false) = true ∧
    (match decode OleanTestBuilder.negativeMpzOlean with
     | .error (.invalidMpz _) => true | _ => false) = true

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
/-- `#tooth` adversarial `.olean` refusal witness: deterministically refuses self-cyclic pointers,
    2-node `Expr` cycles, out-of-window pointers, unaligned pointers, null pointers, non-persistent
    `rc != 0` objects, truncated and multiplication-overflow `LeanArray` headers, truncated and
    non-NUL `LeanString` payloads, and negative `LeanMPZ` integers without any out-of-bounds read! -/
theorem tooth_olean_graph_adversarial_refusals : refusals decodeOleanToKEnv := by
  refine Eq.mpr (congrArg refusals decodePacked_eq) ?_
  unfold refusals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
/-- #tooth. An invalid expression is never opened when its declaration
    is outside the requested cone. The same file fails on demand. -/
theorem tooth_demanded_bodies :
    let files := [OleanTestBuilder.nullPtrOlean]
    (match decodeOleanCone files [.mkSimple "other"] with
     | .ok c => c.indexed == 1 && c.decoded == 0
     | _ => false) = true ∧
    (match decodeOleanConeToKEnv files [.mkSimple "nullp"] with
     | .error .nullPointer => true
     | _ => false) = true := by decide +kernel

/-- #tooth. Out-of-bounds, null, and unaligned pointers must never hit the memo cache,
    even if an earlier valid entry is present at an aliasing modular offset. -/
theorem tooth_cached_rejects_invalid_ptrs :
    let r : OleanRegion := ⟨smallOlean, smallHeader, directByte, []⟩
    let m : Memo KName := .tree (NatTrie.empty.insert 14 (.mkSimple "valid"))
    cached? m r 0x31fc9d500070 = some (.mkSimple "valid") ∧
    cached? m r 0 = none ∧
    cached? m r 0x31fc9d500068 = none ∧
    cached? m r 0x31fc9d500078 = none ∧
    cached? m r 0x31fc9d500072 = none := by decide +kernel

/-- #tooth. A concrete `indBlock` in a later `.olean` overrides a stripped `axiomDecl` stub
    of the same inductive, constructor, or recursor name during `mergeKEnvs`. -/
theorem tooth_mergeKEnvs_indBlock_overrides_axiom :
    let n := KName.mkSimple "Color"
    let c := KName.mkStr2 "Color" "red"
    let stub : KEnv := { decls := [.axiomDecl n [] (.sort (.succ .zero)),
                                   .axiomDecl c [] (.const n [])] }
    let concrete : KEnv := { decls := [
      .indBlock [⟨n, [], .sort (.succ .zero), [n], [c], 0, 0, false, 0⟩]
        [⟨c, [], .const n [], n, 0, 0, 0⟩] []] }
    let merged := mergeKEnvs [stub, concrete]
    (merged.decls.any fun | .axiomDecl .. => true | _ => false) = false ∧
    (merged.findIndType? n).isSome = true ∧
    (merged.findCtor? c).isSome = true := by decide +kernel

/-- #tooth. `blockMembers` includes mutual recursors `rec_1` alongside `rec` so lazy cone
    decoding never drops secondary mutual-inductive recursors. -/
theorem tooth_mutual_blockMembers_recursors :
    let a := KName.mkSimple "Even"
    let b := KName.mkSimple "Odd"
    let iv : KIndTypeVal := ⟨a, [], .sort (.succ .zero), [a, b], [.mkStr2 "Even" "z"], 0, 0, true, 0⟩
    let ms := blockMembers 16 (.inductInfo iv)
    ms.contains (.str a "rec") = true ∧
    ms.contains (.str a "rec_1") = true ∧
    ms.contains b = true := by decide +kernel

/-- #tooth. In a multi-file cone, a `module` file (`isModule = true`) citing a `@[csimp]` proof
    theorem defined in a sibling `.olean` preserves that rule (whereas a stripped single-file
    `module` whose proof is only an `axiomInfo` still drops it). -/
theorem tooth_cross_file_module_csimp_preserved :
    let nat := KExpr.const (.mkSimple "Nat") []
    let src := KName.mkSimple "slowFn"
    let tgt := KName.mkSimple "fastFn"
    let thm := KName.mkSimple "slow_eq_fast"
    let rule : KCsimpRule := { srcConst := src, targetConst := tgt, proofThm := thm }
    let modConsts : List DecodedConstant := [
      .defnInfo ⟨src, [], nat⟩ (.lit (.natVal 1)) 1,
      .defnInfo ⟨tgt, [], nat⟩ (.lit (.natVal 1)) 1,
      .axiomInfo ⟨thm, [], .sort .zero⟩ ]
    let strippedOnly := assembleKEnv true modConsts (.small []) [rule]
    let withSiblingThm := assembleKEnv true modConsts (.small []) [rule] ((.small [] : Names).insert thm ())
    strippedOnly.csimpRules.isEmpty = true ∧
    withSiblingThm.csimpRules == [rule] := by decide +kernel

end Sinter.Frontend.OleanPlugin
