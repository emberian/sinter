/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UnboxContify
import Sinter.Frontend.LeanExpr
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host

set_option autoImplicit false
namespace Sinter.Frontend.OleanPlugin
open Sinter.Perceus Sinter.Ir Sinter.Backend Sinter.Cert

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

def checkCompactPtr (h : OleanV4Header) (p : UInt64) : Bool :=
  p.toNat % 8 == 0 &&
  h.baseAddr.toNat + 104 ≤ p.toNat &&
  p.toNat + 8 ≤ h.baseAddr.toNat + 96 + h.payloadBytes.toNat &&
  h.baseAddr.toNat + 96 + h.payloadBytes.toNat ≤ 2^64

private def paddedVersion (bs : List UInt8) :=
  let s := bs.takeWhile (· != 0)
  !s.isEmpty && s.length < 33 && s.all (fun b => 32 ≤ b && b ≤ 126) &&
    (bs.drop s.length).all (· == 0)

private def lowerHex (b : UInt8) := (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)

def OleanV4Header.valid (h : OleanV4Header) : Bool :=
  h.formatVersion == 4 && h.flags == 1 && h.toolchain.length == 33 &&
  paddedVersion h.toolchain && h.commit.length == 40 && h.commit.all lowerHex &&
  h.baseAddr.toNat % 4096 == 0 && h.payloadBytes.toNat % 8 == 0 &&
  checkCompactPtr h h.rootObjectPtr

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

def parseOleanV4Header (bin : ByteArray) : Option OleanV4Header :=
  (decodeHeader (bin.data.extract 0 104).toList).filter OleanV4Header.valid

structure CompactObjectHeader where
  rc : Int32
  csSize : UInt16
  other : UInt8
  tag : UInt8
  deriving DecidableEq, Repr

/-- Read only persistent object headers in the validated region. -/
def readCompactObject (bin : ByteArray) (h : OleanV4Header) (p : UInt64) :
    Option CompactObjectHeader := do
  if !checkCompactPtr h p then none else
  let off := p.toNat - h.baseAddr.toNat
  if off + 8 > bin.size then none else
  let (rc,[lo,hi,other,tag]) ← rdU32Le (bin.data.extract off (off+8)).toList | none
  if rc != 0 then none else
  return ⟨rc.toInt32,lo.toUInt16 ||| (hi.toUInt16 <<< 8),other,tag⟩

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
  simp [checkCompactPtr] at hp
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
  simp only [OleanV4Header.valid,Bool.and_eq_true,beq_iff_eq] at ha
  have hvlen : h.toolchain.length = 33 := ha.1.1.1.1.1.1.2
  have hclen : h.commit.length = 40 := ha.1.1.1.1.2
  have len : (encodeOleanV4Header h).data.size = 104 := by
    simp [encodeOleanV4Header,hw,hvlen,hclen]
  unfold parseOleanV4Header
  rw [← len,Array.extract_size]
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

#trjitt_verify_axioms smallHeader_valid
#trjitt_verify_axioms smallOlean_valid
#trjitt_verify_axioms halves
#trjitt_verify_axioms read_pair
#trjitt_verify_axioms read_word
#trjitt_verify_axioms read_last
#trjitt_verify_axioms split_bytes
#trjitt_verify_axioms parseOleanV4Header_valid

#trjitt_verify_axioms parseOleanV4Header_encodeOleanV4Header
#trjitt_verify_axioms checkCompactPtr_in_bounds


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

#trjitt_verify_axioms tooth_compact_mutations


/-! Lean's C symbol spelling. String components use fixed-width hexadecimal
    escapes of Unicode scalar values. A leading 00 distinguishes a string
    from an index or escape and separates adjacent underscore sequences. -/
namespace Symbol

abbrev Text := List Char
abbrev Part := Sum String Nat

def parts : KName → List Part
  | .anonymous => []
  | .num p n => parts p ++ [.inr n]
  | .str p s => parts p ++ [.inl s]

def nibble (n : Nat) := Char.ofNat (if n < 10 then n+48 else n+87)

def hex : Nat → Nat → Text
  | 0, _ => []
  | k+1, n => hex k (n/16) ++ [nibble (n%16)]

def digit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 97 ≤ c.toNat && c.toNat ≤ 102 then some (c.toNat - 87)
  else none

def readHex : Nat → Nat → Text → Option (Nat × Text)
  | 0, n, cs => some (n,cs)
  | _+1, _, [] => none
  | k+1, n, c::cs => (digit? c).bind fun v => readHex k (16*n+v) cs

def escaped : Text → Option (Nat × Text)
  | 'x'::cs => readHex 2 0 cs
  | 'u'::cs => readHex 4 0 cs
  | 'U'::cs => readHex 8 0 cs
  | _ => none

def danger : Text → Bool
  | [] => true
  | c::cs => if c == '_' then danger cs else c.isDigit || (escaped (c::cs)).isSome

def encodeChar (c : Char) : Text :=
  if c.isAlphanum then [c]
  else if c == '_' then ['_','_']
  else if c.toNat < 256 then '_'::'x'::hex 2 c.toNat
  else if c.toNat < 65536 then '_'::'u'::hex 4 c.toNat
  else '_'::'U'::hex 8 c.toNat

def raw (cs : Text) := cs.flatMap encodeChar

def trailing : Text → Bool
  | [] => false
  | c::cs => if cs.isEmpty then c == '_' else trailing cs

def spelling (force : Bool) : Part → Text
  | .inl s =>
    let cs := raw s.toList
    if force || danger cs then '0'::'0'::cs else cs
  | .inr n => Nat.toDigits 10 n ++ ['_']

def ends : Part → Bool
  | .inl s => trailing s.toList
  | .inr _ => false

def join : Text → Text
  | [] => []
  | c::cs => '_'::c::cs

def encode : Bool → List Part → Text
  | _, [] => []
  | force, p::ps => spelling force p ++ join (encode (ends p) ps)

end Symbol

def mangleLeanSymbol (n : KName) : String :=
  String.ofList ('l'::'_'::Symbol.encode false (Symbol.parts n))




namespace Symbol

private theorem digit_nibble (n : Nat) (h : n < 16) : digit? (nibble n) = some n := by
  have hn : ∀ i : Fin 16, digit? (nibble i.val) = some i.val := by decide +kernel
  exact hn ⟨n,h⟩

private theorem read_extra (k n : Nat) (cs : Text) :
    readHex (k+1) n cs = (readHex k n cs).bind fun p => readHex 1 p.1 p.2 := by
  induction k generalizing n cs with
  | zero => rfl
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [readHex]
      cases digit? c with
      | none => rfl
      | some d => exact ih _ _

private theorem hex_ok (k n : Nat) (cs : Text) (h : n < 16^k) :
    readHex k 0 (hex k n ++ cs) = some (n,cs) := by
  induction k generalizing n cs with
  | zero => have : n = 0 := by omega
            subst n; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [read_extra, hex, List.append_assoc,ih _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)]
    change (digit? (nibble (n%16))).bind (fun v => some (16*(n/16)+v,cs)) = _
    rw [digit_nibble _ (Nat.mod_lt _ (by decide)),Option.bind_some,Nat.div_add_mod]

def even : Text → Bool
  | [] => true
  | c::cs => if c == '_' then !even cs else true

def readChar : Text → Option (Char × Text)
  | [] => none
  | c::cs =>
    if c != '_' then some (c,cs)
    else if even cs && !danger cs then none
    else if cs.head? == some '_' then some ('_',cs.tail)
    else (escaped cs).map fun (n,t) => (Char.ofNat n,t)

private def Good (xs : Text) := even xs = true ∨ danger xs = true

private theorem escape_ok (c : Char) (tail : Text) (h : c.isAlphanum = false) (hu : c ≠ '_') :
    ∃ d cs, encodeChar c ++ tail = '_'::d::cs ∧ d ≠ '_' ∧ escaped (d::cs) = some (c.toNat,tail) := by
  simp only [encodeChar,h,Bool.false_eq_true,beq_eq_false_iff_ne.mpr hu,ite_false]
  split
  next h1 => exact ⟨'x',_,rfl,by decide,hex_ok 2 _ _ h1⟩
  next =>
    split
    next h2 => exact ⟨'u',_,rfl,by decide,hex_ok 4 _ _ h2⟩
    next => exact ⟨'U',_,rfl,by decide,hex_ok 8 _ _ c.val.toNat_lt⟩

private theorem char_ok (c : Char) (tail : Text) (h : c = '_' → Good tail) :
    readChar (encodeChar c ++ tail) = some (c,tail) := by
  by_cases hu : c = '_'
  · subst c
    rcases h rfl with he|he <;>
      simp [encodeChar,show '_'.isAlphanum = false by rfl,readChar,even,danger,he]
  · cases ha : c.isAlphanum
    · obtain ⟨d,cs,he,hd,hs⟩ := escape_ok c tail ha hu
      rw [he]
      simp [readChar,even,danger,hd,hs]
    · simp [encodeChar,ha,readChar,hu]

private theorem hex_stop (k n : Nat) (a b : Text) (h : readHex k n a = none) :
    readHex k n (a ++ join b) = none := by
  induction k generalizing n a with
  | zero => contradiction
  | succ k ih =>
    cases a with
    | nil => cases b <;> rfl
    | cons c cs =>
      rw [List.cons_append,readHex]
      rw [readHex] at h
      cases hd : digit? c with
      | none => rfl
      | some d => rw [hd] at h; exact ih _ _ h

private theorem no_escape (c : Char) (a b : Text) (h : escaped (c::a) = none) :
    escaped (c::(a ++ join b)) = none := by
  by_cases hx : c = 'x'
  · subst c; exact hex_stop 2 0 a b h
  by_cases hu : c = 'u'
  · subst c; exact hex_stop 4 0 a b h
  by_cases hU : c = 'U'
  · subst c; exact hex_stop 8 0 a b h
  simp [escaped,hx,hu,hU]

private theorem clean_append (cs tail : Text) (h : danger cs = false) :
    danger (cs ++ join tail) = false ∧ even (cs ++ join tail) = even cs := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases hu : c = '_'
    · subst c
      simp only [danger,beq_self_eq_true,ite_true] at h
      simp [danger,even,(ih h).1,(ih h).2]
    · simp [danger,hu] at h
      simp [danger,even,hu,h.1,no_escape c cs tail h.2]

private theorem raw_good (cs tail : Text) (h : trailing cs = true → Good tail)
    (hn : cs ≠ []) : Good (raw cs ++ tail) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [raw,List.flatMap_cons,List.append_assoc]
    by_cases hu : c = '_'
    · subst c
      have hg : Good (raw cs ++ tail) := by
        cases cs with
        | nil => exact h rfl
        | cons d ds => exact ih h (by simp)
      simpa [Good,raw,encodeChar,show '_'.isAlphanum = false by rfl,even,danger] using hg
    · cases ha : c.isAlphanum
      · obtain ⟨d,us,he,hd,hs⟩ := escape_ok c (cs.flatMap encodeChar ++ tail) ha hu
        rw [he]
        exact .inr (by simp [danger,hd,hs])
      · exact .inl (by simp [encodeChar,ha,even,hu])

private theorem unguarded (cs tail : Text) (h : danger (raw cs) = false) :
    danger (raw cs ++ join tail) = false ∧ even (raw cs ++ join tail) = true := by
  obtain ⟨hd,he⟩ := clean_append _ tail h
  have hn : cs ≠ [] := by intro he; subst cs; contradiction
  have hg := raw_good cs [] (fun _ => .inl rfl) hn
  simp only [List.append_nil,Good,h,Bool.false_eq_true,or_false] at hg
  exact ⟨hd,he.trans hg⟩


private def StartsDigit (xs : Text) := ∃ c cs, xs = c::cs ∧ c.isDigit = true

private theorem digit_special {c : Char} (h : c.isDigit = true) :
    c ≠ '_' ∧ c ≠ 'x' ∧ c ≠ 'u' ∧ c ≠ 'U' := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> subst c <;> contradiction

private theorem num_lead (n : Nat) :
    ∃ d ds, Nat.toDigits 10 n = d::ds ∧ d.isDigit = true ∧ (d = '0' → ds = []) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · exact ⟨_,[],Nat.toDigits_of_lt_base h,by simp [Nat.isDigit_digitChar,h],fun _ => rfl⟩
    · rw [Nat.toDigits_of_base_le (by decide) (Nat.le_of_not_lt h)]
      obtain ⟨d,ds,he,hd,hz⟩ := ih (n/10) (by omega)
      refine ⟨d,ds ++ [(n%10).digitChar],by rw [he,List.cons_append],hd,?_⟩
      intro e
      have hv := Nat.ofDigitChars_ten_toDigits (n := n/10)
      rw [he,hz e,e] at hv
      have : n/10 = 0 := hv.symm.trans rfl
      omega

private theorem num_digits (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · simp [Nat.toDigits_of_lt_base h,Nat.isDigit_digitChar,h]
    · rw [Nat.toDigits_of_base_le (by decide) (Nat.le_of_not_lt h)]
      intro c hc
      rcases List.mem_append.mp hc with hm | hm
      · exact ih _ (show n/10 < n by omega) c hm
      · obtain rfl := List.mem_singleton.mp hm
        simp [Nat.isDigit_digitChar,Nat.mod_lt _ (show 0 < 10 by decide)]

private theorem sep (force : Bool) (ps : List Part) :
    readChar (join (encode force ps)) = none ∧
    (force = true → Good (join (encode force ps))) := by
  have num (xs : Text) (h : StartsDigit xs) :
      readChar (join xs) = none ∧ (force = true → Good (join xs)) := by
    obtain ⟨c,cs,rfl,hc⟩ := h
    obtain ⟨a,b,d,e⟩ := digit_special hc
    simp [Good,readChar,danger,escaped,a,b,d,e,hc,join]
  cases ps with
  | nil => exact ⟨rfl,fun _ => .inl rfl⟩
  | cons p ps =>
    rw [encode]
    cases p with
    | inr n =>
      obtain ⟨d,ds,he,hd,_⟩ := num_lead n
      apply num
      rw [spelling,he]
      exact ⟨_,_,rfl,hd⟩
    | inl s =>
      simp only [spelling]
      split
      · exact num _ ⟨_,_,rfl,rfl⟩
      next hh =>
        simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at hh
        obtain ⟨h₁,h₂⟩ := unguarded s.toList (encode (ends (.inl s)) ps) hh.2
        generalize raw s.toList ++ join (encode (ends (.inl s)) ps) = ys at *
        cases ys with
        | nil => contradiction
        | cons c cs =>
          simp only [join,readChar,h₁,h₂,hh.1]
          exact ⟨rfl,by simp⟩

def scan : Nat → Text → Text × Text
  | 0, xs => ([],xs)
  | k+1, xs =>
    match readChar xs with
    | none => ([],xs)
    | some (c,ys) =>
      let (ds,zs) := scan k ys
      (c::ds,zs)

private theorem scan_ok (cs tail : Text) (hf : trailing cs = true → Good tail)
    (stop : readChar tail = none) (k : Nat) (hk : cs.length ≤ k) :
    scan k (raw cs ++ tail) = (cs,tail) := by
  induction cs generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => change scan (k+1) tail = _; rw [scan,stop]
  | cons c cs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have ha : trailing cs = true → Good tail := by
        cases cs with
        | nil => simp [trailing]
        | cons => exact hf
      have hg : c = '_' → Good (raw cs ++ tail) := by
        intro e
        cases cs with
        | nil => subst c; exact hf rfl
        | cons d ds => exact raw_good _ _ ha (by simp)
      change scan (k+1) ((encodeChar c ++ raw cs) ++ tail) = _
      rw [List.append_assoc,scan,char_ok c _ hg]
      simp only [ih ha k (Nat.le_of_succ_le_succ hk)]

private theorem raw_length (cs : Text) : cs.length ≤ (raw cs).length := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    change cs.length + 1 ≤ (encodeChar c ++ raw cs).length
    have hg : 0 < (encodeChar c).length := by
      unfold encodeChar
      repeat' first | split | solve | simp
    rw [List.length_append]; omega


private def asString (cs : Text) : Part × Text :=
  let (s,t) := scan cs.length cs
  (.inl (String.ofList s),t.tail)

private def readPart (cs : Text) : Part × Text :=
  if cs.head?.any Char.isDigit then
    if cs.take 2 == ['0','0'] then asString (cs.drop 2)
    else (.inr (Nat.ofDigitChars 10 (cs.takeWhile Char.isDigit) 0),
      ((cs.dropWhile Char.isDigit).tail).tail)
  else asString cs

private theorem splitDigits (cs tail : Text) (h : ∀ c ∈ cs, c.isDigit = true) :
    (cs ++ '_'::tail).takeWhile Char.isDigit = cs ∧
    (cs ++ '_'::tail).dropWhile Char.isDigit = '_'::tail := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun d hd => h d (by simp [hd]))
    simp [h c (by simp),h₁,h₂]

private theorem join_tail (tail : Text) : (join tail).tail = tail := by cases tail <;> rfl

private theorem read_num (n : Nat) (tail : Text) :
    readPart (Nat.toDigits 10 n ++ '_'::join tail) = (.inr n,tail) := by
  obtain ⟨d,ds,he,hd,hz⟩ := num_lead n
  have h₁ : (Nat.toDigits 10 n ++ '_'::join tail).head?.any Char.isDigit = true := by
    rw [he]; exact hd
  have h₂ : ((Nat.toDigits 10 n ++ '_'::join tail).take 2 == ['0','0']) = false := by
    rw [he]
    by_cases e : d = '0'
    · rw [hz e,e]; rfl
    · simp [e]
  obtain ⟨ht,hb⟩ := splitDigits _ (join tail) (num_digits n)
  simp only [readPart,h₁,h₂,ite_true,Bool.false_eq_true,ite_false,ht,hb,
    Nat.ofDigitChars_ten_toDigits,List.tail_cons,join_tail]

private theorem read_str (s : String) (force : Bool) (ps : List Part) :
    readPart (spelling force (.inl s) ++ join (encode (trailing s.toList) ps)) =
      (.inl s,encode (trailing s.toList) ps) := by
  let rest := encode (trailing s.toList) ps
  have ht : asString (raw s.toList ++ join rest) = (.inl s,rest) := by
    unfold asString
    obtain ⟨h₁,h₂⟩ := sep (trailing s.toList) ps
    rw [scan_ok _ _ h₂ h₁ _ (by rw [List.length_append]; have := raw_length s.toList; omega)]
    simp [join_tail,rest]
  simp only [spelling]
  split
  · exact ht
  next h =>
    have hn : danger (raw s.toList) = false := by simp at h; exact h.2
    have hx := (unguarded s.toList rest hn).1
    have h₀ : ∀ cs, danger cs = false → cs.head?.any Char.isDigit = false := by
      intro cs he
      cases cs with
      | nil => rfl
      | cons c cs =>
        by_cases h : c = '_'
        · subst c; rfl
        · have := he
          simp [danger,h] at this
          exact this.1
    rw [readPart, h₀ _ hx]
    exact ht

private theorem read_ok (p : Part) (force : Bool) (ps : List Part) :
    readPart (encode force (p::ps)) = (p,encode (ends p) ps) := by
  cases p with
  | inl s => exact read_str s force ps
  | inr n =>
    rw [encode,spelling,List.append_assoc]
    exact read_num _ _

private theorem nonempty (force : Bool) (p : Part) : spelling force p ≠ [] := by
  cases p with
  | inr n => simp [spelling]
  | inl s =>
    simp only [spelling]
    split
    · simp
    next h => intro e; rw [e] at h; exact h (by cases force <;> rfl)

private theorem encoded_len (force : Bool) (ps : List Part) :
    ps.length ≤ (encode force ps).length := by
  induction ps generalizing force with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have h₁ : 0 < (spelling force p).length :=
      Nat.pos_of_ne_zero fun h => nonempty _ _ (List.length_eq_zero_iff.mp h)
    have h₂ (xs : Text) : xs.length ≤ (join xs).length := by cases xs <;> simp [join]
    have := Nat.le_trans (ih (ends p)) (h₂ _)
    rw [encode,List.length_append,List.length_cons]
    omega

def decode : Nat → Text → List Part
  | 0, _ => []
  | k+1, cs =>
    if cs.isEmpty then [] else
    let (p,rest) := readPart cs
    p::decode k rest

private theorem decode_encode (ps : List Part) (force : Bool) (k : Nat) (hk : ps.length ≤ k) :
    decode k (encode force ps) = ps := by
  induction ps generalizing force k with
  | nil => cases k <;> rfl
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hn : (encode force (p::ps)).isEmpty = false := by simp [encode,nonempty]
      simp only [decode,hn,Bool.false_eq_true,ite_false,read_ok,
        ih _ k (Nat.le_of_succ_le_succ hk)]

def rebuild (xs : List Part) : KName :=
  xs.foldl (fun n p => match p with | .inl s => .str n s | .inr i => .num n i) .anonymous

private theorem rebuild_parts (n : KName) : rebuild (parts n) = n := by
  unfold rebuild
  induction n <;> simp_all [parts]

#trjitt_verify_axioms digit_nibble
#trjitt_verify_axioms read_extra
#trjitt_verify_axioms hex_ok
#trjitt_verify_axioms escape_ok
#trjitt_verify_axioms char_ok
#trjitt_verify_axioms hex_stop
#trjitt_verify_axioms no_escape
#trjitt_verify_axioms clean_append
#trjitt_verify_axioms raw_good
#trjitt_verify_axioms unguarded
#trjitt_verify_axioms digit_special
#trjitt_verify_axioms num_lead
#trjitt_verify_axioms num_digits
#trjitt_verify_axioms sep
#trjitt_verify_axioms scan_ok
#trjitt_verify_axioms raw_length
#trjitt_verify_axioms splitDigits
#trjitt_verify_axioms join_tail
#trjitt_verify_axioms read_num
#trjitt_verify_axioms read_str
#trjitt_verify_axioms read_ok
#trjitt_verify_axioms nonempty
#trjitt_verify_axioms encoded_len
#trjitt_verify_axioms decode_encode
#trjitt_verify_axioms rebuild_parts

end Symbol

/-- Re-encode to reject noncanonical spellings and truncated escapes. -/
def unmangleLeanSymbol (sym : String) : Option KName :=
  let cs := sym.toList.drop 2
  let n := Symbol.rebuild (Symbol.decode cs.length cs)
  if mangleLeanSymbol n == sym then some n else none

private theorem sample_symbol_encoding : mangleLeanSymbol (.str (.num (.mkStr2 "A_" "foo!") 12) "x42") =
    "l_A___00foo_x21_12__00x42" := by decide +kernel

theorem unmangleLeanSymbol_mangleLeanSymbol (n : KName) :
    unmangleLeanSymbol (mangleLeanSymbol n) = some n := by
  have hx := Symbol.decode_encode (Symbol.parts n) false _ (Symbol.encoded_len false (Symbol.parts n))
  simp only [unmangleLeanSymbol,mangleLeanSymbol,String.toList_ofList,List.drop_succ_cons,
    List.drop_zero,hx,Symbol.rebuild_parts,beq_self_eq_true,ite_true]

#trjitt_verify_axioms sample_symbol_encoding
#trjitt_verify_axioms unmangleLeanSymbol_mangleLeanSymbol


theorem mangleLeanSymbol_injective {m n : KName} (h : mangleLeanSymbol m = mangleLeanSymbol n) :
    m = n := by
  have eq := congrArg unmangleLeanSymbol h
  rw [unmangleLeanSymbol_mangleLeanSymbol,unmangleLeanSymbol_mangleLeanSymbol] at eq
  exact Option.some.inj eq

/-- #tooth. A superfluous disambiguator cannot round-trip. -/
theorem tooth_malformed_symbol : unmangleLeanSymbol "l_A_00foo" = none := by decide +kernel

#trjitt_verify_axioms mangleLeanSymbol_injective
#trjitt_verify_axioms tooth_malformed_symbol

/-! The Mach calling convention reserves the first integer register for
    arenas. For an arena-free tagged-scalar export, prepend a register shift
    in descending order. The checked code follows by fallthrough at offset
    zero in its own coordinate system. Internal PC-relative offsets stay
    unchanged. No frame or return address is added. -/

def x64Adapter (arity : Nat) : List UInt8 :=
  (List.range arity).reverse.flatMap fun i =>
    X64.encMov64rr (X64.abiArgReg i) (if i == 0 then X64.rdi else X64.abiArgReg (i-1))

def arm64Adapter (arity : Nat) : List UInt8 :=
  (List.range arity).reverse.flatMap fun i =>
    Arm64.encMov64 (Arm64.abiArgReg i) i.toUInt8

private theorem x64Adapter_unary : x64Adapter 1 = [0x48,0x89,0xfe] := by decide +kernel
private theorem arm64Adapter_unary : arm64Adapter 1 = [0xe1,0x03,0x00,0xaa] := by decide +kernel

#trjitt_verify_axioms x64Adapter_unary
#trjitt_verify_axioms arm64Adapter_unary

/-- This adapter moves tagged object words unchanged. Lean's enum ABI uses
    unboxed integers for ordinary multi-constructor enums, including Bool.
    Recognize only a monomorphic nullary singleton with matching metadata. -/
private def taggedObject (env : KEnv) : KExpr → Bool
  | .const name [] =>
    if name == KName.mkSimple "Nat" then true
    else if ["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Bool", "Float", "Float32"].any
        (fun s => name == KName.mkSimple s) then false
    else
      match env.findIndType? name, env.findCtorListForInd name with
      | some ind, [ctor] =>
        ind.levelParams.isEmpty && ind.numParams == 0 && ind.numIndices == 0 &&
        ind.type == .sort (.succ .zero) && ind.ctors == [ctor.name] &&
        ctor.levelParams.isEmpty && ctor.numParams == 0 && ctor.numFields == 0 &&
        ctor.cidx == 0 && ctor.type == .const name []
      | _, _ => false
  | _ => false

private def taggedSignature (env : KEnv) : Nat → KExpr → Bool
  | 0, result => taggedObject env result
  | n + 1, .forallE _ arg rest => taggedObject env arg && taggedSignature env n rest
  | _, _ => false

private def taggedEntry (env : KEnv) (arity : Nat) (entry : KName) : Bool :=
  match env.findDecl? entry with
  | some (.defn _ [] ty _ none) | some (.opaqueDecl _ [] ty (some _)) =>
    taggedSignature env arity ty
  | _ => false

/-- Validate both the named C export and any implementation selected
    by the frontend's already checked rewrite table. -/
def taggedABI (env : KEnv) (entry : KName) (arity : Nat) : Bool :=
  taggedEntry env arity entry &&
    match env.csimpRules.find? (fun rule => rule.srcConst == entry) with
    | none => true
    | some rule => taggedEntry env arity rule.targetConst

/-- The runtime-free lowerer has no allocator. Refuse residual heap
    operations, including any in a helper or an untaken branch. -/
def scalarBody : AnfExp → Bool
  | .ret _ | .jmp .. | .tailCall .. => true
  | .letVal _ r body =>
    (match r with | .prim .. | .atom .. | .directCall .. => true | _ => false) && scalarBody body
  | .jp _ _ b e | .ifScalar _ b e => scalarBody b && scalarBody e
  | _ => false

inductive PluginError where
  | frontend (err : EraseError)
  | invalidBundle (msg : String)
  | unsupportedABI
  | emissionFailed
  | badCertificate
  deriving Repr

/-- Keep both replay witnesses with the module that was actually lowered.
    There is no unchecked constructor for certified payloads. -/
structure LeanDynlibPlugin where
  symbol : String
  arity : Nat
  ir : SinterModule
  xcode : ByteArray
  xwit : X64.X64ModWitness
  acode : ByteArray
  awit : Arm64.Arm64ModWitness
  xok : checkNativeModuleX64 ir xcode xwit = true
  aok : checkNativeModuleArm64 ir acode awit = true

namespace LeanDynlibPlugin

def so (p : LeanDynlibPlugin) : ByteArray :=
  let code := x64Adapter p.arity ++ p.xcode.data.toList
  Sinter.Object.Elf64Host.writeHostElf64So [⟨p.symbol,0,code.length⟩] ⟨⟨code⟩⟩

def dylib (p : LeanDynlibPlugin) : ByteArray :=
  let code := arm64Adapter p.arity ++ p.acode.data.toList
  Sinter.Object.MachO64Host.writeHostMachO64Dylib ("@rpath/lib" ++ p.symbol ++ ".dylib")
    [⟨p.symbol,0⟩] ⟨⟨code⟩⟩

end LeanDynlibPlugin

/-- Compile an arena-free entry with at most five tagged scalar arguments.
    Callers must use the small-value representation and stay within its
    arithmetic range. The adapter has no arbitrary-precision runtime.
    The frontend's first result has already passed optimizeAnf. RC is
    regenerated after removing boxes. The 400-byte cap leaves room for
    the install name and all load commands before the Mach-O code offset. -/
def buildLeanDynlibPlugin (env : KEnv) (entry : KName) : Except PluginError LeanDynlibPlugin := do
  let (m,_) ← (compileKernelToAnf env entry).mapError PluginError.frontend
  let opt := UnboxContify.unboxContify m
  let some top := opt.funcs.head? | throw .unsupportedABI
  let sym := mangleLeanSymbol entry
  if opt.entryFunc != 0 || sym.utf8ByteSize > 400 || !taggedABI env entry top.params.length ||
      !opt.funcs.all (fun d => d.params.length ≤ 5 && scalarBody d.body) then
    throw .unsupportedABI
  let ir := lowerAnfToSinterModule (perceusCompileModule opt)
  let some (xc,xw) := X64.emitModuleX64 ir | throw .emissionFailed
  let some (ac,aw) := Arm64.emitModuleArm64 ir | throw .emissionFailed
  if hx : checkNativeModuleX64 ir xc xw then
    if ha : checkNativeModuleArm64 ir ac aw then
      return ⟨sym,top.params.length,ir,xc,xw,ac,aw,hx,ha⟩
    else throw .badCertificate
  else throw .badCertificate

def buildLeanDynlibFromBin (slab : ByteArray) (entry : KName) : Except PluginError LeanDynlibPlugin :=
  (decodeKEnvBin slab).mapError PluginError.invalidBundle |>.bind (buildLeanDynlibPlugin · entry)

def sampleName := KName.mkStr2 "Mach" "bump"

def sampleLeanPlugin : KEnv :=
  let n := KExpr.const (KName.mkSimple "Nat") []
  let x := KName.mkSimple "x"
  let ty := KExpr.forallE x n n
  let helper := KName.mkStr2 "Mach" "inc"
  { decls := [
      .defn helper [] ty (.lam x n (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") [])
        [.bvar 0,.lit (.natVal 1)])),
      .defn sampleName [] ty (.lam x n (.app (.const helper []) (.app (.const helper []) (.bvar 0)))) ] }

def samplePlugin := buildLeanDynlibPlugin sampleLeanPlugin sampleName

private def u64Entry := KName.mkSimple "u64Inc"

private def u64PluginEnv : KEnv :=
  let u64 := KExpr.const (KName.mkSimple "UInt64") []
  let x := KName.mkSimple "x"
  { decls := [.defn u64Entry [] (.forallE x u64 u64)
      (.lam x u64 (KExpr.mkApps (.const (KName.mkStr2 "UInt64" "add") [])
        [.bvar 0, .lit (.natVal 1)]))] }

set_option maxRecDepth 65536 in
/-- #tooth The direct UInt64 ABI passes raw 10. A tagged entry would
    interpret it as 5 and return 13. Refuse before either emitter. -/
theorem tooth_u64_plugin_refused :
    (match buildLeanDynlibPlugin u64PluginEnv u64Entry with
     | .error .unsupportedABI => true
     | _ => false) = true := by decide +kernel

/-- #tooth Validate both sides of the arrow and the lowered arity. -/
theorem tooth_mixed_signature_refused :
    let nat := KExpr.const (.mkSimple "Nat") []
    let scalar := fun name => KExpr.const (.mkSimple name) []
    let arrow := KExpr.forallE (.mkSimple "x")
    taggedSignature {} 1 (arrow nat (scalar "Bool")) = false ∧
    taggedSignature {} 1 (arrow (scalar "UInt32") nat) = false ∧
    taggedSignature {} 1 (arrow nat (scalar "UInt8")) = false ∧
    taggedABI sampleLeanPlugin sampleName 0 = false ∧
    taggedABI sampleLeanPlugin sampleName 2 = false := by decide +kernel

theorem sample_nullary_singleton_abi :
    let name := KName.mkSimple "Token"
    let ctor := KName.mkStr2 "Token" "mk"
    let ty := KExpr.const name []
    let env : KEnv := { decls := [
      .indBlock [⟨name, [], .sort (.succ .zero), [name], [ctor], 0, 0, false, 0⟩]
        [⟨ctor, [], ty, name, 0, 0, 0⟩] []] }
    taggedSignature env 1 (.forallE (.mkSimple "x") ty ty) = true := by decide +kernel

#trjitt_verify_axioms sample_nullary_singleton_abi

set_option maxRecDepth 100000 in
/-- Exercise both helper calls using the tagged Lean input and result. -/
theorem sample_nat_plugin_round_trip :
    (match samplePlugin with
     | .ok p =>
       match evalModule 64 p.ir [tagScalar 10] #[] with
       | some (.returned v _ _) => v == tagScalar 12 && untagScalar v == 12
       | _ => false
     | _ => false) = true := by decide +kernel

#trjitt_verify_axioms tooth_u64_plugin_refused
#trjitt_verify_axioms tooth_mixed_signature_refused
#trjitt_verify_axioms sample_nat_plugin_round_trip

/-- #tooth. Both refusals happen at erasure, before either emitter runs. -/
theorem tooth_unsupported_declaration :
    buildLeanDynlibPlugin envClassicalChoice (.mkSimple "badNoncomp") =
      .error (.frontend (.noncomputableChoice (.mkStr2 "Classical" "choice"))) ∧
    (match buildLeanDynlibPlugin envUnprovedCsimpMissing (.mkSimple "entryMain") with
     | .error (.frontend (.unprovedCsimp ..)) => true | _ => false) = true ∧
    scalarBody (.letVal 0 (.ctorBox 1 []) (.ret (.var 0))) = false ∧
    (match buildLeanDynlibFromBin ByteArray.empty sampleName with
      | .error (.invalidBundle _) => true | _ => false) = true := ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_unsupported_declaration


open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

def verifySample (p : LeanDynlibPlugin) :=
  p.arity == 1 && p.symbol == "l_Mach_bump" &&
  checkNativeModuleX64 p.ir p.xcode p.xwit &&
  checkNativeModuleArm64 p.ir p.acode p.awit &&
  checkStandaloneHostElf64 p.so && checkStandaloneMachO64 p.dylib &&
  ZellicX86.dynSymbol (rdByte p.so) (p.symbol.toUTF8.data.toList.map UInt8.toBitVec) == some 4096 &&
  lookupMachOSym p.dylib p.symbol.toUTF8.data.toList == some 1024

set_option maxRecDepth 100000 in
theorem sampleLeanPlugin_x64_and_arm64_certified :
    (match samplePlugin with
     | .ok p => verifySample p
     | .error _ => false) = true := by decide +kernel

#trjitt_verify_axioms sampleLeanPlugin_x64_and_arm64_certified

/-- #tooth. Even a certified module with the wrong export must fail this test. -/
theorem tooth_wrong_export (p : LeanDynlibPlugin) :
    verifySample {p with symbol := "l_Mach_other"} = false := by
  simp only [verifySample,show ("l_Mach_other" == "l_Mach_bump") = false by decide,
    Bool.and_false,Bool.false_and]

#trjitt_verify_axioms tooth_wrong_export

end Sinter.Frontend.OleanPlugin
