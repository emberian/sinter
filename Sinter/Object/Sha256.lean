/- SPDX-License-Identifier: AGPL-3.0-only -/
-- The FIPS 180-4 implementation and vectors from Trjitt.SvmSyscalls.
-- Keep code signing independent of the virtual machine and elaborator.
set_option autoImplicit false
namespace Sinter.Object.Sha256

/-- FIPS 180-4 SHA-256 round constants `K[0..63]` (first 32 bits of fractional cube roots of primes). -/
private def sha256K : Array UInt32 := #[
  1116352408, 1899447441, 3049323471, 3921009573,  961987163, 1508970993, 2453635748, 2870763221,
  3624381080,  310598401,  607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
  3835390401, 4022224774,  264347078,  604807628,  770255983, 1249150122, 1555081692, 1996064986,
  2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711,  113926993,  338241895,
   666307205,  773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037,
  2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909,  275423344,
   430227734,  506948616,  659060556,  883997877,  958139571, 1322822218, 1537002063, 1747873779,
  1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298
]

/-- 8-word SHA-256 chaining state. -/
structure Sha256Words where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  deriving Repr, BEq, DecidableEq

/-- Incremental FIPS 180-4 SHA-256 streaming state. -/
structure Sha256State where
  words    : Sha256Words
  buf      : ByteArray
  totalLen : UInt64

/-- Initial SHA-256 streaming state (FIPS 180-4 Section 5.3.3). -/
def sha256Init : Sha256State :=
  { words := {
      h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a,
      h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19
    }
    buf := ByteArray.empty
    totalLen := 0 }

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readU32BE (buf : ByteArray) (off : Nat) : UInt32 :=
  ((buf.get! off).toUInt32 <<< 24) |||
  ((buf.get! (off + 1)).toUInt32 <<< 16) |||
  ((buf.get! (off + 2)).toUInt32 <<< 8) |||
  (buf.get! (off + 3)).toUInt32

private def pushSliceBytes (dst src : ByteArray) (idx : Nat) : Nat → ByteArray
  | 0 => dst
  | k + 1 => pushSliceBytes (dst.push (src.get! idx)) src (idx + 1) k

private def pushZeroBytes (dst : ByteArray) : Nat → ByteArray
  | 0 => dst
  | k + 1 => pushZeroBytes (dst.push 0) k

/-- Pure FIPS 180-4 single 64-byte block compression function (`blk[off .. off + 64)`). -/
def sha256Compress (st : Sha256Words) (blk : ByteArray) (off : Nat) : Sha256Words :=
  let rec loadW (rem i : Nat) (acc : Array UInt32) : Array UInt32 :=
    match rem with
    | 0 => acc
    | k + 1 => loadW k (i + 1) (acc.push (readU32BE blk (off + i * 4)))
  let rec expandW (rem i : Nat) (w : Array UInt32) : Array UInt32 :=
    match rem with
    | 0 => w
    | k + 1 =>
      let w15 := w[i - 15]!
      let w2  := w[i - 2]!
      let s0  := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1  := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      expandW k (i + 1) (w.push (w[i - 16]! + s0 + w[i - 7]! + s1))
  let w0 := loadW 16 0 (Array.emptyWithCapacity 64)
  let w  := expandW 48 16 w0
  let rec rounds (rem i : Nat) (a b c d e f g h : UInt32) : Sha256Words :=
    match rem with
    | 0 =>
      { h0 := st.h0 + a, h1 := st.h1 + b, h2 := st.h2 + c, h3 := st.h3 + d,
        h4 := st.h4 + e, h5 := st.h5 + f, h6 := st.h6 + g, h7 := st.h7 + h }
    | k + 1 =>
      let s1  := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch  := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1  := h + s1 + ch + sha256K[i]! + w[i]!
      let s0  := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2  := s0 + maj
      rounds k (i + 1) (t1 + t2) a b c (d + t1) e f g
  rounds 64 0 st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7

private def sha256FeedBlocks (st : Sha256Words) (src : ByteArray) (off : Nat) : Nat → Sha256Words
  | 0 => st
  | k + 1 => sha256FeedBlocks (sha256Compress st src off) src (off + 64) k

/-- Feed slice `src[srcOff .. srcOff + len)` into a streaming `Sha256State` without allocating
    an intermediate `.extract` slice. -/
def sha256UpdateSlice (st : Sha256State) (src : ByteArray) (srcOff len : Nat) : Sha256State :=
  let totalLen' := st.totalLen + len.toUInt64
  if st.buf.size + len < 64 then
    { st with buf := pushSliceBytes st.buf src srcOff len, totalLen := totalLen' }
  else if st.buf.size > 0 then
    let need := 64 - st.buf.size
    let blk := pushSliceBytes st.buf src srcOff need
    let w1 := sha256Compress st.words blk 0
    let remAfter := len - need
    let offAfter := srcOff + need
    let nFull := remAfter / 64
    let tail := remAfter % 64
    let w2 := sha256FeedBlocks w1 src offAfter nFull
    let buf' := pushSliceBytes (ByteArray.emptyWithCapacity tail) src (offAfter + nFull * 64) tail
    { words := w2, buf := buf', totalLen := totalLen' }
  else
    let nFull := len / 64
    let tail := len % 64
    let w2 := sha256FeedBlocks st.words src srcOff nFull
    let buf' := pushSliceBytes (ByteArray.emptyWithCapacity tail) src (srcOff + nFull * 64) tail
    { words := w2, buf := buf', totalLen := totalLen' }

@[inline] private def pushU32BE (dst : ByteArray) (w : UInt32) : ByteArray :=
  (((dst.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push w.toUInt8

/-- Finalize a `Sha256State` (FIPS 180-4 padding + 64-bit big-endian bit length) into a 32-byte digest. -/
def sha256Final (st : Sha256State) : ByteArray :=
  let n := st.buf.size
  -- `(119 - (n % 64)) % 64` never underflows in `Nat` and yields 55 for n=0, 0 for n=55, 63 for n=56.
  let padZeros := (119 - (n % 64)) % 64
  let bitLen : UInt64 := st.totalLen <<< 3
  let p1 := (pushZeroBytes (st.buf.push 0x80) padZeros)
  let p2 := pushU32BE (pushU32BE p1 (bitLen >>> 32).toUInt32) bitLen.toUInt32
  let fin := sha256FeedBlocks st.words p2 0 (p2.size / 64)
  let out := ByteArray.emptyWithCapacity 32
  pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE
    out fin.h0) fin.h1) fin.h2) fin.h3) fin.h4) fin.h5) fin.h6) fin.h7

theorem sha256Final_size (s : Sha256State) : (sha256Final s).size = 32 := by
  simp only [sha256Final, pushU32BE, ByteArray.size_push]
  rfl

/-- One-shot pure FIPS 180-4 SHA-256 over `msg`. -/
def sha256 (msg : ByteArray) : ByteArray :=
  sha256Final (sha256UpdateSlice sha256Init msg 0 msg.size)

/-- Kernel-verified NIST FIPS 180-4 SHA-256 test vectors (empty `""`, `"abc"`, and the 56-byte
    2-block padding-boundary vector `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`). -/
theorem sha256_fips180_4_vectors :
    sha256 ByteArray.empty = ByteArray.mk #[
      227, 176, 196, 66, 152, 252, 28, 20, 154, 251, 244, 200, 153, 111, 185, 36,
      39, 174, 65, 228, 100, 155, 147, 76, 164, 149, 153, 27, 120, 82, 184, 85] ∧
    sha256 "abc".toUTF8 = ByteArray.mk #[
      186, 120, 22, 191, 143, 1, 207, 234, 65, 65, 64, 222, 93, 174, 34, 35,
      176, 3, 97, 163, 150, 23, 122, 156, 180, 16, 255, 97, 242, 0, 21, 173] ∧
    sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 = ByteArray.mk #[
      36, 141, 106, 97, 210, 6, 56, 184, 229, 192, 38, 147, 12, 62, 96, 57,
      163, 60, 228, 89, 100, 255, 33, 103, 246, 236, 237, 212, 25, 219, 6, 193] := by
  decide +kernel

end Sinter.Object.Sha256
