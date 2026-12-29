// SPDX-License-Identifier: AGPL-3.0-only
// #![no_std] WebAssembly 2.0 + SIMD128 BLAKE3 4-Way & Single-Block Compression Kernel
// Compile: rustc --edition 2021 --target wasm32-unknown-unknown -C opt-level=3 \
//          -C target-feature=+simd128,+tail-call --crate-type cdylib blake3_simd.rs -o blake3_simd.wasm
#![no_std]

use core::arch::wasm32::*;
use core::panic::PanicInfo;

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];

const MSG_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

#[inline(always)]
fn rotr32x4_16(v: v128) -> v128 {
    // Byte-aligned 16-bit right rotation via i8x16_swizzle!
    let mask = i8x16(2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13);
    i8x16_swizzle(v, mask)
}

#[inline(always)]
fn rotr32x4_8(v: v128) -> v128 {
    // Byte-aligned 8-bit right rotation via i8x16_swizzle!
    let mask = i8x16(1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12);
    i8x16_swizzle(v, mask)
}

#[inline(always)]
fn rotr32x4_12(v: v128) -> v128 {
    v128_or(u32x4_shr(v, 12), i32x4_shl(v, 20))
}

#[inline(always)]
fn rotr32x4_7(v: v128) -> v128 {
    v128_or(u32x4_shr(v, 7), i32x4_shl(v, 25))
}

#[inline(always)]
fn round_simd(r0: &mut v128, r1: &mut v128, r2: &mut v128, r3: &mut v128, m: &[u32; 16]) {
    // Column step
    let mx0 = u32x4(m[0], m[2], m[4], m[6]);
    let my0 = u32x4(m[1], m[3], m[5], m[7]);
    *r0 = i32x4_add(i32x4_add(*r0, *r1), mx0);
    *r3 = rotr32x4_16(v128_xor(*r3, *r0));
    *r2 = i32x4_add(*r2, *r3);
    *r1 = rotr32x4_12(v128_xor(*r1, *r2));
    *r0 = i32x4_add(i32x4_add(*r0, *r1), my0);
    *r3 = rotr32x4_8(v128_xor(*r3, *r0));
    *r2 = i32x4_add(*r2, *r3);
    *r1 = rotr32x4_7(v128_xor(*r1, *r2));

    // Diagonalize via byte swizzle
    let rot1 = i8x16(4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3);
    let rot2 = i8x16(8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7);
    let rot3 = i8x16(12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11);
    *r1 = i8x16_swizzle(*r1, rot1);
    *r2 = i8x16_swizzle(*r2, rot2);
    *r3 = i8x16_swizzle(*r3, rot3);

    // Diagonal step
    let mx1 = u32x4(m[8], m[10], m[12], m[14]);
    let my1 = u32x4(m[9], m[11], m[13], m[15]);
    *r0 = i32x4_add(i32x4_add(*r0, *r1), mx1);
    *r3 = rotr32x4_16(v128_xor(*r3, *r0));
    *r2 = i32x4_add(*r2, *r3);
    *r1 = rotr32x4_12(v128_xor(*r1, *r2));
    *r0 = i32x4_add(i32x4_add(*r0, *r1), my1);
    *r3 = rotr32x4_8(v128_xor(*r3, *r0));
    *r2 = i32x4_add(*r2, *r3);
    *r1 = rotr32x4_7(v128_xor(*r1, *r2));

    // Undiagonalize
    *r1 = i8x16_swizzle(*r1, rot3);
    *r2 = i8x16_swizzle(*r2, rot2);
    *r3 = i8x16_swizzle(*r3, rot1);
}

/// Compress `num_blocks` consecutive 64-byte blocks starting at `msg_off` in Wasm linear memory,
/// writing the 32-byte BLAKE3 chaining digest to `out_off` and returning the low 64-bit word.
#[no_mangle]
pub unsafe extern "C" fn blake3_compress_many(msg_off: u32, out_off: u32, num_blocks: u32) -> u64 {
    let mut cv0 = u32x4(IV[0], IV[1], IV[2], IV[3]);
    let mut cv1 = u32x4(IV[4], IV[5], IV[6], IV[7]);

    let mut blk = 0u32;
    while blk < num_blocks {
        let base = (msg_off + blk * 64) as *const u32;
        let mut m = [0u32; 16];
        let mut i = 0usize;
        while i < 16 {
            m[i] = core::ptr::read_unaligned(base.add(i));
            i += 1;
        }
        let mut r0 = cv0;
        let mut r1 = cv1;
        let mut r2 = u32x4(IV[0], IV[1], IV[2], IV[3]);
        let flags = if blk == 0 { 1u32 } else { 0u32 } | if blk + 1 == num_blocks { 2u32 | 8u32 } else { 0u32 };
        let mut r3 = u32x4(blk, 0, 64, flags);

        let mut rnd = 0usize;
        while rnd < 7 {
            round_simd(&mut r0, &mut r1, &mut r2, &mut r3, &m);
            if rnd < 6 {
                let mut next_m = [0u32; 16];
                let mut j = 0usize;
                while j < 16 {
                    next_m[j] = m[MSG_PERM[j]];
                    j += 1;
                }
                m = next_m;
            }
            rnd += 1;
        }
        cv0 = v128_xor(r0, r2);
        cv1 = v128_xor(r1, r3);
        blk += 1;
    }

    let out_ptr = out_off as *mut v128;
    v128_store(out_ptr, cv0);
    v128_store(out_ptr.add(1), cv1);
    u64x2_extract_lane::<0>(cv0)
}
