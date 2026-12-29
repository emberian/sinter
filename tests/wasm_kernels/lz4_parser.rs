// SPDX-License-Identifier: AGPL-3.0-only
// #![no_std] WebAssembly 2.0 + SIMD128 LZ4 Block Decompressor & Bitmask Delimiter Scanner
#![no_std]

use core::arch::wasm32::*;
use core::panic::PanicInfo;

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

/// Fast SIMD128 16-byte delimiter/high-bit scanner using `i8x16_eq` + `i8x16_bitmask`.
#[no_mangle]
pub unsafe extern "C" fn simd_count_delim(buf_off: u32, byte_len: u32, needle: u32) -> u32 {
    let needle_v = i8x16_splat(needle as i8);
    let mut i = 0u32;
    let mut count = 0u32;
    while i + 16 <= byte_len {
        let chunk = v128_load((buf_off + i) as *const v128);
        let eq_mask = i8x16_eq(chunk, needle_v);
        let bits = i8x16_bitmask(eq_mask) as u32;
        count += bits.count_ones();
        i += 16;
    }
    while i < byte_len {
        if *((buf_off + i) as *const u8) == (needle as u8) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// Standard LZ4 raw block decompressor with 16-byte SIMD128 wildcard literal copies.
/// Returns decompressed byte count, or `0xFFFFFFFF` on malformed input.
#[no_mangle]
pub unsafe extern "C" fn lz4_decompress_block(
    src_off: u32,
    src_len: u32,
    dst_off: u32,
    dst_cap: u32,
) -> u32 {
    let mut sp = 0u32;
    let mut dp = 0u32;

    while sp < src_len {
        let token = *((src_off + sp) as *const u8) as u32;
        sp += 1;

        // 1. Literal length
        let mut lit_len = token >> 4;
        if lit_len == 15 {
            loop {
                if sp >= src_len {
                    return 0xFFFF_FFFF;
                }
                let extra = *((src_off + sp) as *const u8) as u32;
                sp += 1;
                lit_len += extra;
                if extra != 255 {
                    break;
                }
            }
        }
        if sp + lit_len > src_len || dp + lit_len > dst_cap {
            return 0xFFFF_FFFF;
        }

        // Fast 16-byte SIMD128 literal copy when slack permits, scalar tail otherwise
        let mut copied = 0u32;
        while copied + 16 <= lit_len {
            let v = v128_load((src_off + sp + copied) as *const v128);
            v128_store((dst_off + dp + copied) as *mut v128, v);
            copied += 16;
        }
        while copied < lit_len {
            *((dst_off + dp + copied) as *mut u8) = *((src_off + sp + copied) as *const u8);
            copied += 1;
        }
        sp += lit_len;
        dp += lit_len;

        if sp >= src_len {
            break;
        }

        // 2. Match 16-bit little-endian offset
        if sp + 2 > src_len {
            return 0xFFFF_FFFF;
        }
        let lo = *((src_off + sp) as *const u8) as u32;
        let hi = *((src_off + sp + 1) as *const u8) as u32;
        sp += 2;
        let offset = lo | (hi << 8);
        if offset == 0 || offset > dp {
            return 0xFFFF_FFFF;
        }

        // 3. Match length (minmatch = 4)
        let mut match_len = (token & 0x0F) + 4;
        if (token & 0x0F) == 15 {
            loop {
                if sp >= src_len {
                    return 0xFFFF_FFFF;
                }
                let extra = *((src_off + sp) as *const u8) as u32;
                sp += 1;
                match_len += extra;
                if extra != 255 {
                    break;
                }
            }
        }
        if dp + match_len > dst_cap {
            return 0xFFFF_FFFF;
        }

        // Overlapping-safe byte/vector match copy
        let match_src = dp - offset;
        let mut m = 0u32;
        if offset >= 16 {
            while m + 16 <= match_len {
                let v = v128_load((dst_off + match_src + m) as *const v128);
                v128_store((dst_off + dp + m) as *mut v128, v);
                m += 16;
            }
        }
        while m < match_len {
            *((dst_off + dp + m) as *mut u8) = *((dst_off + match_src + m) as *const u8);
            m += 1;
        }
        dp += match_len;
    }
    dp
}
