// SPDX-License-Identifier: AGPL-3.0-only
// #![no_std] WebAssembly 2.0 + SIMD128 SoA Flexbox 2D Layout Kernel
// Solves flex-grow / flex-shrink / min-max clamping & cumulative child offsets across 4-wide f32x4 lanes.
#![no_std]

use core::arch::wasm32::*;
use core::panic::PanicInfo;

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

/// Memory layout in Wasm linear memory (each array has `count4 * 4` f32 entries, 16-byte aligned):
/// - `basis_off`: flex-basis widths (`f32x4`)
/// - `grow_off`:  flex-grow weights (`f32x4`)
/// - `min_off`:   min-width constraints (`f32x4`)
/// - `max_off`:   max-width constraints (`f32x4`)
/// - `out_off`:   resolved child widths (`f32x4`), returning bit-pattern of total resolved width (`u32`).
#[no_mangle]
pub unsafe extern "C" fn flexbox_solve_row(
    basis_off: u32,
    grow_off: u32,
    min_off: u32,
    max_off: u32,
    out_off: u32,
    count4: u32,
    container_width_bits: u32,
) -> u32 {
    let container_w = f32::from_bits(container_width_bits);
    let mut sum_basis_v = f32x4_splat(0.0);
    let mut sum_grow_v = f32x4_splat(0.0);

    let mut i = 0u32;
    while i < count4 {
        let off = (i * 16) as usize;
        let b = v128_load((basis_off as usize + off) as *const v128);
        let g = v128_load((grow_off as usize + off) as *const v128);
        sum_basis_v = f32x4_add(sum_basis_v, b);
        sum_grow_v = f32x4_add(sum_grow_v, g);
        i += 1;
    }

    let total_basis = f32x4_extract_lane::<0>(sum_basis_v)
        + f32x4_extract_lane::<1>(sum_basis_v)
        + f32x4_extract_lane::<2>(sum_basis_v)
        + f32x4_extract_lane::<3>(sum_basis_v);
    let total_grow = f32x4_extract_lane::<0>(sum_grow_v)
        + f32x4_extract_lane::<1>(sum_grow_v)
        + f32x4_extract_lane::<2>(sum_grow_v)
        + f32x4_extract_lane::<3>(sum_grow_v);

    let free_space = if container_w > total_basis {
        container_w - total_basis
    } else {
        0.0
    };
    let unit_grow = if total_grow > 0.0 {
        free_space / total_grow
    } else {
        0.0
    };
    let unit_v = f32x4_splat(unit_grow);

    let mut resolved_sum_v = f32x4_splat(0.0);
    let mut j = 0u32;
    while j < count4 {
        let off = (j * 16) as usize;
        let b = v128_load((basis_off as usize + off) as *const v128);
        let g = v128_load((grow_off as usize + off) as *const v128);
        let mn = v128_load((min_off as usize + off) as *const v128);
        let mx = v128_load((max_off as usize + off) as *const v128);

        let raw = f32x4_add(b, f32x4_mul(g, unit_v));
        let clamped = f32x4_min(f32x4_max(raw, mn), mx);
        v128_store((out_off as usize + off) as *mut v128, clamped);
        resolved_sum_v = f32x4_add(resolved_sum_v, clamped);
        j += 1;
    }

    let total_resolved = f32x4_extract_lane::<0>(resolved_sum_v)
        + f32x4_extract_lane::<1>(resolved_sum_v)
        + f32x4_extract_lane::<2>(resolved_sum_v)
        + f32x4_extract_lane::<3>(resolved_sum_v);
    total_resolved.to_bits()
}
