// SPDX-License-Identifier: AGPL-3.0-only
// Compiled once per toolchain with hidden visibility. Each plugin links only
// the helpers it uses, including the inline operations in Lean's public ABI.
#include <lean/lean.h>

static bool initialized[3];

bool sinter_begin(unsigned phase) {
    if (initialized[phase]) return false;
    initialized[phase] = true;
    return true;
}

lean_obj_res sinter_ok(void) { return lean_io_result_mk_ok(lean_box(0)); }

void sinter_drop(lean_obj_arg x, size_t n) { while (n--) lean_dec(x); }
void sinter_inc(b_lean_obj_arg x, size_t n) { lean_inc_n(x, n); }
void sinter_del(lean_obj_arg x) { lean_del_object(x); }
lean_obj_res sinter_alloc(unsigned tag, unsigned count, unsigned bytes) {
    return lean_alloc_ctor(tag, count, bytes);
}
lean_obj_res sinter_box64(uint64_t v) { return lean_box_uint64(v); }

lean_obj_res sinter_box32bits(uint32_t bits) {
    lean_object *x = lean_alloc_ctor(0, 0, sizeof(bits));
    lean_ctor_set_uint32(x, 0, bits);
    return x;
}

#define NAT_OP(name, op, ty) \
    ty sinter_Nat_##name(b_lean_obj_arg a, b_lean_obj_arg b) { return lean_nat_##op(a, b); }
NAT_OP(add, add, lean_obj_res)
NAT_OP(sub, sub, lean_obj_res)
NAT_OP(mul, mul, lean_obj_res)
NAT_OP(decEq, dec_eq, uint8_t)
NAT_OP(decLt, dec_lt, uint8_t)
NAT_OP(decLe, dec_le, uint8_t)
