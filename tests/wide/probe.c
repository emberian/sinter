// SPDX-License-Identifier: AGPL-3.0-only
// Native stock oracle, Lean 4.37. The generated probe returns a small Nat.
// Supply our own entry so a subject's main is never called.
#include <lean/lean.h>
#include <stdint.h>
extern int printf(const char *, ...);
extern unsigned long strtoul(const char *, char **, int);

extern lean_object *initialize_Work(uint8_t);
extern lean_object *sinter_census_probe(lean_object *);

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *end;
    unsigned long n = strtoul(argv[1], &end, 10);
    if (*end || n > 10000000) return 2;
    lean_object *init = initialize_Work(1);
    lean_io_mark_end_initialization();
    if (lean_io_result_is_error(init)) {
        lean_io_result_show_error(init);
        lean_dec_ref(init);
        return 3;
    }
    lean_dec_ref(init);
    lean_init_task_manager();
    lean_object *result = sinter_census_probe(lean_box(n));
    if (!lean_is_scalar(result)) return 4;
    printf("%zu\n", (size_t)lean_unbox(result));
    lean_finalize_task_manager();
    return 0;
}
