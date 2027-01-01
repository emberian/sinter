// SPDX-License-Identifier: AGPL-3.0-only
// Linux host compiler only. Share the exact usage text with Sinter.Cli.
#define _POSIX_C_SOURCE 200809L
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static const char usage[] = {
#embed "../Sinter/CliUsage.txt" suffix(,)
    0
};

extern int sinter_worker(int, char **);
extern int sinter_live_worker(void);
extern int sinter_run_leaf(const char *hex);
extern int __real_main(int argc, char **argv);

int __wrap_main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--sinter-live-worker")) return sinter_live_worker();
    // Resolve relative to the actual binary even when Lake uses a symlink.
    // Replace the process before starting a second Lean task manager.
    if (argc > 1 && !strcmp(argv[1], "compile-ir")) {
        char path[PATH_MAX + sizeof "sinter-ir-plugin"];
        ssize_t n = readlink("/proc/self/exe", path, PATH_MAX);
        if (n <= 0 || n == PATH_MAX) {
            fputs("sinterc: cannot resolve executable path\n", stderr);
            return 1;
        }
        path[n] = 0;
        char *base = strrchr(path, '/');
        if (!base) return 1;
        strcpy(base + 1, "sinter-ir-plugin");
        argv[1] = path;
        execv(path, argv + 1);
        perror(path);
        return 1;
    }
    if ((argc == 2 && (!strcmp(argv[1], "decide-worker") || !strcmp(argv[1], "decide-pair-worker"))) ||
        (argc == 4 && !strcmp(argv[1], "decide-daemon") && !strcmp(argv[2], "--socket")))
        return sinter_worker(argc, argv);
    if (argc == 3 && !strcmp(argv[1], "--sinter-bool-leaf")) return sinter_run_leaf(argv[2]);
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) {
        return puts(usage) < 0;
    }
    // Only the host has a Lean task manager and a process environment.
    // Keep explicit requests authoritative, including malformed ones.
    if (argc > 1 && !strcmp(argv[1], "compile-olean")) {
        char *n = getenv("LEAN_NUM_THREADS");
        for (int i = 2; i < argc; ++i)
            if (!strcmp(argv[i], "--jobs") || !strcmp(argv[i], "--wasm"))
                return __real_main(argc, argv);
        if (n && *n) {
            int positive = 0;
            for (const char *c = n; *c; ++c) {
                if (*c < '0' || *c > '9') return __real_main(argc, argv);
                positive |= *c != '0';
            }
            if (positive) {
                char *args[argc + 3];
                for (int i = 0; i < argc; ++i) args[i] = argv[i];
                args[argc] = "--jobs";
                args[argc + 1] = n;
                args[argc + 2] = 0;
                return __real_main(argc + 2, args);
            }
        }
    }
    return __real_main(argc, argv);
}
