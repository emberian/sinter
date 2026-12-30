// SPDX-License-Identifier: AGPL-3.0-only
// Linux host compiler only. Share the exact usage text with Sinter.Cli.
extern int puts(const char *);
extern int strcmp(const char *, const char *);

static const char usage[] = {
#embed "../Sinter/CliUsage.txt" suffix(,)
    0
};

extern int __real_main(int argc, char **argv);

int __wrap_main(int argc, char **argv) {
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) {
        return puts(usage) < 0;
    }
    return __real_main(argc, argv);
}
