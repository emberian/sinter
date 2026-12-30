// SPDX-License-Identifier: AGPL-3.0-only
// Isolated executor for BoolLeaf. The parent checks the complete instruction
// language independently of the Lean compiler. The child cannot make syscalls.
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#include <errno.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <linux/filter.h>
#include <linux/seccomp.h>

#if defined(__linux__) && defined(__x86_64__)
static int nybble(char c) {
    if ('0' <= c && c <= '9') return c - '0';
    if ('a' <= c && c <= 'f') return c - 'a' + 10;
    return -1;
}

static int valid(const uint8_t *p, size_t n) {
    static const uint8_t select[] = {0x58,0x59,0x5a,0x83,0xf8,3,0x0f,0x44,0xd1,0x52};
    size_t depth = 0;
    while (n > 2) {
        if (p[0] == 0x6a && (p[1] == 1 || p[1] == 3)) {
            depth++;
            p += 2;
            n -= 2;
        } else if (depth >= 3 && n >= sizeof(select) && !memcmp(p, select, sizeof(select))) {
            depth -= 2;
            p += sizeof(select);
            n -= sizeof(select);
        } else return 0;
    }
    return n == 2 && depth == 1 && p[0] == 0x58 && p[1] == 0xc3;
}

int sinter_run_leaf(const char *hex) {
    size_t len = strlen(hex);
    if (len < 8 || len > 120000 || (len & 1)) return 2;
    size_t n = len / 2;
    uint8_t *code = mmap(NULL,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (code == MAP_FAILED) return 2;
    for (size_t i = 0; i < n; ++i) {
        int a = nybble(hex[2*i]), b = nybble(hex[2*i+1]);
        if (a < 0 || b < 0) return 2;
        code[i] = (uint8_t)(16*a + b);
    }
    if (!valid(code,n) || mprotect(code,n,PROT_READ|PROT_EXEC)) return 2;
    volatile uint64_t *result = mmap(NULL,sizeof(uint64_t),PROT_READ|PROT_WRITE,
                                     MAP_SHARED|MAP_ANONYMOUS,-1,0);
    if (result == MAP_FAILED) return 2;
    pid_t pid = fork();
    if (pid < 0) return 2;
    if (pid == 0) {
        struct sock_filter deny[] = { BPF_STMT(BPF_RET|BPF_K,SECCOMP_RET_KILL_PROCESS) };
        struct sock_fprog prog = { .len = 1, .filter = deny };
        struct rlimit zero = {0,0};
        if (setrlimit(RLIMIT_CORE,&zero) || prctl(PR_SET_NO_NEW_PRIVS,1,0,0,0) ||
            prctl(PR_SET_SECCOMP,SECCOMP_MODE_FILTER,&prog)) _exit(2);
        *result = ((uint64_t (*)(void))code)();
        // UD2 terminates the child without even an exit syscall.
        __builtin_trap();
    }
    int status;
    while (waitpid(pid,&status,0) < 0) if (errno != EINTR) return 2;
    if (!WIFSIGNALED(status) || WTERMSIG(status) != SIGILL) return 2;
    uint64_t r = *result;
    if (r != 1 && r != 3) return 2;
    puts(r == 1 ? "1" : "3");
    return 0;
}
#else
int sinter_run_leaf(const char *hex) { (void)hex; return 2; }
#endif
