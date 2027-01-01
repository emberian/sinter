// SPDX-License-Identifier: AGPL-3.0-only
// Invoke one image. Only this child's user and system time enter the sample.
// Lean owns the observations and the order in which the images are run.
#define _DEFAULT_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>

static volatile sig_atomic_t expired;
static void timeout(int sig) { (void)sig; expired = 1; }

static uint64_t micros(struct timeval t) {
    return (uint64_t)t.tv_sec * 1000000 + (uint64_t)t.tv_usec;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    int out = open(argv[1], O_CREAT | O_TRUNC | O_WRONLY, 0600);
    int err = open(argv[2], O_CREAT | O_TRUNC | O_WRONLY, 0600);
    if (out < 0 || err < 0) { perror("output capture"); return 2; }
    struct sigaction action = { .sa_handler = timeout };
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGALRM, &action, NULL)) { perror("sigaction"); return 2; }
    sigset_t alarms;
    sigemptyset(&alarms);
    sigaddset(&alarms, SIGALRM);
    if (sigprocmask(SIG_UNBLOCK, &alarms, NULL)) { perror("sigprocmask"); return 2; }
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 2; }
    if (!pid) {
        if (setpgid(0, 0) || dup2(out, 1) < 0 || dup2(err, 2) < 0) _exit(126);
        close(out);
        close(err);
        execv(argv[3], argv + 3);
        _exit(127);
    }
    close(out);
    close(err);
    // Repeat the interrupt if it landed between the flag test and wait4.
    struct itimerval timer = { .it_value = {15, 0}, .it_interval = {0, 10000} };
    if (setitimer(ITIMER_REAL, &timer, NULL)) {
        perror("setitimer");
        if (kill(-pid, SIGKILL)) kill(pid, SIGKILL);
        while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
        return 2;
    }
    int status;
    struct rusage used;
    for (;;) {
        if (expired) {
            // This pid remains ours until wait4 reaps the child.
            if (kill(-pid, SIGKILL)) kill(pid, SIGKILL);
        }
        if (wait4(pid, &status, 0, &used) == pid) break;
        if (errno != EINTR) { perror("wait4"); return 2; }
    }
    const struct itimerval off = {0};
    setitimer(ITIMER_REAL, &off, NULL);
    if (expired) { fputs("timeout after 15 seconds\n", stderr); return 124; }
    if (WIFSIGNALED(status)) {
        fprintf(stderr, "signal %d\n", WTERMSIG(status));
        return 1;
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status)) {
        fprintf(stderr, "exit status %d\n", WEXITSTATUS(status));
        return 1;
    }
    printf("%" PRIu64 "\n", micros(used.ru_utime) + micros(used.ru_stime));
    return 0;
}
