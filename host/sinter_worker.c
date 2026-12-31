// SPDX-License-Identifier: AGPL-3.0-only
#define _GNU_SOURCE
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <string.h>

extern char **lean_setup_args(int, char **);
extern lean_object *initialize_sinter_Sinter_Cli(uint8_t);
extern lean_object *sinter_new_decision_cache(void);
extern lean_object *sinter_compile_decision(lean_object *, lean_object *, lean_object *, uint8_t);

typedef struct { uint64_t base, mask, size, reserved; } arena;
typedef uint64_t (*entry_fn)(arena *);
typedef uint64_t (*unary_fn)(arena *, uint64_t);

#if defined(__linux__) && defined(__x86_64__)
#include <errno.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <sys/signalfd.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

static lean_object *shared;

static int execute(lean_object *image) {
    // Nullary DecisionImage constructors are equal, declined and different.
    // None can be produced by executing a compiled Boolean.
    if (lean_is_scalar(image)) {
        size_t tag = lean_unbox(image);
        return tag >= 2 && tag <= 4 ? (int)tag : -1;
    }
    if (lean_obj_tag(image) == 1) {
        size_t bit = lean_unbox(lean_ctor_get(image, 0));
        return bit < 2 ? (int)bit : -1;
    }
    if (lean_obj_tag(image) != 0) return -1;
    lean_object *bytes = lean_ctor_get(image, 0);
    size_t n = lean_sarray_size(bytes), pc = lean_unbox(lean_ctor_get(image, 1));
    uint64_t arg = lean_unbox(lean_ctor_get(image, 2));
    if (pc >= n || n >= (1ULL << 31)) return -1;
    int flags = MAP_PRIVATE | MAP_ANONYMOUS, bit = -1;
    uint8_t *rx = mmap(NULL, n, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (rx == MAP_FAILED) return -1;
    size_t heap = 1ULL << 30, work = 1ULL << 26, size = heap + work + 8192;
    uint64_t *mem = mmap(NULL, size, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (mem != MAP_FAILED) {
        memcpy(rx, lean_sarray_cptr(bytes), n);
        if (!mprotect(rx, n, PROT_READ | PROT_EXEC)) {
            arena arenas[] = {{(uintptr_t)mem,heap-1,heap,0},
                              {(uintptr_t)mem + heap + 4096,work-1,work,0}};
            mem[0] = 128;
            mem[1] = heap;
            uint64_t result = arg ? ((unary_fn)(rx + pc))(arenas, arg)
                                  : ((entry_fn)(rx + pc))(arenas);
            if (mem[0] >= 128 && mem[0] <= heap && mem[1] == heap &&
                (result == 1 || result == 3)) bit = (int)(result >> 1);
        }
        munmap(mem, size);
    }
    munmap(rx, n);
    return bit;
}

static long long micros(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (long long)now.tv_sec * 1000000 + now.tv_nsec / 1000;
}

static void session(FILE *input, int output, int pairs) {
    lean_object *state = lean_box(0);
    int trace = getenv("LEAN_SINTER_TRACE") != NULL;
    for (char line[24]; fgets(line, sizeof line, input);) {
        const char *end = line;
        size_t len = 0;
        while (*end >= '0' && *end <= '9' && len <= 67108864)
            len = 10 * len + (*end++ - '0');
        if (len < 48 || len > 67108864 || strcmp(end, "\n")) break;
        lean_object *bin = lean_alloc_sarray(1, len, len);
        if (fread(lean_sarray_cptr(bin), 1, len, input) != len) { lean_dec(bin); break; }
        long long start = trace ? micros() : 0;
        lean_inc(shared);
        lean_object *r = sinter_compile_decision(shared, state, bin, trace);
        if (trace) fprintf(stderr, "sinter: compile_us=%lld\n", micros() - start);
        state = lean_box(0);
        int bit = -1;
        lean_object *opt = lean_io_result_is_ok(r) ? lean_io_result_get_value(r) : lean_box(0);
        if (!lean_is_scalar(opt)) {
            lean_object *pair = lean_ctor_get(opt, 0);
            bit = execute(lean_ctor_get(pair, 1));
            if (bit >= 0 && bit <= 4) {
                lean_object *next = lean_ctor_get(pair, 0);
                lean_inc(next);
                state = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(state, 0, next);
            } else bit = -1;
        }
        lean_dec(r);
        // Pair workers and sockets use x for errors and ! for inequality.
        // The legacy stdin worker reserves ! for a fatal error.
        const char *codes = pairs ? "x01=?!" : "!01=??";
        char frame[4] = {'R', '2', codes[bit + 1], '\n'};
        ssize_t n;
        do n = write(output, frame, sizeof frame); while (n < 0 && errno == EINTR);
        if (n != sizeof frame || bit < 0) break;
    }
    lean_dec(state);
}

static sigset_t stop_signals;
static pthread_mutex_t clients_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t drained = PTHREAD_COND_INITIALIZER;
static int clients[256];
static unsigned active;

static void *client_main(void *slot) {
    int fd = *(int *)slot;
    FILE *input = fdopen(fd, "r");
    if (input) {
        lean_initialize_thread();
        session(input, fd, 1);
        lean_finalize_thread();
    }
    pthread_mutex_lock(&clients_lock);
    if (input) fclose(input); else close(fd);
    *(int *)slot = -1;
    if (!--active) pthread_cond_signal(&drained);
    pthread_mutex_unlock(&clients_lock);
    return NULL;
}

static void accept_client(int listener, pthread_attr_t *attr) {
    int fd = accept4(listener, NULL, NULL, SOCK_CLOEXEC);
    if (fd < 0) return;
    struct ucred peer;
    socklen_t len = sizeof peer;
    if (!getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &peer, &len) &&
        len == sizeof peer && peer.uid == geteuid()) {
        pthread_mutex_lock(&clients_lock);
        for (size_t i = 0; i < sizeof clients / sizeof *clients; ++i) {
            if (clients[i] >= 0) continue;
            pthread_t thread;
            clients[i] = fd;
            if (!pthread_create(&thread, attr, client_main, &clients[i])) {
                ++active;
                fd = -1;
            } else clients[i] = -1;
            break;
        }
        pthread_mutex_unlock(&clients_lock);
    }
    if (fd >= 0) close(fd);
}

static int listen_private(const char *path) {
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    if (!*path || strlen(path) >= sizeof addr.sun_path) return -1;
    strcpy(addr.sun_path, path);
    char *slash = strrchr(addr.sun_path, '/');
    if (slash) *slash = 0;
    struct stat dir;
    if (lstat(slash ? addr.sun_path : ".", &dir) || !S_ISDIR(dir.st_mode) ||
        dir.st_uid != geteuid() || (dir.st_mode & 0777) != 0700) return -1;
    if (slash) *slash = '/';
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    if (fd < 0) return -1;
    if (bind(fd, (struct sockaddr *)&addr, sizeof addr)) {
        close(fd);
        return -1;
    }
    if (chmod(path, 0600) || listen(fd, SOMAXCONN)) {
        close(fd);
        unlink(path);
        return -1;
    }
    return fd;
}

static int serve_daemon(const char *path) {
    int stop = signalfd(-1, &stop_signals, SFD_CLOEXEC);
    if (stop < 0) return 2;
    int listener = listen_private(path);
    if (listener < 0) {
        fprintf(stderr, "sinter: cannot listen on %s in a private directory\n", path);
        close(stop);
        return 2;
    }
    memset(clients, -1, sizeof clients);
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
    pthread_attr_setstacksize(&attr, 128u << 20);
    // Lake keeps stdin open for exactly the lifetime of this build.
    int control = getenv("LEAN_SINTER_LAKE") ? STDIN_FILENO : -1;
    struct pollfd fds[] = {{listener, POLLIN, 0}, {stop, POLLIN, 0}, {control, POLLIN, 0}};
    int status = 0;
    if (getenv("LEAN_SINTER_TRACE")) fprintf(stderr, "sinter: daemon listening pid=%d\n", getpid());
    if (puts("READY") < 0 || fflush(stdout)) status = 2;
    while (!status) {
        if (poll(fds, 3, -1) < 0) {
            if (errno == EINTR) continue;
            status = 2;
        } else if (fds[1].revents || fds[2].revents) break;
        else if (fds[0].revents & POLLIN) accept_client(listener, &attr);
        else status = 2;
    }
    close(listener);
    unlink(path);
    close(stop);
    pthread_attr_destroy(&attr);
    pthread_mutex_lock(&clients_lock);
    for (size_t i = 0; i < sizeof clients / sizeof *clients; ++i)
        if (clients[i] >= 0) shutdown(clients[i], SHUT_RDWR);
    while (active) pthread_cond_wait(&drained, &clients_lock);
    pthread_mutex_unlock(&clients_lock);
    return status;
}

static lean_object *serve(int argc, char **argv) {
    shared = lean_box(0);
    if (argc == 4) {
        lean_object *r = sinter_new_decision_cache();
        if (lean_io_result_is_error(r)) return r;
        shared = lean_io_result_get_value(r);
        lean_mark_mt(shared);
        int status = serve_daemon(argv[3]);
        lean_dec(r);
        if (status) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("decision daemon")));
    } else {
        session(stdin, STDOUT_FILENO, !strcmp(argv[1], "decide-pair-worker"));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

int sinter_worker(int argc, char **argv) {
    struct rlimit zero = {0, 0};
    if (setrlimit(RLIMIT_CORE, &zero)) return 2;
    if (argc == 4) {
        sigemptyset(&stop_signals);
        sigaddset(&stop_signals, SIGINT);
        sigaddset(&stop_signals, SIGTERM);
        sigaddset(&stop_signals, SIGHUP);
        if (pthread_sigmask(SIG_BLOCK, &stop_signals, NULL)) return 2;
        signal(SIGPIPE, SIG_IGN);
    }
    argv = lean_setup_args(argc, argv);
    lean_object *r = initialize_sinter_Sinter_Cli(1);
    lean_io_mark_end_initialization();
    if (lean_io_result_is_error(r)) { lean_dec(r); return 2; }
    lean_dec(r);
    lean_init_task_manager();
    r = lean_run_main(serve, argc, argv);
    lean_finalize_task_manager();
    int status = lean_io_result_is_ok(r) ? 0 : 2;
    lean_dec(r);
    return status;
}
#else
int sinter_worker(int argc, char **argv) { (void)argc; (void)argv; return 2; }
#endif
