// Runs a program for Windows on macOS, for tests where no Windows is at hand: windows PROGRAM ARGS..
//
// This loads the PE file, and takes the place of the system and the C library, in the same way as
// `linux.c`. It is only for x86, so machines with ARM need Rosetta.
//
// Without arguments, this writes a list of its functions, which a linker makes a library from.

#include <CommonCrypto/CommonCrypto.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define W __attribute__((ms_abi))
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

extern char **environ;
static const char *program, *loader;
static char shared[40];

static void die(const char *what) {
    fprintf(stderr, "windows.c: %s\n", what);
    _exit(99);
}

// Errors: this system and Windows.
static const int errors[][2] = {
    {ENOENT, 2}, {ENOTDIR, 3}, {EACCES, 5}, {EPERM, 5}, {EISDIR, 5}, {EEXIST, 183},
    {ENOTEMPTY, 145}, {EPIPE, 232}, {EINVAL, 87}, {EAGAIN, 10035}, {EINTR, 10004},
    {EADDRINUSE, 10048}, {EADDRNOTAVAIL, 10049}, {ECONNABORTED, 10053}, {ECONNRESET, 10054},
    {ENOTCONN, 10057}, {ETIMEDOUT, 10060}, {ECONNREFUSED, 10061},
};
static _Thread_local u32 last;

static int fail(void) {
    last = 31;
    for (size_t i = 0; i < sizeof errors / sizeof *errors; i++)
        if (errors[i][0] == errno) {
            last = errors[i][1];
            break;
        }
    return 0;
}

static int fail_with(u32 e) {
    last = e;
    return 0;
}

W static u32 w_GetLastError(void) { return last; }
W static void w_SetLastError(u32 n) { last = n; }

// Text.

static int wide_len(const u16 *s) {
    int n = 0;
    while (s[n]) n++;
    return n;
}

/// Gives new memory, with a zero at the end.
static char *narrow(const u16 *s, int n) {
    char *out = malloc(n * 3 + 1), *p = out;
    for (int i = 0; i < n; i++) {
        u32 c = s[i];
        if (c >= 0xd800 && c < 0xdc00 && i + 1 < n) c = 0x10000 + ((c - 0xd800) << 10) + s[++i] - 0xdc00;
        if (c < 0x80) *p++ = c;
        else if (c < 0x800) *p++ = c >> 6 | 0xc0, *p++ = (c & 63) | 0x80;
        else if (c < 0x10000) *p++ = c >> 12 | 0xe0, *p++ = (c >> 6 & 63) | 0x80, *p++ = (c & 63) | 0x80;
        else *p++ = c >> 18 | 0xf0, *p++ = (c >> 12 & 63) | 0x80, *p++ = (c >> 6 & 63) | 0x80,
             *p++ = (c & 63) | 0x80;
    }
    *p = 0;
    return out;
}

/// Gives how many units it wrote, without the zero at the end. This expects valid text.
static int widen(const char *from, u16 *to) {
    const uint8_t *s = (const uint8_t *)from;
    int n = 0;
    while (*s) {
        u32 c = *s++;
        int more = c < 0x80 ? 0 : c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
        if (more) c &= 0x3f >> more;
        while (more--) c = c << 6 | (*s++ & 63);
        if (c >= 0x10000) {
            to[n++] = 0xd800 + ((c - 0x10000) >> 10);
            c = 0xdc00 + ((c - 0x10000) & 0x3ff);
        }
        to[n++] = c;
    }
    to[n] = 0;
    return n;
}

static u16 *wide(const char *s) {
    u16 *out = malloc(strlen(s) * 2 + 2);
    widen(s, out);
    return out;
}

/// Gives a text back in the way of most functions.
static u32 answer(const char *s, u16 *to, u32 room) {
    u16 *all = wide(s);
    u32 n = wide_len(all);
    if (n < room) memcpy(to, all, n * 2 + 2);
    free(all);
    return n < room ? n : n + 1;
}

static char *path_of(const u16 *s) {
    char *p = narrow(s, wide_len(s));
    for (char *c = p; *c; c++)
        if (*c == '\\') *c = '/';
    return p;
}

// Handles.

struct handle { enum { FILE_, THREAD, PROCESS } kind; int file; pid_t id; pthread_t thread; u32 status; int over; };
static struct handle standard[3] = {{FILE_, 0}, {FILE_, 1}, {FILE_, 2}};
#define NONE ((void *)-1)

static struct handle *new_handle(int kind) {
    struct handle *h = calloc(1, sizeof *h);
    h->kind = kind;
    return h;
}

static struct handle *new_file(int file) {
    struct handle *h = new_handle(FILE_);
    h->file = file;
    fcntl(file, F_SETFD, FD_CLOEXEC);
    return h;
}

W static int w_CloseHandle(struct handle *h) {
    if (h == NONE || !h) die("CloseHandle without a handle");
    if (h->kind == FILE_) close(h->file);
    if (h < standard || h >= standard + 3) free(h);
    return 1;
}

W static struct handle *w_GetStdHandle(u32 which) {
    if (which < 0xfffffff4 || which > 0xfffffff6) die("GetStdHandle with an unknown number");
    return &standard[0xfffffff6 - which];
}

W static int w_SetHandleInformation(struct handle *h, u32 which, u32 how) {
    if (which != 1) die("SetHandleInformation with an unknown flag");
    // A socket is its own number here.
    int file = (u64)h < 65536 ? (int)(u64)h : h->file;
    if (file > 2) fcntl(file, F_SETFD, how ? 0 : FD_CLOEXEC);
    return 1;
}

W static struct handle *w_CreateFileW(const u16 *name, u32 access, u32 share, void *safety, u32 how,
                                      u32 flags, void *like) {
    char *p = path_of(name);
    int to = access == 0x40000000 ? O_WRONLY : access == 0x120114 ? O_WRONLY | O_APPEND : O_RDONLY;
    if (access && access != 0x80000000 && to == O_RDONLY) die("CreateFileW with unknown rights");
    if (share != 7 || safety || like) die("CreateFileW with unknown arguments");
    if (how == 2) to |= O_CREAT | O_TRUNC;
    else if (how == 4) to |= O_CREAT;
    else if (how != 3) die("CreateFileW with an unknown number");
    if (!strcmp(p, "NUL")) strcpy(p = malloc(16), "/dev/null");
    int file = open(p, to | O_CLOEXEC, 0666);
    struct stat s;
    if (file < 0) return fail(), NONE;
    if (!fstat(file, &s) && S_ISDIR(s.st_mode) && !(flags & 0x2000000)) return fail_with(5), close(file), NONE;
    free(p);
    return new_file(file);
}

W static int w_ReadFile(struct handle *h, void *to, u32 n, u32 *done, void *zero) {
    struct stat s;
    ssize_t got = read(h->file, to, n);
    *done = got < 0 ? 0 : got;
    if (got < 0) return fail();
    if (!got && !fstat(h->file, &s) && S_ISFIFO(s.st_mode)) return fail_with(109);
    return 1;
}

W static int w_WriteFile(struct handle *h, const void *from, u32 n, u32 *done, void *zero) {
    ssize_t got = write(h->file, from, n);
    *done = got < 0 ? 0 : got;
    return got < 0 ? fail() : 1;
}

W static int w_CreatePipe(struct handle **from, struct handle **to, void *safety, u32 size) {
    int both[2];
    if (pipe(both)) return fail();
    fcntl(both[1], F_SETNOSIGPIPE, 1);
    *from = new_file(both[0]);
    *to = new_file(both[1]);
    return 1;
}

W static int w_GetConsoleMode(struct handle *h, u32 *out) { return fail_with(6); }
W static int w_console(void) { die("there is no console"); return 0; }

// Files.

static u32 attributes(const struct stat *s, const char *path) {
    struct stat to;
    if (S_ISLNK(s->st_mode)) return !stat(path, &to) && S_ISDIR(to.st_mode) ? 1024 | 16 : 1024;
    if (S_ISDIR(s->st_mode)) return 16;
    return s->st_mode & S_IWUSR ? 128 : 1;
}

W static u32 w_GetFileAttributesW(const u16 *name) {
    struct stat s;
    char *p = path_of(name);
    u32 out = lstat(p, &s) ? fail() - 1u : attributes(&s, p);
    free(p);
    return out;
}

W static int w_GetFileInformationByHandle(struct handle *h, u32 *out) {
    struct stat s;
    if (fstat(h->file, &s)) return fail();
    memset(out, 0xaa, 52);
    out[0] = attributes(&s, "");
    return 1;
}

static int path_call(const u16 *name, int (*f)(const char *)) {
    char *p = path_of(name);
    int e = f(p);
    free(p);
    return e ? fail() : 1;
}

static int make(const char *p) {
    int e = mkdir(p, 0777);
    if (e && errno == ENOENT) errno = ENOTDIR;
    return e;
}

// Windows does not remove a file that is marked as fixed.
static int remove_file(const char *p) {
    struct stat s;
    if (!lstat(p, &s) && S_ISREG(s.st_mode) && !(s.st_mode & S_IWUSR)) {
        errno = EACCES;
        return -1;
    }
    return unlink(p);
}

W static int w_DeleteFileW(const u16 *name) { return path_call(name, remove_file); }

W static int w_SetFileAttributesW(const u16 *name, u32 attributes) {
    if (attributes != 128) die("SetFileAttributesW with unknown attributes");
    char *p = path_of(name);
    int e = chmod(p, 0644);
    free(p);
    return e ? fail() : 1;
}

static int remove_folder(const char *p) {
    struct stat s;
    return !lstat(p, &s) && S_ISLNK(s.st_mode) ? unlink(p) : rmdir(p);
}

W static int w_RemoveDirectoryW(const u16 *name) { return path_call(name, remove_folder); }
W static int w_CreateDirectoryW(const u16 *name, void *safety) { return path_call(name, make); }

W static int w_MoveFileExW(const u16 *from, const u16 *to, u32 how) {
    char *a = path_of(from), *b = path_of(to);
    if (how != 1) die("MoveFileExW with an unknown flag");
    int e = rename(a, b);
    free(a);
    free(b);
    return e ? fail() : 1;
}

W static int w_FindNextFileW(DIR *d, uint8_t *out) {
    struct dirent *e = readdir(d);
    if (!e) return fail_with(18);
    memset(out, 0xaa, 592);
    widen(e->d_name, (u16 *)(out + 44));
    return 1;
}

W static DIR *w_FindFirstFileW(const u16 *what, uint8_t *out) {
    char *p = path_of(what);
    size_t n = strlen(p);
    if (n < 2 || strcmp(p + n - 2, "/*")) die("FindFirstFileW with an unknown pattern");
    p[n - 1] = 0;
    DIR *d = opendir(p);
    free(p);
    if (!d) return fail(), NONE;
    w_FindNextFileW(d, out);
    return d;
}

W static int w_FindClose(DIR *d) { return !closedir(d); }

W static u32 w_GetFinalPathNameByHandleW(struct handle *h, u16 *to, u32 room, u32 how) {
    char all[PATH_MAX + 8] = "\\\\?\\";
    if (fcntl(h->file, F_GETPATH, all + 4)) return fail();
    return answer(all, to, room);
}

// Time and threads. A lock and a condition are one word, which starts as zero.

struct lock { _Atomic(void *) word; };

static pthread_mutex_t *mutex(struct lock *l) {
    void *old = l->word;
    if (old) return old;
    pthread_mutex_t *new = malloc(sizeof *new);
    pthread_mutex_init(new, 0);
    if (atomic_compare_exchange_strong(&l->word, &old, new)) return new;
    free(new);
    return old;
}

static pthread_cond_t *condition(struct lock *l) {
    void *old = l->word;
    if (old) return old;
    pthread_cond_t *new = malloc(sizeof *new);
    pthread_cond_init(new, 0);
    if (atomic_compare_exchange_strong(&l->word, &old, new)) return new;
    free(new);
    return old;
}

W static void w_AcquireSRWLockExclusive(struct lock *l) { pthread_mutex_lock(mutex(l)); }
// Only one byte of the result counts.
W static u64 w_TryAcquireSRWLockExclusive(struct lock *l) {
    return 0xaaaaaaaaaaaaaa00 | !pthread_mutex_trylock(mutex(l));
}
W static void w_ReleaseSRWLockExclusive(struct lock *l) { pthread_mutex_unlock(mutex(l)); }
W static void w_WakeConditionVariable(struct lock *c) { pthread_cond_signal(condition(c)); }
W static void w_WakeAllConditionVariable(struct lock *c) { pthread_cond_broadcast(condition(c)); }

W static int w_SleepConditionVariableSRW(struct lock *c, struct lock *l, u32 ms, u32 how) {
    if (how) die("SleepConditionVariableSRW with an unknown flag");
    if (ms == ~0u) return !pthread_cond_wait(condition(c), mutex(l));
    struct timespec t = {ms / 1000, ms % 1000 * 1000000};
    return pthread_cond_timedwait_relative_np(condition(c), mutex(l), &t) ? fail_with(1460) : 1;
}

struct start { W u32 (*code)(void *); void *data; };

static void *run(void *p) {
    struct start s = *(struct start *)p;
    free(p);
    s.code(s.data);
    return 0;
}

W static struct handle *w_CreateThread(void *safety, u64 stack, void *code, void *data, u32 how, u32 *id) {
    if (safety || how != 0x10000 || id) die("CreateThread with unknown arguments");
    struct start *s = malloc(sizeof *s);
    s->code = code;
    s->data = data;
    struct handle *h = new_handle(THREAD);
    pthread_attr_t a;
    pthread_attr_init(&a);
    pthread_attr_setstacksize(&a, stack);
    if (pthread_create(&h->thread, &a, run, s)) return fail(), NULL;
    return h;
}

// Fibers.

struct fiber { void *sp; W void (*code)(void *); void *data; uint8_t *stack; u64 size; };
static _Thread_local struct fiber *running;

// Stores the registers that a call must not change on the stack, whose end goes to the first address,
// and goes on at the second one.
void change_stack(void **from, void *to);
__asm__(".globl _change_stack\n_change_stack:\n"
        "push %rbp\npush %rbx\npush %r12\npush %r13\npush %r14\npush %r15\n"
        "mov %rsp, (%rdi)\nmov %rsi, %rsp\n"
        "pop %r15\npop %r14\npop %r13\npop %r12\npop %rbx\npop %rbp\nret\n");

W static struct fiber *w_ConvertThreadToFiberEx(void *data, u32 how) {
    if (data || how != 1 || running) die("ConvertThreadToFiberEx with unknown arguments");
    return running = calloc(1, sizeof *running);
}

W static int w_ConvertFiberToThread(void) {
    if (!running || running->stack) die("ConvertFiberToThread outside of the first fiber");
    free(running);
    running = 0;
    return 1;
}

static __attribute__((noinline)) struct fiber *this_fiber(void) {
    __asm__ volatile("");
    return running;
}

static void enter(void) {
    struct fiber *f = this_fiber();
    f->code(f->data);
    die("a fiber that ends");
}

W static struct fiber *w_CreateFiberEx(u64 first, u64 size, u32 how, void *code, void *data) {
    if (how != 1 || !size || first > size) die("CreateFiberEx with unknown arguments");
    uint8_t *stack = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    if (stack == MAP_FAILED) return fail(), NULL;
    struct fiber *f = calloc(1, sizeof *f);
    f->code = code;
    f->data = data;
    f->stack = stack;
    f->size = size;
    void **top = (void **)(stack + size) - 8;
    top[6] = enter;
    f->sp = top;
    return f;
}

W static void w_SwitchToFiber(struct fiber *to) {
    struct fiber *from = this_fiber();
    if (!from || from == to) die("SwitchToFiber in a wrong place");
    running = to;
    change_stack(&from->sp, to->sp);
}

W static void w_DeleteFiber(struct fiber *f) {
    if (!f->stack || f == running) die("DeleteFiber of a fiber that runs");
    munmap(f->stack, f->size);
    free(f);
}

W static u32 w_WaitForSingleObject(struct handle *h, u32 ms) {
    int status;
    if (ms != ~0u) die("WaitForSingleObject with a limit");
    if (h->kind == THREAD) pthread_join(h->thread, 0);
    else if (h->kind == PROCESS && !h->over) {
        while (waitpid(h->id, &status, 0) < 0 && errno == EINTR) {}
        h->status = WIFSIGNALED(status) ? 0xc0000005 : WEXITSTATUS(status);
        h->over = 1;
    }
    return 0;
}

W static u32 w_TlsAlloc(void) {
    pthread_key_t k;
    pthread_key_create(&k, 0);
    return k;
}

W static void *w_TlsGetValue(u32 key) {
    last = 0;
    return pthread_getspecific(key);
}

W static int w_TlsSetValue(u32 key, void *v) { return !pthread_setspecific(key, v); }

W static int w_QueryPerformanceCounter(u64 *out) {
    *out = clock_gettime_nsec_np(CLOCK_UPTIME_RAW) / 100;
    return 1;
}

W static int w_QueryPerformanceFrequency(u64 *out) { *out = 10000000; return 1; }

W static void w_GetSystemTimePreciseAsFileTime(u64 *out) {
    *out = clock_gettime_nsec_np(CLOCK_REALTIME) / 100 + 11644473600ull * 10000000;
}

W static void w_Sleep(u32 ms) { usleep(ms * 1000); }
W static u32 w_GetActiveProcessorCount(u16 group) {
    if (group != 0xffff) die("GetActiveProcessorCount with an unknown group");
    return sysconf(_SC_NPROCESSORS_ONLN);
}

// The program itself, and others.

/// Adds an argument with the signs that `split` needs.
static void quote(const char *s, char **to) {
    int slashes = 0;
    *(*to)++ = '"';
    for (; *s; s++) {
        if (*s == '"') while (slashes-- >= 0) *(*to)++ = '\\';
        slashes = *s == '\\' ? slashes + 1 : 0;
        *(*to)++ = *s;
    }
    while (slashes-- > 0) *(*to)++ = '\\';
    *(*to)++ = '"';
    *(*to)++ = ' ';
}

static u16 *line;

static void make_line(char **argv) {
    size_t n = 1;
    for (char **a = argv; *a; a++) n += strlen(*a) * 2 + 3;
    char *all = malloc(n), *to = all;
    while (*argv) quote(*argv++, &to);
    to[-1] = 0;
    line = wide(all);
    free(all);
}

/// Takes a line apart in the way that the C library of Windows does.
static char **split(char *s) {
    char **out = calloc(strlen(s) / 2 + 3, sizeof *out);
    int n = 0;
    while (*s) {
        while (*s == ' ' || *s == '\t') s++;
        if (!*s) break;
        char *to = out[n++] = calloc(1, strlen(s) + 1);
        int quoted = 0;
        for (; *s && (quoted || (*s != ' ' && *s != '\t')); s++) {
            int slashes = strspn(s, "\\");
            if (s[slashes] == '"' && slashes) {
                memset(to, '\\', slashes / 2);
                to += slashes / 2;
                s += slashes;
                if (slashes % 2) {
                    *to++ = '"';
                    continue;
                }
            }
            if (*s == '"' && quoted && s[1] == '"') *to++ = *s++;
            else if (*s == '"') quoted = !quoted;
            else *to++ = *s;
        }
    }
    return out;
}

W static const u16 *w_GetCommandLineW(void) { return line; }

W static u32 w_GetModuleFileNameW(void *which, u16 *to, u32 room) {
    if (which) die("GetModuleFileNameW of another module");
    u16 *all = wide(program);
    u32 n = wide_len(all);
    // Unlike the others, this one fills the room.
    memcpy(to, all, (n < room ? n + 1 : room) * 2);
    if (n >= room) to[room - 1] = 0, last = 122;
    free(all);
    return n < room ? n : room;
}

W static u32 w_GetCurrentProcessId(void) { return getpid(); }

W static u32 w_GetEnvironmentVariableW(const u16 *name, u16 *to, u32 room) {
    char *n = narrow(name, wide_len(name)), *v = getenv(n);
    free(n);
    return v ? answer(v, to, room) : fail_with(203);
}

W static int w_SetEnvironmentVariableW(const u16 *name, const u16 *value) {
    char *n = narrow(name, wide_len(name));
    if (value) setenv(n, narrow(value, wide_len(value)), 1);
    else unsetenv(n);
    return 1;
}

W static u16 *w_GetEnvironmentStringsW(void) {
    size_t n = 1;
    for (char **e = environ; *e; e++) n += strlen(*e) + 1;
    u16 *all = malloc(n * 2), *to = all;
    for (char **e = environ; *e; e++) to += widen(*e, to) + 1;
    *to = 0;
    return all;
}

W static int w_FreeEnvironmentStringsW(u16 *all) { free(all); return 1; }

// Only for TLS, which is not tried here.
W static void *w_LoadLibraryA(const char *name) { (void)name; return 0; }
W static void *w_GetProcAddress(void *library, const char *name) {
    (void)library;
    (void)name;
    return 0;
}

struct startup { u32 size; void *names[3]; u32 places[7], flags; u16 shown, more_size; void *more;
                 struct handle *files[3]; };
struct process { struct handle *process, *thread; u32 id, thread_id; };

W static int w_CreateProcessW(const u16 *name, u16 *text, void *safety, void *thread_safety, int inherit,
                              u32 how, const u16 *variables, const u16 *folder, struct startup *start,
                              struct process *out) {
    if (name || safety || thread_safety || inherit != 1 || how != 0x400 || start->size != 104 ||
        start->flags != 0x100)
        die("CreateProcessW with unknown arguments");
    char *all = narrow(text, wide_len(text)), **given = split(all), **env = environ;
    if (variables) {
        int n = 0;
        const u16 *p = variables;
        for (; *p; p += wide_len(p) + 1) n++;
        env = calloc(n + 1, sizeof *env);
        for (n = 0, p = variables; *p; p += wide_len(p) + 1) env[n++] = narrow(p, wide_len(p));
    }
    posix_spawn_file_actions_t files;
    posix_spawnattr_t only;
    posix_spawn_file_actions_init(&files);
    posix_spawnattr_init(&only);
    posix_spawnattr_setflags(&only, POSIX_SPAWN_CLOEXEC_DEFAULT);
    for (int i = 0; i < 3; i++) {
        int f = start->files[i]->file;
        if (fcntl(f, F_GETFD) & FD_CLOEXEC) die("CreateProcessW with a file that is not inherited");
        posix_spawn_file_actions_adddup2(&files, f, i);
    }
    if (folder) posix_spawn_file_actions_addchdir_np(&files, narrow(folder, wide_len(folder)));
    char head[2] = {0};
    int file = open(given[0], O_RDONLY | O_CLOEXEC), n = 0, e;
    if (file >= 0) read(file, head, 2), close(file);
    if (head[0] == 'M' && head[1] == 'Z') {
        while (given[n]) n++;
        char **more = calloc(n + 2, sizeof *more);
        more[0] = (char *)loader;
        memcpy(more + 1, given, n * sizeof *more);
        given = more;
    }
    pid_t id;
    e = posix_spawnp(&id, given[0], &files, &only, given, env);
    posix_spawn_file_actions_destroy(&files);
    posix_spawnattr_destroy(&only);
    if (e) return errno = e, fail();
    out->process = new_handle(PROCESS);
    out->process->id = id;
    out->thread = new_handle(PROCESS);
    out->id = id;
    return 1;
}

W static int w_GetExitCodeProcess(struct handle *h, u32 *out) { *out = h->status; return 1; }
W static int w_TerminateProcess(struct handle *h, u32 status) { return !kill(h->id, SIGKILL); }

static void clean(void) {
    if (*shared) shm_unlink(shared);
}

W static void w__exit(int status) { clean(); _exit(status); }
W static void w_exit(int status) { clean(); exit(status); }

W static void *w_CreateFileMappingW(void *f, void *safety, u32 may, u32 high, u32 low, const u16 *name) {
    char *n = narrow(name, wide_len(name)), at[40];
    if (f != NONE || safety || may != 4 || high || strncmp(n, "Local\\", 6)) die("CreateFileMappingW");
    snprintf(at, 40, "/%s", n + 6);
    int file = shm_open(at, O_RDWR | O_CREAT | O_EXCL, 0600);
    if (file >= 0) {
        // Whoever makes it also removes it.
        strcpy(shared, at);
        ftruncate(file, low);
    } else file = shm_open(at, O_RDWR, 0600);
    if (file < 0) return fail(), NULL;
    void *p = mmap(0, low, PROT_READ | PROT_WRITE, MAP_SHARED, file, 0);
    close(file);
    return p;
}

W static void *w_MapViewOfFile(void *map, u32 how, u32 high, u32 low, u64 n) {
    if (how != 6 || high || low || n) die("MapViewOfFile with unknown arguments");
    return map;
}

W static int w_SetConsoleCtrlHandler(void *f, int add) { return 1; }

W static u32 w_FormatMessageW(u32 how, void *from, u32 n, u32 language, u16 *to, u32 room, void *more) {
    char all[300];
    int e = n;
    if (how != 0x1200 || from || more) die("FormatMessageW with unknown arguments");
    for (size_t i = 0; i < sizeof errors / sizeof *errors; i++)
        if (errors[i][1] == n) e = errors[i][0];
    snprintf(all, 300, "%s.\r\n", strerror(e));
    return answer(all, to, room);
}

// Sockets.

W static int w_WSAStartup(u16 version, uint8_t *out) {
    memset(out, 0xaa, 408);
    return version != 0x202;
}

struct poll { u64 file; short wanted, found; };

W static int w_WSAPoll(struct poll *all, u32 count, int ms) {
    struct pollfd *p = calloc(count, sizeof *p);
    for (u32 i = 0; i < count; i++) {
        short w = all[i].wanted;
        if (!w || w & ~0x310) die("WSAPoll with an unknown event");
        p[i].fd = (int)all[i].file;
        p[i].events = (w & 0x300 ? POLLIN : 0) | (w & 0x10 ? POLLOUT : 0);
    }
    int n = poll(p, count, ms);
    if (n < 0) fail();
    for (u32 i = 0; i < count; i++) {
        short r = n < 0 ? 0 : p[i].revents;
        all[i].found = (r & POLLIN ? 0x100 : 0) | (r & POLLOUT ? 0x10 : 0) | (r & POLLERR ? 1 : 0) |
                       (r & POLLHUP ? 2 : 0) | (r & POLLNVAL ? 4 : 0);
    }
    free(p);
    return n;
}

static int calm(int s) {
    int yes = 1;
    fcntl(s, F_SETFD, FD_CLOEXEC);
    setsockopt(s, SOL_SOCKET, SO_NOSIGPIPE, &yes, 4);
    return s;
}

static int family_from(int f) { return f == 23 ? AF_INET6 : f; }
static u16 family_to(int f) { return f == AF_INET6 ? 23 : f; }

W static u64 w_WSASocketW(int family, int kind, int protocol, void *info, u32 group, u32 how) {
    if ((kind != 1 && kind != 2) || protocol || info || group || how != 0x81) die("WSASocketW with unknown arguments");
    int s = socket(family_from(family), kind == 1 ? SOCK_STREAM : SOCK_DGRAM, 0);
    return s < 0 ? fail() - 1ull : calm(s);
}

static struct sockaddr *address(const void *from, int n, struct sockaddr_storage *room) {
    memcpy(room, from, n);
    room->ss_family = family_from(*(const u16 *)from);
    room->ss_len = n;
    return (struct sockaddr *)room;
}

W static int w_connect(u64 s, const void *to, int n) {
    struct sockaddr_storage room;
    return connect(s, address(to, n, &room), n) ? fail() - 1 : 0;
}

W static int w_bind(u64 s, const void *to, int n) {
    struct sockaddr_storage room;
    int yes = 1;
    // Windows gives a port that was just used without asking.
    setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &yes, 4);
    return bind(s, address(to, n, &room), n) ? fail() - 1 : 0;
}

W static int w_listen(u64 s, int most) { return listen(s, most) ? fail() - 1 : 0; }

W static u64 w_accept(u64 s, void *from, void *len) {
    int new = accept(s, 0, 0);
    return new < 0 ? fail() - 1ull : calm(new);
}

W static int w_getsockname(u64 s, void *out, int *len) {
    if (getsockname(s, out, (socklen_t *)len)) return fail() - 1;
    *(u16 *)out = family_to(((struct sockaddr *)out)->sa_family);
    return 0;
}

W static int w_getpeername(u64 s, void *out, int *len) {
    if (getpeername(s, out, (socklen_t *)len)) return fail() - 1;
    *(u16 *)out = family_to(((struct sockaddr *)out)->sa_family);
    return 0;
}

W static int w_shutdown(u64 s, int how) { return shutdown(s, how) ? fail() - 1 : 0; }

W static int w_setsockopt(u64 s, int level, int name, const void *value, int n) {
    if (level != 6 || name != 1) die("setsockopt with an unknown number");
    return setsockopt(s, IPPROTO_TCP, 1, value, n) ? fail() - 1 : 0;
}

W static int w_ioctlsocket(u64 s, int what, u32 *value) {
    int yes = *value;
    if ((u32)what != 0x8004667e) die("ioctlsocket with an unknown number");
    return ioctl(s, FIONBIO, &yes) ? fail() - 1 : 0;
}

W static int w_recv(u64 s, void *to, int n, int how) {
    ssize_t got = recv(s, to, n, how);
    return got < 0 ? fail() - 1 : got;
}

W static int w_send(u64 s, const void *from, int n, int how) {
    ssize_t got = send(s, from, n, how);
    // It says that the other side is gone in another way.
    if (got < 0 && errno == EPIPE) errno = ECONNRESET;
    return got < 0 ? fail() - 1 : got;
}

W static int w_closesocket(u64 s) { return close(s); }

struct info { int flags, family, kind, protocol; u64 len; char *name; uint8_t *at; struct info *next; };

W static int w_getaddrinfo(const char *host, const char *port, const struct info *how, struct info **out) {
    struct addrinfo h = {0}, *found, *a;
    if (how->flags != 8 || how->kind != 1) die("getaddrinfo with an unknown flag");
    h.ai_flags = AI_NUMERICSERV;
    h.ai_socktype = SOCK_STREAM;
    if (getaddrinfo(host, port, &h, &found)) return 11001;
    for (a = found; a; a = a->ai_next) {
        struct info *i = calloc(1, sizeof *i + a->ai_addrlen);
        i->family = family_to(a->ai_family);
        i->kind = 1;
        i->len = a->ai_addrlen;
        i->at = (uint8_t *)(i + 1);
        memcpy(i->at, a->ai_addr, i->len);
        *(u16 *)i->at = i->family;
        *out = i;
        out = &i->next;
    }
    *out = 0;
    freeaddrinfo(found);
    return 0;
}

W static void w_freeaddrinfo(struct info *i) {
    while (i) {
        struct info *next = i->next;
        free(i);
        i = next;
    }
}

// The library for secrets.

W static int w_BCryptGenRandom(void *from, void *to, u32 n, u32 how) {
    if (from || how != 2) die("BCryptGenRandom with unknown arguments");
    arc4random_buf(to, n);
    return 0;
}

W static int w_BCryptHash(u64 kind, const void *key, u32 n, const void *data, u32 len, void *out, u32 size) {
    if (size != 32 || (kind != 0x41 && kind != 0xb1)) die("BCryptHash with unknown arguments");
    if (kind == 0x41) CC_SHA256(data, len, out);
    else CCHmac(kCCHmacAlgSHA256, key, n, data, len, out);
    return 0;
}

W static int w_BCryptDeriveKeyPBKDF2(u64 kind, const char *key, u32 n, const uint8_t *salt, u32 len,
                                     u64 rounds, uint8_t *out, u32 size, u32 how) {
    if (kind != 0xb1 || how) die("BCryptDeriveKeyPBKDF2 with unknown arguments");
    if (!rounds) return -1;
    return CCKeyDerivationPBKDF(kCCPBKDF2, key, n, salt, len, kCCPRFHmacAlgSHA256, rounds, out, size);
}

// The C library, where only the way of a call differs.

W static void *w_malloc(size_t n) { return malloc(n); }
W static void *w_realloc(void *p, size_t n) { return realloc(p, n); }
W static void w_free(void *p) { free(p); }
W static void *w_memmove(void *to, const void *from, size_t n) { return memmove(to, from, n); }
W static void *w_memset(void *p, int b, size_t n) { return memset(p, b, n); }
W static int w_memcmp(const void *p, const void *q, size_t n) { return memcmp(p, q, n); }
W static void *w_memchr(const void *p, int b, size_t n) { return memchr(p, b, n); }
W static double w_strtod(const char *s, char **end) { return strtod(s, end); }
W static double w_fmod(double a, double b) { return fmod(a, b); }
W static double w_fmin(double a, double b) { return fmin(a, b); }
W static double w_fmax(double a, double b) { return fmax(a, b); }
W static double w_round(double a) { return round(a); }
W static void w_GetCurrentThreadStackLimits(u64 *low, u64 *high) {
    struct fiber *f = this_fiber();
    *high = f && f->stack ? (u64)(f->stack + f->size) : (u64)pthread_get_stackaddr_np(pthread_self());
    *low = f && f->stack ? (u64)f->stack : *high - pthread_get_stacksize_np(pthread_self());
}

W static int w_atoi(const char *s) { return atoi(s); }
W static char *w_getenv(const char *s) { return getenv(s); }

#define F(name) {#name, w_##name}
static const struct { const char *name; void *at; } names[] = {
    F(AcquireSRWLockExclusive), F(BCryptDeriveKeyPBKDF2), F(BCryptGenRandom), F(BCryptHash),
    F(CloseHandle), F(ConvertFiberToThread), F(ConvertThreadToFiberEx), F(CreateFiberEx),
    F(DeleteFiber), F(GetCurrentThreadStackLimits), F(SwitchToFiber), F(CreateDirectoryW), F(CreateFileMappingW), F(CreateFileW), F(CreatePipe),
    F(CreateProcessW), F(CreateThread), F(DeleteFileW), F(FindClose), F(FindFirstFileW),
    F(FindNextFileW), F(FormatMessageW), F(FreeEnvironmentStringsW), F(GetProcAddress), F(LoadLibraryA), F(GetActiveProcessorCount),
    F(GetCommandLineW), F(GetConsoleMode), F(GetCurrentProcessId), F(GetEnvironmentStringsW),
    F(GetEnvironmentVariableW), F(GetExitCodeProcess), F(GetFileAttributesW),
    F(GetFileInformationByHandle), F(GetFinalPathNameByHandleW), F(GetLastError),
    F(GetModuleFileNameW), F(GetStdHandle), F(GetSystemTimePreciseAsFileTime), F(MapViewOfFile),
    F(MoveFileExW), F(QueryPerformanceCounter), F(QueryPerformanceFrequency), F(ReadFile),
    F(ReleaseSRWLockExclusive), F(RemoveDirectoryW), F(SetConsoleCtrlHandler),
    F(SetEnvironmentVariableW), F(SetFileAttributesW), F(SetHandleInformation), F(SetLastError), F(Sleep),
    F(SleepConditionVariableSRW), F(TerminateProcess), F(TlsAlloc), F(TlsGetValue), F(TlsSetValue),
    F(TryAcquireSRWLockExclusive), F(WSAPoll), F(WSASocketW), F(WSAStartup), F(WaitForSingleObject),
    F(WakeAllConditionVariable), F(WakeConditionVariable), F(WriteFile), F(_exit), F(accept),
    F(atoi), F(bind), F(closesocket), F(connect), F(exit), F(fmax), F(fmin), F(fmod), F(free),
    F(freeaddrinfo), F(getaddrinfo), F(getenv), F(getpeername), F(getsockname), F(ioctlsocket), F(listen), F(malloc),
    F(memchr), F(memcmp), F(memmove), F(memset), F(realloc), F(recv), F(round), F(send),
    F(setsockopt), F(shutdown), F(strtod), {"ReadConsoleW", w_console}, {"WriteConsoleW", w_console},
};
static const int count = sizeof names / sizeof *names;

/// Makes the code that a program calls instead of a function. It spoils everything that a function
/// may change before it goes there: the 32 bytes above the address to return to, and registers.
static uint8_t *stub(uint8_t *p, void *to) {
    static const uint8_t spoil[] = {
        0x48, 0xb8, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, // mov rax, 0xaa..
        0x48, 0x89, 0x44, 0x24, 0x08, 0x48, 0x89, 0x44, 0x24, 0x10, // mov [rsp + 8], rax ..
        0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x89, 0x44, 0x24, 0x20,
        0x49, 0x89, 0xc2, 0x49, 0x89, 0xc3,                         // mov r10, rax; mov r11, rax
        0x66, 0x48, 0x0f, 0x6e, 0xe0, 0x66, 0x48, 0x0f, 0x6e, 0xe8, // movq xmm4, rax ..
        0x48, 0xb8,
    };
    memcpy(p, spoil, sizeof spoil);
    memcpy(p + sizeof spoil, &to, 8);
    p += sizeof spoil + 8;
    *p++ = 0xff; // jmp rax
    *p++ = 0xe0;
    return p;
}

int main(int argc, char **argv, char **env) {
    if (argc < 2) {
        printf("LIBRARY system.dll\nEXPORTS\n");
        for (int i = 0; i < count; i++) printf("%s\n", names[i].name);
        return 0;
    }
    loader = realpath(argv[0], 0);
    program = realpath(argv[1], 0);
    int file = open(argv[1], O_RDONLY | O_CLOEXEC);
    struct stat s;
    if (file < 0 || fstat(file, &s)) die("cannot open the program");
    uint8_t *all = mmap(0, s.st_size, PROT_READ, MAP_PRIVATE, file, 0);
    close(file);
    uint8_t *head = all + *(u32 *)(all + 0x3c), *more = head + 24;
    if (memcmp(head, "PE\0\0\x64\x86", 6) || *(u16 *)more != 0x20b) die("wrong kind of file");
    u32 size = *(u32 *)(more + 56);
    uint8_t *base = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    uint8_t *sections = more + *(u16 *)(head + 20);
    int sections_count = *(u16 *)(head + 6);
    for (int i = 0; i < sections_count; i++) {
        u32 *d = (u32 *)(sections + 40 * i);
        memcpy(base + d[3], all + d[5], d[4] < d[2] ? d[4] : d[2]);
    }
    // Addresses in the program are for the place that it wants.
    uint8_t *r = base + *(u32 *)(more + 152), *end = r + *(u32 *)(more + 156);
    u64 moved = (u64)base - *(u64 *)(more + 24);
    while (r < end) {
        u32 page = *(u32 *)r, n = *(u32 *)(r + 4);
        for (u32 i = 8; i < n; i += 2) {
            u16 x = *(u16 *)(r + i);
            if (x >> 12 == 10) *(u64 *)(base + page + (x & 0xfff)) += moved;
            else if (x >> 12) die("an unknown relocation");
        }
        r += n;
    }
    uint8_t *stubs = mmap(0, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0), *next = stubs;
    for (u32 *d = (u32 *)(base + *(u32 *)(more + 120)); d[3]; d += 5)
        for (u64 *t = (u64 *)(base + d[4]); *t; t++) {
            const char *name = (char *)base + *t + 2;
            int i = 0;
            while (i < count && strcmp(names[i].name, name)) i++;
            if (i == count) die(name);
            *t = (u64)next;
            next = stub(next, names[i].at);
        }
    mprotect(stubs, 65536, PROT_READ | PROT_EXEC);
    for (int i = 0; i < sections_count; i++) {
        u32 *d = (u32 *)(sections + 40 * i);
        int may = d[9] & 0x20000000 ? PROT_READ | PROT_EXEC : d[9] & 0x80000000 ? PROT_READ | PROT_WRITE : PROT_READ;
        if (mprotect(base + d[3], (d[2] + 0x3fff) & ~0x3fffu, may)) die("cannot protect the program");
    }
    make_line(argv + 1);
    W int (*start)(int, char **, char **) = (void *)(base + *(u32 *)(more + 16));
    w_exit(start(argc - 1, argv + 1, env));
}
