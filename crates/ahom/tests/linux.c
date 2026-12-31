// Runs a program for Linux on macOS, for tests where no Linux is at hand: linux PROGRAM ARGS..
//
// This loads the ELF file, and takes the place of the C library. Each function here takes and gives
// what the one of Linux does: its numbers for errors and options, and the layout of its structs. It
// is only as right as what is known here about Linux, so it is no proof that a program works there.
//
// Without arguments, this writes the C code of a library with the same names, to link against.

#include <CommonCrypto/CommonCrypto.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <libkern/OSCacheControl.h>
#include <math.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/event.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static const char *program, *loader;

static void die(const char *what) {
    fprintf(stderr, "linux.c: %s\n", what);
    _exit(99);
}

// Errors: this system and Linux.
static const int errors[][2] = {
    {EAGAIN, 11},      {EDEADLK, 35},       {ENAMETOOLONG, 36}, {ENOSYS, 38},
    {ENOTEMPTY, 39},   {ELOOP, 40},         {ENOTSOCK, 88},     {EADDRINUSE, 98},
    {EADDRNOTAVAIL, 99}, {ECONNABORTED, 103}, {ECONNRESET, 104},  {EISCONN, 106},
    {ENOTCONN, 107},   {ETIMEDOUT, 110},    {ECONNREFUSED, 111}, {EHOSTUNREACH, 113},
    {EINPROGRESS, 115}, {EALREADY, 114},
};

static int to_linux(int e) {
    for (size_t i = 0; i < sizeof errors / sizeof *errors; i++)
        if (errors[i][0] == e) return errors[i][1];
    return e < 35 ? e : 1000 + e;
}

static int from_linux(int e) {
    for (size_t i = 0; i < sizeof errors / sizeof *errors; i++)
        if (errors[i][1] == e) return errors[i][0];
    return e;
}

static int *l_errno(void) {
    static _Thread_local int ours, theirs;
    if (errno != ours) {
        ours = errno;
        theirs = to_linux(ours);
    }
    return &theirs;
}

static char *l_strerror(int n) { return strerror(from_linux(n)); }

static void hide(int file) { fcntl(file, F_SETFD, FD_CLOEXEC); }

static int l_open(const char *path, int how, int mode) {
    int to = how & 3;
    const int flags[][2] = {{0x40, O_CREAT}, {0x200, O_TRUNC}, {0x400, O_APPEND}, {0x80000, O_CLOEXEC}};
    how &= ~3;
    for (int i = 0; i < 4; i++) {
        if (how & flags[i][0]) to |= flags[i][1];
        how &= ~flags[i][0];
    }
    if (how) die("open with an unknown flag");
    return open(path, to, mode);
}

static int l_fcntl(int file, int what, int value) {
    if (what == 2) return fcntl(file, F_SETFD, value);
    if (what != 4 || value & ~0x800) die("fcntl with an unknown number");
    return fcntl(file, F_SETFL, value ? O_NONBLOCK : 0);
}

static int l_pipe2(int *out, int how) {
    if (how != 0x80000) die("pipe2 with an unknown flag");
    if (pipe(out)) return -1;
    hide(out[0]);
    hide(out[1]);
    return 0;
}

static int l_statx(int folder, const char *path, int flags, unsigned what, uint8_t *out) {
    struct stat s;
    if (folder != -100 || (flags & ~0x100) || what != 3) die("statx with an unknown number");
    if (flags ? lstat(path, &s) : stat(path, &s)) return -1;
    memset(out, 0xaa, 256);
    *(uint16_t *)(out + 28) = s.st_mode;
    return 0;
}

static void *l_readdir(DIR *d) {
    static _Thread_local struct {
        uint64_t number, next;
        uint16_t len;
        uint8_t kind;
        char name[256];
    } out;
    struct dirent *e = readdir(d);
    if (!e) return 0;
    out.number = e->d_ino;
    out.len = 280;
    strlcpy(out.name, e->d_name, 256);
    return &out;
}

static ssize_t l_readlink(const char *path, char *to, size_t n) {
    if (strcmp(path, "/proc/self/exe")) return readlink(path, to, n);
    char full[PATH_MAX];
    if (!realpath(program, full)) return -1;
    size_t len = strlen(full);
    memcpy(to, full, len < n ? len : n);
    return len < n ? len : n;
}

static void *l_mmap(void *at, size_t n, int may, int how, int file, off_t from) {
    // MAP_PRIVATE, MAP_ANONYMOUS and MAP_NORESERVE
    if (how == 0x4022) return mmap(at, n, may, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, file, from);
    if (how != 0x21) die("mmap with an unknown flag");
    return mmap(at, n, may, MAP_SHARED | MAP_ANON, file, from);
}

static int l_madvise(void *at, size_t n, int what) {
    // MADV_NOHUGEPAGE, and MADV_DONTNEED, after which the memory is all zeros.
    if (what == 15) return 0;
    if (what != 4) die("madvise with an unknown number");
    size_t guard = 65536;
    void *p = mmap((char *)at + guard, n - guard, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
    return p == MAP_FAILED ? -1 : 0;
}

static long l_sysconf(int name) {
    if (name != 84) die("sysconf with an unknown number");
    return sysconf(_SC_NPROCESSORS_ONLN);
}

static ssize_t l_getrandom(void *to, size_t n, unsigned how) {
    if (how) die("getrandom with an unknown flag");
    arc4random_buf(to, n);
    return n;
}

// Time and threads.

static int l_clock_gettime(int which, struct timespec *out) {
    if (which != 0 && which != 1) die("clock_gettime with an unknown clock");
    return clock_gettime(which ? CLOCK_MONOTONIC : CLOCK_REALTIME, out);
}

static int l_condattr_init(int *how) { return *how = 0; }
static int l_condattr_destroy(int *how) { return 0; }
static int l_condattr_setclock(int *how, int which) { *how = which; return 0; }

static int l_cond_init(pthread_cond_t *c, int *how) {
    if (!how || *how != 1) die("a condition without the right clock");
    return pthread_cond_init(c, 0);
}

static int l_cond_timedwait(pthread_cond_t *c, pthread_mutex_t *m, struct timespec *end) {
    struct timespec now, left;
    if (end->tv_nsec < 0 || end->tv_nsec >= 1000000000) return 22;
    clock_gettime(CLOCK_MONOTONIC, &now);
    left.tv_sec = end->tv_sec - now.tv_sec;
    left.tv_nsec = end->tv_nsec - now.tv_nsec;
    if (left.tv_nsec < 0) {
        left.tv_nsec += 1000000000;
        left.tv_sec -= 1;
    }
    if (left.tv_sec < 0) left.tv_sec = left.tv_nsec = 0;
    return to_linux(pthread_cond_timedwait_relative_np(c, m, &left));
}

static int l_key_create(uint32_t *key, void (*end)(void *)) {
    pthread_key_t k;
    int e = pthread_key_create(&k, end);
    *key = k;
    return e;
}

static void *l_getspecific(uint32_t key) { return pthread_getspecific(key); }
static int l_setspecific(uint32_t key, void *value) { return pthread_setspecific(key, value); }

// A set of signals has 1024 bits.
static int l_sigemptyset(uint64_t *set) {
    memset(set, 0, 128);
    return 0;
}

static int l_sigaddset(uint64_t *set, int n) {
    set[0] |= 1ull << (n - 1);
    return 0;
}

static int l_sigmask(int what, uint64_t *set, uint64_t *old) {
    sigset_t s = (sigset_t)set[0], o;
    if (what != 0 && what != 2) die("pthread_sigmask with an unknown number");
    int e = pthread_sigmask(what ? SIG_SETMASK : SIG_BLOCK, &s, &o);
    if (old) {
        memset(old, 0, 128);
        old[0] = o;
    }
    return e;
}

static int l_sigtimedwait(uint64_t *set, void *info, struct timespec *t) {
    sigset_t s = (sigset_t)set[0], waiting;
    int n = 0;
    if (t->tv_sec || t->tv_nsec) die("sigtimedwait that waits");
    sigpending(&waiting);
    if (!(waiting & s)) {
        errno = EAGAIN;
        return -1;
    }
    sigwait(&s, &n);
    return n;
}

// Other programs. The structs are large on Linux, so all of their bytes are written here.

static int l_attr_init(void *a) {
    memset(a, 0xaa, 336);
    return posix_spawnattr_init(a);
}

static int l_actions_init(void *a) {
    memset(a, 0xaa, 80);
    return posix_spawn_file_actions_init(a);
}

// Programs for Linux run with this one, too.
static int l_spawnp(pid_t *id, const char *path, const posix_spawn_file_actions_t *files,
                    const posix_spawnattr_t *how, char **given, char **env) {
    char start[4] = {0};
    int file = open(path, O_RDONLY | O_CLOEXEC), n = 0;
    if (file >= 0) {
        read(file, start, 4);
        close(file);
    }
    if (memcmp(start, "\177ELF", 4)) return to_linux(posix_spawnp(id, path, files, how, given, env));
    while (given[n]) n++;
    char **all = calloc(n + 2, sizeof *all);
    all[0] = (char *)loader;
    memcpy(all + 1, given, n * sizeof *all);
    all[1] = (char *)path;
    n = to_linux(posix_spawn(id, loader, files, how, all, env));
    free(all);
    return n;
}

// Sockets.

static uint16_t family_to(int f) { return f == AF_INET6 ? 10 : f; }
static int family_from(int f) { return f == 10 ? AF_INET6 : f; }

static struct sockaddr *address(const void *from, socklen_t n, struct sockaddr_storage *room) {
    memcpy(room, from, n);
    room->ss_family = family_from(*(const uint16_t *)from);
    room->ss_len = n;
    return (struct sockaddr *)room;
}

// `send` has no flag for this here. That it is used on Linux is checked in `l_send`.
static void calm(int s) {
    int yes = 1;
    hide(s);
    setsockopt(s, SOL_SOCKET, SO_NOSIGPIPE, &yes, 4);
}

static int l_socket(int family, int kind, int protocol) {
    if (kind != (1 | 0x80000)) die("socket with an unknown kind");
    int s = socket(family_from(family), SOCK_STREAM, protocol);
    if (s >= 0) calm(s);
    return s;
}

static int l_socketpair(int family, int kind, int protocol, int *out) {
    if (family != 1 || kind != (1 | 0x80000)) die("socketpair with an unknown kind");
    if (socketpair(AF_UNIX, SOCK_STREAM, protocol, out)) return -1;
    calm(out[0]);
    calm(out[1]);
    return 0;
}

static int l_connect(int s, const void *to, socklen_t n) {
    struct sockaddr_storage room;
    return connect(s, address(to, n, &room), n);
}

static int l_bind(int s, const void *to, socklen_t n) {
    struct sockaddr_storage room;
    return bind(s, address(to, n, &room), n);
}

static int l_accept4(int s, void *from, void *len, int how) {
    if (from || len || how != 0x80000) die("accept4 with unknown arguments");
    int new = accept(s, 0, 0);
    if (new >= 0) {
        calm(new);
        // Unlike here, it does not take after the socket that listens.
        fcntl(new, F_SETFL, 0);
    }
    return new;
}

static int l_getsockname(int s, void *out, socklen_t *len) {
    int e = getsockname(s, out, len);
    if (!e) *(uint16_t *)out = family_to(((struct sockaddr *)out)->sa_family);
    return e;
}

static int l_setsockopt(int s, int level, int name, const void *value, socklen_t n) {
    if (level == 1 && name == 2) return setsockopt(s, SOL_SOCKET, SO_REUSEADDR, value, n);
    if (level == 6 && name == 1) return setsockopt(s, IPPROTO_TCP, 1, value, n);
    die("setsockopt with an unknown number");
    return -1;
}

static int l_getsockopt(int s, int level, int name, int *value, socklen_t *n) {
    if (level != 1 || name != 4) die("getsockopt with an unknown number");
    int e = getsockopt(s, SOL_SOCKET, SO_ERROR, value, n);
    if (!e) *value = to_linux(*value);
    return e;
}

static int l_getpeername(int s, void *out, socklen_t *len) {
    int e = getpeername(s, out, len);
    if (!e) *(uint16_t *)out = family_to(((struct sockaddr *)out)->sa_family);
    return e;
}

// Events. An `eventfd` is the end of a pipe here, whose other end has the number after it.

static int l_epoll_create1(int how) {
    if (how != 0x80000) die("epoll_create1 with an unknown flag");
    int q = kqueue();
    hide(q);
    return q;
}

static int own_event[2];

static int l_eventfd(unsigned start, int how) {
    if (start || how != 0x80800) die("eventfd with unknown arguments");
    if (pipe(own_event)) return -1;
    hide(own_event[0]);
    hide(own_event[1]);
    fcntl(own_event[0], F_SETFL, O_NONBLOCK);
    fcntl(own_event[1], F_SETFL, O_NONBLOCK);
    return own_event[1];
}

#ifdef __aarch64__
struct event { uint32_t what; uint64_t who; };
#else
struct __attribute__((packed)) event { uint32_t what; uint64_t who; };
#endif

static int l_epoll_ctl(int q, int what, int file, struct event *e) {
    struct kevent both[2];
    if (what != 1 || !(e->what & 0x80000000u) || e->what & ~0x80002005u & ~0x18u)
        die("epoll_ctl with unknown arguments");
    if (file == own_event[1]) file = own_event[0];
    EV_SET(&both[0], file, EVFILT_READ, EV_ADD | EV_CLEAR, 0, 0, (void *)e->who);
    EV_SET(&both[1], file, EVFILT_WRITE, EV_ADD | EV_CLEAR, 0, 0, (void *)e->who);
    return kevent(q, both, e->what & 4 ? 2 : 1, 0, 0, 0);
}

static int l_epoll_wait(int q, struct event *out, int most, int ms) {
    struct kevent all[64];
    struct timespec t = {ms / 1000, ms % 1000 * 1000000};
    int n = kevent(q, 0, 0, all, most < 64 ? most : 64, ms < 0 ? 0 : &t);
    for (int i = 0; i < n; i++) {
        int reads = all[i].filter == EVFILT_READ;
        out[i].who = (uint64_t)all[i].udata;
        out[i].what = (reads ? 1 : 4) | (all[i].flags & EV_EOF ? reads ? 0x2000 : 0x10 : 0);
    }
    return n;
}

static ssize_t l_send(int s, const void *from, size_t n, int how) {
    if (how != 0x4000) die("send with an unknown flag");
    return write(s, from, n);
}

struct info {
    int flags, family, kind, protocol;
    uint32_t len;
    uint8_t *at;
    char *name;
    struct info *next;
};

static int l_getaddrinfo(const char *host, const char *port, const struct info *how, struct info **out) {
    struct addrinfo h = {0}, *found, *a;
    if (how->flags != 0x400 || how->kind != 1) die("getaddrinfo with an unknown flag");
    h.ai_flags = AI_NUMERICSERV;
    h.ai_family = family_from(how->family);
    h.ai_socktype = SOCK_STREAM;
    int e = getaddrinfo(host, port, &h, &found);
    if (e) return -e;
    for (a = found; a; a = a->ai_next) {
        struct info *i = calloc(1, sizeof *i + a->ai_addrlen);
        i->family = family_to(a->ai_family);
        i->kind = 1;
        i->protocol = a->ai_protocol;
        i->len = a->ai_addrlen;
        i->at = (uint8_t *)(i + 1);
        memcpy(i->at, a->ai_addr, i->len);
        *(uint16_t *)i->at = i->family;
        *out = i;
        out = &i->next;
    }
    *out = 0;
    freeaddrinfo(found);
    return 0;
}

static void l_freeaddrinfo(struct info *i) {
    while (i) {
        struct info *next = i->next;
        free(i);
        i = next;
    }
}

static const char *l_gai_strerror(int n) { return gai_strerror(-n); }

// OpenSSL.

static uint8_t *c_sha256(const uint8_t *data, size_t n, uint8_t *out) { return CC_SHA256(data, n, out); }
static const void *c_digest(void) { return "sha256"; }

static uint8_t *c_hmac(const void *kind, const void *key, int n, const uint8_t *data, size_t len,
                       uint8_t *out, unsigned *out_len) {
    if (strcmp(kind, "sha256") || out_len) die("HMAC with unknown arguments");
    CCHmac(kCCHmacAlgSHA256, key, n, data, len, out);
    return out;
}

static int c_pbkdf2(const char *key, int n, const uint8_t *salt, int len, int rounds, const void *kind,
                    int out_len, uint8_t *out) {
    if (strcmp(kind, "sha256")) die("PKCS5_PBKDF2_HMAC with an unknown method");
    if (rounds < 1) return 0;
    return !CCKeyDerivationPBKDF(kCCPBKDF2, key, n, salt, len, kCCPRFHmacAlgSHA256, rounds, out, out_len);
}

static void *l_dlopen(const char *name, int how) {
    if (how != 2) die("dlopen with an unknown flag");
    // As if only the older version were there.
    return strcmp(name, "libcrypto.so.1.1") ? 0 : (void *)1;
}

static void *l_dlsym(void *library, const char *name) {
    if (!strcmp(name, "SHA256")) return c_sha256;
    if (!strcmp(name, "EVP_sha256")) return c_digest;
    if (!strcmp(name, "HMAC")) return c_hmac;
    if (!strcmp(name, "PKCS5_PBKDF2_HMAC")) return c_pbkdf2;
    return 0;
}

#define SAME(name) {#name, name}
static const struct { const char *name; void *at; } names[] = {
    // What is the same on both.
    SAME(_exit), SAME(access), SAME(atoi), SAME(close), SAME(closedir), SAME(creat), SAME(dup2),
    SAME(exit), SAME(fmax), SAME(fmin), SAME(fmod), SAME(fork), SAME(free), SAME(getenv), SAME(kill),
    SAME(listen), SAME(malloc), SAME(memcmp), SAME(memmem), SAME(memmove), SAME(memset), SAME(mkdir),
    SAME(poll), SAME(mprotect), SAME(pthread_detach), SAME(pthread_mutex_destroy), SAME(read), SAME(realloc), SAME(realpath), SAME(rename), SAME(rmdir), SAME(round),
    SAME(signal), SAME(strlen), SAME(strtod), SAME(unlink), SAME(usleep), SAME(waitpid), SAME(write),
    SAME(pthread_attr_destroy), SAME(pthread_attr_init), SAME(pthread_attr_setstacksize),
    SAME(pthread_cond_broadcast), SAME(pthread_cond_destroy), SAME(pthread_cond_signal),
    SAME(pthread_cond_wait), SAME(pthread_create), SAME(pthread_join), SAME(pthread_mutex_init),
    SAME(pthread_mutex_lock), SAME(pthread_mutex_trylock), SAME(pthread_mutex_unlock),
    SAME(posix_spawn_file_actions_addchdir_np), SAME(posix_spawn_file_actions_adddup2),
    SAME(posix_spawn_file_actions_destroy), SAME(posix_spawnattr_destroy),
    // What is not.
    {"__errno_location", l_errno}, {"accept4", l_accept4}, {"bind", l_bind},
    {"clock_gettime", l_clock_gettime}, {"connect", l_connect}, {"dlopen", l_dlopen},
    {"dlsym", l_dlsym}, {"fcntl", l_fcntl}, {"epoll_create1", l_epoll_create1},
    {"epoll_ctl", l_epoll_ctl}, {"epoll_wait", l_epoll_wait}, {"eventfd", l_eventfd},
    {"getpeername", l_getpeername}, {"getsockopt", l_getsockopt}, {"madvise", l_madvise},
    {"freeaddrinfo", l_freeaddrinfo},
    {"gai_strerror", l_gai_strerror}, {"getaddrinfo", l_getaddrinfo}, {"getrandom", l_getrandom},
    {"getsockname", l_getsockname}, {"mmap", l_mmap}, {"open", l_open}, {"opendir", opendir},
    {"pipe2", l_pipe2}, {"posix_spawn_file_actions_init", l_actions_init},
    {"posix_spawnattr_init", l_attr_init}, {"posix_spawnp", l_spawnp}, {"pthread_cond_init", l_cond_init},
    {"pthread_cond_timedwait", l_cond_timedwait}, {"pthread_condattr_destroy", l_condattr_destroy},
    {"pthread_condattr_init", l_condattr_init}, {"pthread_condattr_setclock", l_condattr_setclock},
    {"pthread_getspecific", l_getspecific}, {"pthread_key_create", l_key_create},
    {"pthread_setspecific", l_setspecific}, {"pthread_sigmask", l_sigmask}, {"readdir", l_readdir},
    {"readlink", l_readlink}, {"send", l_send}, {"setsockopt", l_setsockopt},
    {"sigaddset", l_sigaddset}, {"sigemptyset", l_sigemptyset}, {"sigtimedwait", l_sigtimedwait},
    {"socket", l_socket}, {"socketpair", l_socketpair}, {"statx", l_statx},
    {"strerror", l_strerror}, {"sysconf", l_sysconf},
};
static const int count = sizeof names / sizeof *names;

struct head { uint8_t id[16]; uint16_t type, machine; uint32_t version; uint64_t entry, parts, sections;
              uint32_t flags; uint16_t size, part_size, part_count; };
struct part { uint32_t kind, flags; uint64_t offset, at, physical, in_file, size, align; };
struct symbol { uint32_t name; uint8_t info, other; uint16_t section; uint64_t value, size; };
struct reloc { uint64_t at, info; int64_t more; };

int main(int argc, char **argv, char **env) {
    if (argc < 2) {
        for (int i = 0; i < count; i++) printf("void %s(void) {}\n", names[i].name);
        return 0;
    }
    loader = realpath(argv[0], 0);
    program = argv[1];
    int file = open(program, O_RDONLY | O_CLOEXEC);
    struct stat s;
    if (file < 0 || fstat(file, &s)) die("cannot open the program");
    uint8_t *all = mmap(0, s.st_size, PROT_READ, MAP_PRIVATE, file, 0);
    close(file);
    struct head *h = (void *)all;
#ifdef __aarch64__
    const uint64_t direct = 257, table = 1025, jump = 1026, relative = 1027, machine = 183;
#else
    const uint64_t direct = 1, table = 6, jump = 7, relative = 8, machine = 62;
#endif
    if (memcmp(all, "\177ELF\2\1", 6) || h->type != 3 || h->machine != machine) die("wrong kind of file");
    struct part *parts = (void *)(all + h->parts);
    uint64_t end = 0, dynamic = 0;
    for (int i = 0; i < h->part_count; i++) {
        if (parts[i].kind == 1 && parts[i].at + parts[i].size > end) end = parts[i].at + parts[i].size;
        if (parts[i].kind == 2) dynamic = parts[i].at;
    }
    uint8_t *base = mmap(0, end, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (base == MAP_FAILED) die("no memory for the program");
    for (int i = 0; i < h->part_count; i++)
        if (parts[i].kind == 1) memcpy(base + parts[i].at, all + parts[i].offset, parts[i].in_file);
    uint64_t *d = (void *)(base + dynamic), found[40] = {0};
    for (; d[0]; d += 2)
        if (d[0] < 40) found[d[0]] = d[1];
    struct symbol *symbols = (void *)(base + found[6]);
    const char *strings = (void *)(base + found[5]);
    // First DT_RELA with DT_RELASZ, then DT_JMPREL with DT_PLTRELSZ.
    for (int t = 0; t < 2; t++) {
        struct reloc *r = (void *)(base + found[t ? 23 : 7]);
        struct reloc *stop = (void *)((uint8_t *)r + found[t ? 2 : 8]);
        for (; r < stop; r++) {
            uint64_t kind = r->info & 0xffffffff, *to = (void *)(base + r->at);
            struct symbol *y = &symbols[r->info >> 32];
            if (kind == relative) {
                *to = (uint64_t)base + r->more;
                continue;
            }
            if (kind != direct && kind != table && kind != jump) die("an unknown relocation");
            const char *name = strings + y->name;
            void *at = y->section ? base + y->value : 0;
            for (int i = 0; !at && i < count; i++)
                if (!strcmp(names[i].name, name)) at = names[i].at;
            if (!at) {
                fprintf(stderr, "linux.c: %s is missing\n", name);
                _exit(99);
            }
            *to = (uint64_t)at + r->more;
        }
    }
    for (int i = 0; i < h->part_count; i++) {
        struct part *p = &parts[i];
        if (p->kind != 1 || p->flags & 2) continue;
        uint64_t from = p->at & ~0x3fffull, to = (p->at + p->size + 0x3fff) & ~0x3fffull;
        if (p->flags & 1) sys_icache_invalidate(base + from, to - from);
        if (mprotect(base + from, to - from, p->flags & 1 ? PROT_READ | PROT_EXEC : PROT_READ))
            die("cannot protect the program");
    }
    int (*start)(int, char **, char **) = (void *)(base + h->entry);
    exit(start(argc - 1, argv + 1, env));
}
