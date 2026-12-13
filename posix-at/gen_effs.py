#!/usr/bin/env python3
# Writes effs/*.c and effs/*.js from the table below. Every C file carries
# the shared helpers behind an include guard (the compiler pastes each
# foreign file once into one unit), so any subset of the effects builds.
# The JS twins all fail with ENOSYS (kind 6): Node has no *at() calls, so
# path-safe extraction cannot be done there (D7).
import os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "effs")
os.makedirs(D, exist_ok=True)

COMMON = r'''
#ifndef PX_COMMON
#define PX_COMMON
#include <dirent.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/time.h>
#include <sys/resource.h>
#include <pwd.h>
#include <grp.h>
#include <fcntl.h>
#include <unistd.h>
#include <errno.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
#ifdef __APPLE__
#include <sys/types.h>
#else
#include <sys/sysmacros.h>
#endif

// A String whose characters are bytes (each below 256), as a C string; NULL
// if a character is past 255 or the string holds a NUL (no such name).
static char* px_bytes(Env e, Term s, u64* len) {
  u64   cap = 64, n = 0, bad = 0;
  char* buf = io_mem(malloc(cap));
  Term  root = 0, fb[2];
  for (;; root = s) {
    while (term_aux(s) == CID(SCon) && (root || term_triv(s) || !term_rfc(s)
      || (a32_load(a32_at(e.mem, term_loc(s))) & RFC_CNT) == 1)) {
      if (root) {
        COPY(fb, e.mem + term_peek(e.mem, s), 2);
      } else {
        spare_free(e, cls_fit(2), ctr_take(e, s, 2, fb));
      }
      if (n + 5 > cap) {
        cap *= 2;
        buf = io_mem(realloc(buf, cap));
      }
      bad |= fb[0] > 255 || fb[0] == 0;
      buf[n++] = (char)fb[0];
      s = fb[1];
    }
    if (root || term_aux(s) != CID(SCon)) {
      break;
    }
  }
  term_sink(e, root);
  buf[n] = 0;
  *len = n;
  if (bad) {
    free(buf);
    return NULL;
  }
  return buf;
}

// n bytes as a String of byte characters
static Term px_str(Env e, const char* p, u64 n) {
  Term  s;
  Term* hole = &s;
  for (u64 i = 0; i < n; i += 1) {
    u64  l = heap_alloc(e, 1);
    Term t = term_ctr(CID(SCon), l);
    e.mem[l] = (uint8_t)p[i];
    *hole = hole == &s ? t : io_seal(e, t, CID(SCon));
    hole = &e.mem[l + 1];
  }
  *hole = term_pak(CID(SNil), 0);
  return s;
}

// errno as the small error enum: 1 no entry, 2 exists, 3 not a real
// directory (not a directory, or a symlink met with O_NOFOLLOW), 4 not
// empty, 5 is a directory, 6 other
static u32 px_kind(int err) {
  switch (err) {
    case 0: return 0;
    case ENOENT: return 1;
    case EEXIST: return 2;
    case ENOTDIR: case ELOOP: case EMLINK:
#ifdef EFTYPE
    case EFTYPE:
#endif
      return 3;
    case ENOTEMPTY: return 4;
    case EISDIR: return 5;
    default: return 6;
  }
}

#define PX_ERR(x) ((u32)((x) != 0 ? (x) : EIO))
#define PX_DIR(d) ((u32)(d) == 4294967295u ? AT_FDCWD : (int)(u32)(d))
#define PX_PAIR(k, v) io_tup(e, (Term)(u32)(k), (Term)(u32)(v))
#define PX_ARR(a, at) ((uint8_t*)blk_ptr(e.mem, blk_loc(e.mem, a), 0) + (at))

// open files: the soft limit raised to the hard one (deep trees hold a
// descriptor per level)
static int px_nofile = 0;
static void px_limit(void) {
  if (px_nofile) return;
  px_nofile = 1;
  struct rlimit r;
  if (getrlimit(RLIMIT_NOFILE, &r) == 0 && r.rlim_cur < r.rlim_max) {
    rlim_t want = r.rlim_max;
#ifdef OPEN_MAX
    if (want > OPEN_MAX) want = OPEN_MAX;
#endif
    r.rlim_cur = want;
    setrlimit(RLIMIT_NOFILE, &r);
  }
}
#endif
'''

# name: (bend signature comment, C body). f[] are the def's parameters.
E = {}
E["open"] = r'''
  px_limit();
  u64 n = 0;
  char* name = px_bytes(e, f[1], &n);
  u32 fl = (u32)f[2];
  int o = (fl & 2) ? O_WRONLY : O_RDONLY;
  if (fl & 4) o |= O_CREAT;
  if (fl & 8) o |= O_EXCL;
  if (fl & 16) o |= O_NOFOLLOW;
  if (fl & 32) o |= O_DIRECTORY;
  if (fl & 64) o |= O_NONBLOCK;
  if (fl & 128) o |= O_TRUNC;
  o |= O_CLOEXEC;
  if (name == NULL) return PX_PAIR(6, EINVAL);
  int fd;
  do { errno = 0; fd = openat(PX_DIR(f[0]), name, o, (mode_t)(u32)f[3]); } while (fd < 0 && errno == EINTR);
  int err = errno;
  free(name);
  if (fd < 0) return PX_PAIR(px_kind(PX_ERR(err)), PX_ERR(err));
  if (fl & 64) fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) & ~O_NONBLOCK);
  return PX_PAIR(0, fd);
'''
E["stat"] = r'''
  u64 n = 0;
  char* name = px_bytes(e, f[1], &n);
  Term nil = term_pak(CID(Nil), 0);
  if (name == NULL) return io_tup(e, (Term)(u32)6, io_tup(e, (Term)(u32)EINVAL, nil));
  struct stat st;
  int r;
  errno = 0;
  if (n == 0) r = fstat(PX_DIR(f[0]), &st);
  else r = fstatat(PX_DIR(f[0]), name, &st, (u32)f[2] ? 0 : AT_SYMLINK_NOFOLLOW);
  int err = errno;
  free(name);
  if (r != 0) return io_tup(e, (Term)(u32)px_kind(PX_ERR(err)), io_tup(e, (Term)(u32)PX_ERR(err), nil));
  u32 wd[16];
  u32 t = S_ISREG(st.st_mode) ? 1 : S_ISDIR(st.st_mode) ? 2 : S_ISLNK(st.st_mode) ? 3
    : S_ISFIFO(st.st_mode) ? 4 : S_ISCHR(st.st_mode) ? 5 : S_ISBLK(st.st_mode) ? 6 : 7;
  uint64_t sz = (uint64_t)st.st_size;
#ifdef __APPLE__
  int64_t ms = (int64_t)st.st_mtimespec.tv_sec; long mn = st.st_mtimespec.tv_nsec;
#else
  int64_t ms = (int64_t)st.st_mtim.tv_sec; long mn = st.st_mtim.tv_nsec;
#endif
  uint64_t dv = (uint64_t)st.st_dev, in = (uint64_t)st.st_ino;
  wd[0] = t; wd[1] = (u32)(st.st_mode & 07777); wd[2] = (u32)st.st_uid; wd[3] = (u32)st.st_gid;
  wd[4] = (u32)(sz >> 32); wd[5] = (u32)sz; wd[6] = (u32)((uint64_t)ms >> 32); wd[7] = (u32)(uint64_t)ms;
  wd[8] = (u32)mn; wd[9] = (u32)(dv >> 32); wd[10] = (u32)dv; wd[11] = (u32)(in >> 32); wd[12] = (u32)in;
  wd[13] = (u32)st.st_nlink; wd[14] = (u32)major(st.st_rdev); wd[15] = (u32)minor(st.st_rdev);
  Term xs = nil;
  for (int i = 15; i >= 0; i -= 1) xs = io_node(e, CID(Con), (Term)wd[i], xs);
  return io_tup(e, (Term)0, io_tup(e, (Term)0, xs));
'''
E["readdir"] = r'''
  int fd = dup((int)(u32)f[0]);
  if (fd < 0) return io_tup(e, (Term)(u32)PX_ERR(errno), term_pak(CID(Nil), 0));
  DIR* d = fdopendir(fd);
  if (d == NULL) { int err = errno; close(fd); return io_tup(e, (Term)(u32)PX_ERR(err), term_pak(CID(Nil), 0)); }
  rewinddir(d);
  Term xs = term_pak(CID(Nil), 0);
  struct dirent* de;
  errno = 0;
  while ((de = readdir(d)) != NULL) {
    const char* s = de->d_name;
    if (s[0] == '.' && (s[1] == 0 || (s[1] == '.' && s[2] == 0))) continue;
    xs = io_node(e, CID(Con), px_str(e, s, strlen(s)), xs);
    errno = 0;
  }
  int err = errno;
  closedir(d);
  return io_tup(e, (Term)(u32)err, xs);
'''
E["readlink"] = r'''
  u64 n = 0;
  char* name = px_bytes(e, f[1], &n);
  if (name == NULL) return io_tup(e, (Term)(u32)EINVAL, px_str(e, "", 0));
  size_t cap = 256;
  for (;;) {
    char* buf = io_mem(malloc(cap));
    errno = 0;
    ssize_t r = readlinkat(PX_DIR(f[0]), name, buf, cap);
    if (r < 0) { int err = errno; free(buf); free(name); return io_tup(e, (Term)(u32)PX_ERR(err), px_str(e, "", 0)); }
    if ((size_t)r < cap) { Term s = px_str(e, buf, (u64)r); free(buf); free(name); return io_tup(e, (Term)0, s); }
    free(buf);
    cap *= 2;
  }
'''
E["pread"] = r'''
  int fd = (int)(u32)f[0];
  uint64_t off = ((uint64_t)(u32)f[1] << 32) | (uint64_t)(u32)f[2];
  Term arr = f[3];
  uint64_t start = (uint64_t)(u32)f[4], count = (uint64_t)(u32)f[5];
  uint8_t* dst = PX_ARR(arr, start);
  uint64_t done = 0;
  while (done < count) {
    ssize_t got = pread(fd, dst + done, count - done, (off_t)(off + done));
    if (got < 0 && errno == EINTR) continue;
    if (got < 0) return io_tup(e, arr, PX_PAIR(PX_ERR(errno), done));
    if (got == 0) break;
    done += (uint64_t)got;
  }
  return io_tup(e, arr, PX_PAIR(0, done));
'''
E["write"] = r'''
  int fd = (int)(u32)f[0];
  Term arr = f[1];
  uint64_t start = (uint64_t)(u32)f[2], count = (uint64_t)(u32)f[3];
  const uint8_t* src = PX_ARR(arr, start);
  uint64_t at = 0;
  while (at < count) {
    ssize_t w = write(fd, src + at, count - at);
    if (w < 0 && errno == EINTR) continue;
    if (w <= 0) return io_tup(e, arr, (Term)(u32)PX_ERR(errno));
    at += (uint64_t)w;
  }
  return io_tup(e, arr, (Term)0);
'''
E["close"] = r'''
  errno = 0;
  int r = close((int)(u32)f[0]);
  return (Term)(u32)(r == 0 ? 0 : PX_ERR(errno));
'''
def named(call):
  return r'''
  u64 n = 0;
  char* name = px_bytes(e, f[1], &n);
  if (name == NULL) return PX_PAIR(6, EINVAL);
  errno = 0;
  int r = %s;
  int err = errno;
  free(name);
  if (r != 0) return PX_PAIR(px_kind(PX_ERR(err)), PX_ERR(err));
  return PX_PAIR(0, 0);
''' % call
E["mkdir"] = named("mkdirat(PX_DIR(f[0]), name, (mode_t)(u32)f[2])")
E["unlink"] = named("unlinkat(PX_DIR(f[0]), name, (u32)f[2] ? AT_REMOVEDIR : 0)")
E["mknod"] = named("(u32)f[2] == 4 ? mkfifoat(PX_DIR(f[0]), name, (mode_t)(u32)f[3]) : mknodat(PX_DIR(f[0]), name, ((u32)f[2] == 5 ? S_IFCHR : S_IFBLK) | (mode_t)(u32)f[3], makedev((u32)f[4], (u32)f[5]))")
E["symlink"] = r'''
  u64 n = 0, m = 0;
  char* target = px_bytes(e, f[0], &m);
  char* name = px_bytes(e, f[2], &n);
  if (name == NULL || target == NULL) { free(name); free(target); return PX_PAIR(6, EINVAL); }
  errno = 0;
  int r = symlinkat(target, PX_DIR(f[1]), name);
  int err = errno;
  free(name); free(target);
  if (r != 0) return PX_PAIR(px_kind(PX_ERR(err)), PX_ERR(err));
  return PX_PAIR(0, 0);
'''
E["link"] = r'''
  u64 n = 0, m = 0;
  char* from = px_bytes(e, f[1], &m);
  char* name = px_bytes(e, f[3], &n);
  if (name == NULL || from == NULL) { free(name); free(from); return PX_PAIR(6, EINVAL); }
  errno = 0;
  int r = linkat(PX_DIR(f[0]), from, PX_DIR(f[2]), name, 0);
  int err = errno;
  free(name); free(from);
  if (r != 0) return PX_PAIR(px_kind(PX_ERR(err)), PX_ERR(err));
  return PX_PAIR(0, 0);
'''
E["fmeta"] = r'''
  int fd = (int)(u32)f[0];
  int err = 0;
  if ((u32)f[1] && fchown(fd, (uid_t)(u32)f[2], (gid_t)(u32)f[3]) != 0 && !err) err = PX_ERR(errno);
  if (fchmod(fd, (mode_t)(u32)f[4]) != 0 && !err) err = PX_ERR(errno);
  struct timespec ts[2];
  ts[0].tv_sec = 0; ts[0].tv_nsec = UTIME_OMIT;
  ts[1].tv_sec = (time_t)(int64_t)(((uint64_t)(u32)f[5] << 32) | (uint64_t)(u32)f[6]);
  ts[1].tv_nsec = (long)(u32)f[7];
  if (futimens(fd, ts) != 0 && !err) err = PX_ERR(errno);
  return (Term)(u32)err;
'''
E["lmeta"] = r'''
  u64 n = 0;
  char* name = px_bytes(e, f[1], &n);
  if (name == NULL) return (Term)(u32)EINVAL;
  int d = PX_DIR(f[0]);
  int err = 0;
  if ((u32)f[2] && fchownat(d, name, (uid_t)(u32)f[3], (gid_t)(u32)f[4], AT_SYMLINK_NOFOLLOW) != 0 && !err) err = PX_ERR(errno);
  if ((u32)f[5] && fchmodat(d, name, (mode_t)(u32)f[6], AT_SYMLINK_NOFOLLOW) != 0 && errno != ENOTSUP && errno != EOPNOTSUPP && !err) err = PX_ERR(errno);
  struct timespec ts[2];
  ts[0].tv_sec = 0; ts[0].tv_nsec = UTIME_OMIT;
  ts[1].tv_sec = (time_t)(int64_t)(((uint64_t)(u32)f[7] << 32) | (uint64_t)(u32)f[8]);
  ts[1].tv_nsec = (long)(u32)f[9];
  if (utimensat(d, name, ts, AT_SYMLINK_NOFOLLOW) != 0 && !err) err = PX_ERR(errno);
  free(name);
  return (Term)(u32)err;
'''
E["who"] = r'''
  mode_t m = umask(022);
  umask(m);
  return io_tup(e, (Term)(u32)geteuid(), io_tup(e, (Term)(u32)getegid(), (Term)(u32)m));
'''
E["uname"] = r'''
  struct passwd pw, *p = NULL;
  size_t cap = 16384;
  char* buf = io_mem(malloc(cap));
  while (getpwuid_r((uid_t)(u32)f[0], &pw, buf, cap, &p) == ERANGE && cap < (1u << 20)) {
    cap *= 2;
    buf = io_mem(realloc(buf, cap));
  }
  Term r = p == NULL || p->pw_name == NULL ? px_str(e, "", 0) : px_str(e, p->pw_name, strlen(p->pw_name));
  free(buf);
  return r;
'''
E["gname"] = r'''
  struct group gr, *g = NULL;
  size_t cap = 16384;
  char* buf = io_mem(malloc(cap));
  while (getgrgid_r((gid_t)(u32)f[0], &gr, buf, cap, &g) == ERANGE && cap < (1u << 20)) {
    cap *= 2;
    buf = io_mem(realloc(buf, cap));
  }
  Term r = g == NULL || g->gr_name == NULL ? px_str(e, "", 0) : px_str(e, g->gr_name, strlen(g->gr_name));
  free(buf);
  return r;
'''
E["uid"] = r'''
  u64 n = 0;
  char* name = px_bytes(e, f[0], &n);
  struct passwd pw, *p = NULL;
  size_t cap = 16384;
  char* buf = io_mem(malloc(cap));
  while (name != NULL && n != 0 && getpwnam_r(name, &pw, buf, cap, &p) == ERANGE && cap < (1u << 20)) {
    cap *= 2;
    buf = io_mem(realloc(buf, cap));
  }
  u32 id = p == NULL ? 0 : (u32)p->pw_uid;
  free(buf);
  free(name);
  return p == NULL ? PX_PAIR(0, 0) : PX_PAIR(1, id);
'''
E["gid"] = r'''
  u64 n = 0;
  char* name = px_bytes(e, f[0], &n);
  struct group gr, *g = NULL;
  size_t cap = 16384;
  char* buf = io_mem(malloc(cap));
  while (name != NULL && n != 0 && getgrnam_r(name, &gr, buf, cap, &g) == ERANGE && cap < (1u << 20)) {
    cap *= 2;
    buf = io_mem(realloc(buf, cap));
  }
  u32 id = g == NULL ? 0 : (u32)g->gr_gid;
  free(buf);
  free(name);
  return g == NULL ? PX_PAIR(0, 0) : PX_PAIR(1, id);
'''
E["strerror"] = r'''
  const char* s = strerror((int)(u32)f[0]);
  return px_str(e, s, strlen(s));
'''
E["ltime"] = r'''
  int64_t t = (int64_t)(((uint64_t)(u32)f[0] << 32) | (uint64_t)(u32)f[1]);
  time_t tt = (time_t)t;
  struct tm tm;
  u32 wd[8] = {0};
  if (localtime_r(&tt, &tm) != NULL) {
    wd[0] = 1; wd[1] = (u32)(tm.tm_year + 1900); wd[2] = (u32)tm.tm_mon; wd[3] = (u32)tm.tm_mday;
    wd[4] = (u32)tm.tm_hour; wd[5] = (u32)tm.tm_min;
  }
  uint64_t now = (uint64_t)(int64_t)time(NULL);
  wd[6] = (u32)(now >> 32); wd[7] = (u32)now;
  Term xs = term_pak(CID(Nil), 0);
  for (int i = 7; i >= 0; i -= 1) xs = io_node(e, CID(Con), (Term)wd[i], xs);
  return xs;
'''
# JS: what each answers on failure (ENOSYS = 78 on macOS, 38 on Linux: 38 used)
JS = {
  "open": "io_tup(6, 38)", "stat": "io_tup(6, io_tup(38, {$: CID(Nil)}))",
  "readdir": "io_tup(38, {$: CID(Nil)})", "readlink": "io_tup(38, str(''))",
  "pread": "io_tup(a3, io_tup(38, 0))", "write": "io_tup(a1, 38)", "close": "38",
  "mkdir": "io_tup(6, 38)", "unlink": "io_tup(6, 38)", "mknod": "io_tup(6, 38)",
  "symlink": "io_tup(6, 38)", "link": "io_tup(6, 38)", "fmeta": "38", "lmeta": "38",
  "who": "io_tup(1, io_tup(1, 18))", "uname": "str('')", "gname": "str('')",
  "uid": "io_tup(0, 0)", "gid": "io_tup(0, 0)", "strerror": "str('not supported in JavaScript')",
  "ltime": "(() => { const t = new Date(Number(BigInt.asIntN(64, (BigInt(a0 >>> 0) << 32n) | BigInt(a1 >>> 0))) * 1000); const n = Math.floor(Date.now() / 1000); const w = [1, t.getFullYear() >>> 0, t.getMonth(), t.getDate(), t.getHours(), t.getMinutes(), Math.floor(n / 4294967296) >>> 0, n >>> 0]; let xs = {$: CID(Nil)}; for (let i = 7; i >= 0; i--) xs = {$: CID(Con), 0: w[i], 1: xs}; return xs; })()",
}
for k, body in E.items():
  with open(os.path.join(D, "px_%s.c" % k), "w") as fh:
    fh.write("// posix-at: %s (generated by ../gen_effs.py; edit there)\n" % k)
    fh.write(COMMON)
    fh.write("\nTerm px_%s_run(Env e, Term* f, IoWork* w) {%s}\n" % (k, body))
    fh.write("\nstatic void __attribute__((constructor)) px_%s_use(void) {\n  io_eff(CID(%s_raw), px_%s_run);\n}\n" % (k, k, k))
  with open(os.path.join(D, "px_%s.js" % k), "w") as fh:
    fh.write("// posix-at: %s's JavaScript twin (untested)\n" % k if k == "ltime" else "// posix-at: %s has no JavaScript twin (no *at() calls in Node): it fails\n" % k)
    fh.write("function px_%s(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9) {\n" % k)
    fh.write("  const str = (s) => { let t = {$: CID(SNil)}; for (let i = s.length - 1; i >= 0; i--) t = {$: CID(SCon), 0: s.charCodeAt(i), 1: t}; return t; };\n")
    fh.write("  return %s;\n}\n\nio_eff(CID(%s_raw), px_%s);\n" % (JS[k], k, k))
print("wrote", len(E), "effects")
