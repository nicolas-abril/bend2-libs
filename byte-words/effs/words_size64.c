#include <sys/stat.h>

// A file's byte count as two 32-bit words (hi, lo), worth hi * 2^32 + lo,
// read with fstat, so sizes past 4 GiB come back whole (File.size answers a
// U32 and fails past 4 GiB). Fails only if the file cannot be opened or
// fstat fails.
Term words_size64_run(Env e, Term* f, IoWork* w) {
  uint64_t path_n = 0;
  char* path = io_cstr(e, f[0], &path_n);
  int fd = io_nul(path, path_n) ? -1 : open(path, O_RDONLY);
  if (fd < 0) {
    int err = errno != 0 ? errno : ENOENT;
    free(path);
    return io_fail(e, (u32)err, NULL);
  }
  free(path);
  struct stat st;
  if (fstat(fd, &st) != 0) {
    int err = errno != 0 ? errno : EIO;
    close(fd);
    return io_fail(e, (u32)err, NULL);
  }
  close(fd);
  uint64_t n = (uint64_t)st.st_size;
  return io_done(e, io_tup(e, (Term)(u32)(n >> 32), (Term)(u32)n));
}

static void __attribute__((constructor)) words_size64_use(void) {
  io_eff(CID(size64_raw), words_size64_run);
}
