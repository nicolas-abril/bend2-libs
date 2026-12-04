// Append n bytes of a packed Array, from byte start, to the named output;
// "/dev/stdout" is the process's standard output, written as is. A named
// output stays open (O_APPEND) for the next append to the same path, so a
// stream written in many pieces opens its file once; another path closes
// it. The descriptor's writes are unbuffered, so nothing is lost when the
// process exits with it open. The Array comes back outside the Result.
static int words_append_fd = -1;
static char* words_append_path = NULL;

static void words_append_close(void) {
  if (words_append_fd >= 0) close(words_append_fd);
  free(words_append_path);
  words_append_fd = -1;
  words_append_path = NULL;
}

Term words_append_run(Env e, Term* f, IoWork* w) {
  uint64_t path_n = 0;
  char* path = io_cstr(e, f[0], &path_n);
  Term arr = f[1];
  uint64_t start = (uint64_t)(u32)f[2];
  uint64_t count = (uint64_t)(u32)f[3];
  int std_out = !io_nul(path, path_n) && strcmp(path, "/dev/stdout") == 0;
  int fd = -1;
  if (std_out) {
    fd = STDOUT_FILENO;
    free(path);
  } else if (words_append_path != NULL && strcmp(words_append_path, path) == 0) {
    fd = words_append_fd;
    free(path);
  } else {
    words_append_close();
    errno = 0;
    fd = io_nul(path, path_n) ? -1 : open(path, O_WRONLY | O_APPEND | O_CREAT, 0644);
    if (fd < 0) {
      int err = errno != 0 ? errno : EIO;
      free(path);
      return io_tup(e, arr, io_fail(e, (u32)err, NULL));
    }
    words_append_fd = fd;
    words_append_path = path;
  }
  const u8* data = (const u8*)blk_ptr(e.mem, blk_loc(e.mem, arr), 0) + start;
  uint64_t at = 0;
  while (at < count) {
    ssize_t wrote = write(fd, data + at, count - at);
    if (wrote < 0 && errno == EINTR) continue;
    if (wrote <= 0) {
      u32 code = (u32)(errno != 0 ? errno : EIO);
      if (!std_out) words_append_close();
      return io_tup(e, arr, io_fail(e, code, NULL));
    }
    at += (uint64_t)wrote;
  }
  return io_tup(e, arr, io_done(e, term_pak(CID(Unit), 0)));
}

static void __attribute__((constructor)) words_append_use(void) {
  io_eff(CID(append_at_raw), words_append_run);
}
