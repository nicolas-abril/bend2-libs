// Read up to n bytes of the standard input (fd 0), in order, into a
// word-aligned range of an existing packed Array: as many reads as it takes
// to get n bytes or meet the input's end (a pipe hands over what it has).
// Answers the byte count read (below n only at the end of the input); the
// Array comes back outside the Result.
Term words_fill_in_run(Env e, Term* f, IoWork* w) {
  Term arr = f[0];
  uint64_t start = (uint64_t)(u32)f[1];
  uint64_t count = (uint64_t)(u32)f[2];
  uint8_t* dst = (uint8_t*)blk_ptr(e.mem, blk_loc(e.mem, arr), 0) + start;
  uint64_t done = 0;
  while (done < count) {
    ssize_t got = read(0, dst + done, count - done);
    if (got < 0 && errno == EINTR) continue;
    if (got < 0) {
      int err = errno != 0 ? errno : EIO;
      return io_tup(e, arr, io_fail(e, (u32)err, NULL));
    }
    if (got == 0) break;
    done += (uint64_t)got;
  }
  return io_tup(e, arr, io_done(e, (Term)(u32)done));
}

static void __attribute__((constructor)) words_fill_in_use(void) {
  io_eff(CID(fill_in_raw), words_fill_in_run);
}
