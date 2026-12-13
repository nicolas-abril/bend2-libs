#include <sys/stat.h>

// Words
// =====
// the whole file packed four bytes to a word, little-endian, in a
// buf block of 2^d u32 lanes with at least three spare words of zeros,
// and its byte count. The bytes are read straight into the block, with
// no buffer beside it: a regular file's block is sized from fstat; any
// other file (a pipe) starts at 2^19 words and doubles when full, each
// block copied into the next and freed.

static u64 words_read_cls(uint64_t len) {
  uint64_t words = (len >> 2) + 3;
  u64 d = 0;
  while ((1ull << d) < words) {
    d += 1;
  }
  return d;
}

Term words_read_run(Env e, Term* f, IoWork* w) {
  uint64_t n = 0;
  char* path = io_cstr(e, f[0], &n);
  FILE* fp = io_nul(path, n) ? NULL : fopen(path, "rb");
  if (fp == NULL) {
    free(path);
    return io_fail(e, errno != 0 ? (u32)errno : ENOENT, NULL);
  }
  free(path);
  struct stat st;
  uint64_t guess = 1 << 20;
  if (fstat(fileno(fp), &st) == 0 && S_ISREG(st.st_mode)) {
    guess = (uint64_t)st.st_size;
  }
  u64 d = words_read_cls(guess);
  Term arr = blk_new(e, 0, d, 0, 0, NULL);
  uint64_t len = 0;
  for (;;) {
    uint8_t* data = (uint8_t*)blk_ptr(e.mem, blk_loc(e.mem, arr), 0);
    // the bytes that keep (len >> 2) + 3 words within the block
    uint64_t cap = (((1ull << d) - 3) << 2) + 3;
    if (len < cap) {
      size_t got = fread(data + len, 1, cap - len, fp);
      if (got == 0) {
        break;
      }
      len += got;
      continue;
    }
    // full: one more byte says whether the file goes on
    int c = fgetc(fp);
    if (c == EOF) {
      break;
    }
    Term big = blk_new(e, 0, d + 1, 0, 0, NULL);
    uint8_t* to = (uint8_t*)blk_ptr(e.mem, blk_loc(e.mem, big), 0);
    memcpy(to, data, len);
    blk_free(e, arr);
    arr = big;
    d += 1;
    to[len] = (uint8_t)c;
    len += 1;
  }
  if (ferror(fp)) {
    int err = errno != 0 ? errno : EIO;
    fclose(fp);
    blk_free(e, arr);
    return io_fail(e, (u32)err, NULL);
  }
  fclose(fp);
  return io_done(e, io_tup(e, arr, (Term)len));
}

static void __attribute__((constructor)) words_read_use(void) {
  io_eff(CID(read_raw), words_read_run);
}
