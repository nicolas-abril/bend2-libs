// Read up to n bytes of the standard input (fd 0), in order, into a
// word-aligned packed Array range (words_fill_in.c): reads until n bytes or
// the input's end; answers the byte count read.
function words_fill_in(a, start, n) {
  const fs = require("fs");
  const buf = Buffer.alloc(n + 4);
  let done = 0;
  try {
    while (done < n) {
      let got;
      try {
        got = fs.readSync(0, buf, done, n - done, null);
      } catch (e) {
        if (e.code === "EAGAIN") {
          Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 5);
          continue;
        }
        if (e.code === "EOF") break;
        throw e;
      }
      if (got === 0) break;
      done += got;
    }
    for (let i = 0; i < done; i += 4) {
      const q = (start + i) >> 2;
      let v = a[q] >>> 0;
      for (let j = 0; j < 4 && i + j < done; j++) {
        v = ((v & ~(255 << (8 * j))) | (buf[i + j] << (8 * j))) >>> 0;
      }
      a[q] = v;
    }
    return io_tup(a, io_done(done));
  } catch (e) {
    return io_tup(a, io_fail(Math.abs(e.errno ?? 5)));
  }
}

io_eff(CID(fill_in_raw), words_fill_in);
