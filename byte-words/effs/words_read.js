// Words
// =====

// The whole file packed four bytes to a word, little-endian, in an array
// of 2^d words with at least three spare words of zeros, and its byte count.
// Read a chunk at a time straight into the array (no copy of the whole file
// beside it): a regular file's array is sized from fstat, any other doubles
// as it fills.
function words_read(path) {
  const fs = require("fs");
  let fd;
  try {
    fd = fs.openSync(path, "r");
    const st = fs.fstatSync(fd);
    let a = [];
    const room = (bytes) => {
      const words = Math.floor(bytes / 4) + 3;
      let n = Math.max(a.length, 1);
      while (n < words) {
        n *= 2;
      }
      if (n !== a.length) {
        const old = a.length;
        a.length = n;
        a.fill(0, old);
      }
    };
    room(st.isFile() ? st.size : 1 << 20);
    const buf = Buffer.alloc(1 << 20);
    let len = 0;
    let have = 0;
    for (;;) {
      const got = fs.readSync(fd, buf, have, buf.length - have, null);
      have += got;
      // whole words, and at the end the last few bytes zero padded
      const take = got === 0 ? have : have & ~3;
      if (got === 0) {
        buf.fill(0, have, have + 4);
      }
      room(len + take);
      for (let i = 0; i < take; i += 4) {
        a[(len + i) / 4 | 0] = (buf[i] | (buf[i + 1] << 8) | (buf[i + 2] << 16) | (buf[i + 3] << 24)) >>> 0;
      }
      buf.copyWithin(0, take, have);
      have -= take;
      len += take;
      if (got === 0) {
        break;
      }
    }
    fs.closeSync(fd);
    return io_done(io_tup(a, len));
  } catch (e) {
    if (fd !== undefined) try { fs.closeSync(fd); } catch (_) {}
    return io_fail(Math.abs(e.errno ?? 2));
  }
}

io_eff(CID(read_raw), words_read);
