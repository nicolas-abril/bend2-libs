// A file's byte count as two 32-bit words (hi, lo), worth hi * 2^32 + lo,
// from fstat (bigint), so sizes past 4 GiB come back whole.
function words_size64(path) {
  const fs = require("fs");
  let fd;
  try {
    fd = fs.openSync(path, "r");
    const n = fs.fstatSync(fd, { bigint: true }).size;
    fs.closeSync(fd);
    return io_done(io_tup(Number(n >> 32n), Number(n & 0xffffffffn)));
  } catch (e) {
    if (fd !== undefined) try { fs.closeSync(fd); } catch (_) {}
    return io_fail(Math.abs(e.errno ?? 5));
  }
}

io_eff(CID(size64_raw), words_size64);
