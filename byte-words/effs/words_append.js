// Append n bytes of the packed words from byte start to the named output;
// "/dev/stdout" is the standard output. The words come back outside the
// Result.
function words_append(path, a, start, n) {
  const fs = require("fs");
  const bytes = Buffer.allocUnsafe(n);
  for (let j = 0; j < n; j++) {
    const at = start + j;
    bytes[j] = (a[at >> 2] >>> (8 * (at & 3))) & 255;
  }
  try {
    const fd = path === "/dev/stdout" ? 1 : fs.openSync(path, "a", 0o644);
    let at = 0;
    while (at < n) at += fs.writeSync(fd, bytes, at, n - at, null);
    if (fd !== 1) fs.closeSync(fd);
  } catch (e) {
    return io_tup(a, io_fail(Math.abs(e.errno ?? 5)));
  }
  return io_tup(a, io_done({ $: CID(Unit) }));
}

io_eff(CID(append_at_raw), words_append);
