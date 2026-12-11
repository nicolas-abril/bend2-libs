// posix-at: stat has no JavaScript twin (no *at() calls in Node): it fails
function px_stat(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9) {
  const str = (s) => { let t = {$: CID(SNil)}; for (let i = s.length - 1; i >= 0; i--) t = {$: CID(SCon), 0: s.charCodeAt(i), 1: t}; return t; };
  return io_tup(6, io_tup(38, {$: CID(Nil)}));
}

io_eff(CID(stat_raw), px_stat);
