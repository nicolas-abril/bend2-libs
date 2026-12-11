// posix-at: fmeta has no JavaScript twin (no *at() calls in Node): it fails
function px_fmeta(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9) {
  const str = (s) => { let t = {$: CID(SNil)}; for (let i = s.length - 1; i >= 0; i--) t = {$: CID(SCon), 0: s.charCodeAt(i), 1: t}; return t; };
  return 38;
}

io_eff(CID(fmeta_raw), px_fmeta);
