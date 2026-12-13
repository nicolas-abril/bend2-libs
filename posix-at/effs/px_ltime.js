// posix-at: ltime's JavaScript twin (untested)
function px_ltime(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9) {
  const str = (s) => { let t = {$: CID(SNil)}; for (let i = s.length - 1; i >= 0; i--) t = {$: CID(SCon), 0: s.charCodeAt(i), 1: t}; return t; };
  return (() => { const t = new Date(Number(BigInt.asIntN(64, (BigInt(a0 >>> 0) << 32n) | BigInt(a1 >>> 0))) * 1000); const n = Math.floor(Date.now() / 1000); const w = [1, t.getFullYear() >>> 0, t.getMonth(), t.getDate(), t.getHours(), t.getMinutes(), Math.floor(n / 4294967296) >>> 0, n >>> 0]; let xs = {$: CID(Nil)}; for (let i = 7; i >= 0; i--) xs = {$: CID(Con), 0: w[i], 1: xs}; return xs; })();
}

io_eff(CID(ltime_raw), px_ltime);
