# gunzip on the framed stream as a byte list (PROOF-PLAN.md, "Decoder at
# size"): GZC states GZT for header ++ stream ++ trailer, built with
# roundtrip.bend's cat_bytes (the list algebra is deflate/proof/gzc.bend's).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/gzc.bend as Gc
import ./gzt.bend as Gt
import ../../deflate/roundtrip.bend as R
import ../roundtrip.bend as GR

# gunzip of header ++ w ++ trailer (cat_bytes): w's bits are a well-formed
# stream fs then P; FLG (h3) is 0; the trailer's last four bytes s0..s3
# are n (le32), the stream's output length; w + 38 <= Bd(Ki) bytes,
# n + 1024 <= Bd(Ko), 2 + K < 32
def GZC(+w: List<&2, U32>, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +hF: {U32.and(h3, 255) == 0 : U32}, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(w) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(w), 38n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {GR.gunzip(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  +hB2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))), 20n), 1n+Lk.Bd(Ki)), Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), 1n+Lk.Bd(Ki)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 20n), 1n+Lk.Bd(Ki)), Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))), Nat.add(Pk.lenn(w), 18n), Gc.gz.len(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), 1n+Lk.Bd(Ki)), Nat.is_lt(Nat.add(Pk.lenn(w), 38n), 1n+Lk.Bd(Ki)), True{},
      Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Lk.Bd(Ki)), Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), Nat.add(Pk.lenn(w), 38n), Gc.a20(Pk.lenn(w))), hB))
  +hF2 = Equal.trans(U32, Pk.Sp(Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), []), 3n), U32.and(h3, 255), 0, Gt.flg(h0, h1, h2, h3, Con{h4, Con{h5, Con{h6, Con{h7, Con{h8, Con{h9, R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])}}}}}}), hF)
  Gt.GZT(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), S.bbits([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]), {==}, fs, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), Gc.gz.bits(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3, St.enc(fs, 0n), P, hz), hF2, s0, s1, s2, s3, Con{t3, Con{t2, Con{t1, Con{t0, Gc.uapp(Lk.rev_onto(w, []), [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0])}}}}, Gc.gz.rr(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3), n, hI, hne, hw, Ki, hKi, hB2, hn, Ko, hKo, hN)

def le4(+v: U32) -> {By.b4(By.byte0(U32.and(v, 255)), By.byte0(U32.and(U32.shrn(v, 8n), 255)), By.byte0(U32.and(U32.shrn(v, 16n), 255)), By.byte0(U32.shrn(v, 24n))) == v : U32}:
  Equal.trans(U32, By.b4(By.byte0(U32.and(v, 255)), By.byte0(U32.and(U32.shrn(v, 8n), 255)), By.byte0(U32.and(U32.shrn(v, 16n), 255)), By.byte0(U32.shrn(v, 24n))), By.b4(By.byte0(v), By.byte0(U32.shrn(v, 8n)), By.byte0(U32.shrn(v, 16n)), By.byte0(U32.shrn(v, 24n))), v,
    Gt.b4c(By.byte0(U32.and(v, 255)), By.byte0(U32.and(U32.shrn(v, 8n), 255)), By.byte0(U32.and(U32.shrn(v, 16n), 255)), By.byte0(U32.shrn(v, 24n)), By.byte0(v), By.byte0(U32.shrn(v, 8n)), By.byte0(U32.shrn(v, 16n)), By.byte0(U32.shrn(v, 24n)),
      Gt.b0m(v), Gt.b0m(U32.shrn(v, 8n)), Gt.b0m(U32.shrn(v, 16n)), {==}),
    Gc.le4.w(v))
