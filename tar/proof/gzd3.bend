# gzip decode at tar's extract depth, part 3: GZC8 (gzc.bend's GZC for
# Gz.decode at run_extract's depth, with the output array), the output
# side's size facts (OUT.*), and PO/PS: the decoder's sem(fs, []) packs as
# the input bytes reversed (packr masks each byte, so R.bytes drops out).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/bytes.bend as By
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/dsz.bend as Z
import ../../deflate/proof/dsi.bend as Dsi
import ../../deflate/proof/gzc.bend as Gc
import ../../deflate/proof/gzt.bend as Gt
import ../../deflate/proof/stl2.bend as B2
import ../../deflate/proof/stl3.bend as B3
import ../../deflate/proof/stl6.bend as B6
import ./gzd2.bend as G2
import ../../deflate/roundtrip.bend as R
import ../../deflate/deflate.bend as D
import ../../gzip-frame/gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../core.bend as Tar

# Output bytes: packr masks each byte
# --------------------------------------

def and.idem.w(+x: U32) -> {U32.and(255, U32.and(255, x)) == U32.and(255, x) : U32}:
  match x:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def and.idem(+x: U32) -> {U32.and(U32.and(x, 255), 255) == U32.and(x, 255) : U32}:
  Equal.trans(U32, U32.and(U32.and(x, 255), 255), U32.and(255, U32.and(x, 255)), U32.and(x, 255), By.and_comm(U32.and(x, 255), 255),
    Equal.trans(U32, U32.and(255, U32.and(x, 255)), U32.and(255, U32.and(255, x)), U32.and(x, 255), Equal.cong(U32, U32, v => U32.and(255, v), U32.and(x, 255), U32.and(255, x), By.and_comm(x, 255)),
      Equal.trans(U32, U32.and(255, U32.and(255, x)), U32.and(255, x), U32.and(x, 255), and.idem.w(x), By.and_comm(255, x))))

# a byte list pushed through R.bytes onto A packs as the list itself onto
# B, when A and B pack alike and have the same length
def PO(+d: Nat, +xs: List<&2, U32>, +A: List<&2, U32>, +B: List<&2, U32>, +hA: {Pk.packr(d, A) == Pk.packr(d, B) : Arr.D.BT}, +hL: {Pk.lenn(A) == Pk.lenn(B) : Nat}) -> {Pk.packr(d, St.onto(R.bytes(xs), A)) == Pk.packr(d, Lk.rev_onto(xs, B)) : Arr.D.BT}:
  match xs:
    case Nil{}:
      hA
    case Con{+x, +t}:
      +h1 = Equal.trans(Arr.D.BT, Pk.M.put(d, Pk.packr(d, A), Pk.lenn(A), U32.and(U32.and(x, 255), 255)), Pk.M.put(d, Pk.packr(d, B), Pk.lenn(A), U32.and(U32.and(x, 255), 255)), Pk.M.put(d, Pk.packr(d, B), Pk.lenn(B), U32.and(x, 255)),
        Equal.cong(Arr.D.BT, Arr.D.BT, u => Pk.M.put(d, u, Pk.lenn(A), U32.and(U32.and(x, 255), 255)), Pk.packr(d, A), Pk.packr(d, B), hA),
        Equal.trans(Arr.D.BT, Pk.M.put(d, Pk.packr(d, B), Pk.lenn(A), U32.and(U32.and(x, 255), 255)), Pk.M.put(d, Pk.packr(d, B), Pk.lenn(B), U32.and(U32.and(x, 255), 255)), Pk.M.put(d, Pk.packr(d, B), Pk.lenn(B), U32.and(x, 255)),
          Equal.cong(Nat, Arr.D.BT, k => Pk.M.put(d, Pk.packr(d, B), k, U32.and(U32.and(x, 255), 255)), Pk.lenn(A), Pk.lenn(B), hL),
          Equal.cong(U32, Arr.D.BT, v => Pk.M.put(d, Pk.packr(d, B), Pk.lenn(B), v), U32.and(U32.and(x, 255), 255), U32.and(x, 255), and.idem(x))))
      +h2 = Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(A), Pk.lenn(B), hL)
      PO(d, t, Con{U32.and(x, 255), A}, Con{x, B}, h1, h2)

# sem(fs, []) == onto(bytes(T), []) packs as T reversed
def PS(+e: Nat, +fs: List<&2, St.Fb>, +T: List<&2, U32>, +hs: {St.sem(fs, []) == St.onto(R.bytes(T), []) : List<&2, U32>}) -> {Pk.packr(e, St.sem(fs, [])) == Pk.packr(e, Lk.rev_onto(T, [])) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, Pk.packr(e, St.sem(fs, [])), Pk.packr(e, St.onto(R.bytes(T), [])), Pk.packr(e, Lk.rev_onto(T, [])),
    Equal.cong(List<&2, U32>, Arr.D.BT, l => Pk.packr(e, l), St.sem(fs, []), St.onto(R.bytes(T), []), hs),
    PO(e, T, [], [], {==}, {==}))

def q4.g1(+N: Nat) -> {Nat.is_lt(1n+N, Nat.double(Nat.double(Nat.add(Pk.q4(N), 3n)))) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.g1(x)

def OB.O1(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(1n+N, Lk.Bd(Words.depth_for(((n >> 2n) + 3 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 3 : U32)
  +G = Nat.add(Pk.q4(N), 3n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = Ta.DFB.ge(need, G, Z.OB.v(n, N, hn, K, hK, hN), K, Rd.lt.addr(2n, K, 32n, hK), Z.OB.G(N, K, hN))
  Rd.lt.le(Nat.double(Nat.double(G)), 1n+N, Nat.double(Nat.double(P)), q4.g1(N), Rd.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), Z.dd.le(P, G, g)))


# The output side: xs, large, decoded at depth E = depth_for(len / 4 + 3)
# ----------------------------------------------------------------------

def OX.M(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(xs), 1024n), 1n+Lk.Bd(d)) == True{} : Bool}:
  Ta.M1024(d, Pk.lenn(xs), B2.large.bd(d, hd1, hq, hd2, xs, big), h1023)

def OX.n(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {U32.to_nat(R.len(xs)) == Pk.lenn(xs) : Nat}:
  +hM = OX.M(d, hd1, hq, hd2, h1023, xs, big)
  Equal.trans(Nat, U32.to_nat(R.len(xs)), Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Dsi.len.v(xs, d, hd2, B3.WKN(Pk.lenn(xs), 20n, 1024n, Lk.Bd(d), {==}, hM)), Ta.ro.len0(xs))

def OX.e(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((R.len(xs) >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Z.OB.e(R.len(xs), Pk.lenn(xs), OX.n(d, hd1, hq, hd2, h1023, xs, big), d, hd2, OX.M(d, hd1, hq, hd2, h1023, xs, big))

def OX.e2(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((R.len(xs) >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Z.OB.e2(R.len(xs), Pk.lenn(xs), OX.n(d, hd1, hq, hd2, h1023, xs, big), d, hd2, OX.M(d, hd1, hq, hd2, h1023, xs, big))

def OX.room(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(Words.depth_for(((R.len(xs) >> 2n) + 3 : U32)))) == True{} : Bool}:
  OB.O1(R.len(xs), Pk.lenn(xs), OX.n(d, hd1, hq, hd2, h1023, xs, big), d, hd2, OX.M(d, hd1, hq, hd2, h1023, xs, big))

# Exported, at d = 29 (as LAWS' gzip law, any large xs: at most 2^30 bytes)
def OUT.e(+xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((R.len(xs) >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  OX.e(29n, {==}, {==}, {==}, B6.H1023(13n, 29n, 10n, {==}, {==}), xs, big)

def OUT.e2(+xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((R.len(xs) >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  OX.e2(29n, {==}, {==}, {==}, B6.H1023(13n, 29n, 10n, {==}, {==}), xs, big)

def OUT.room(+xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(Words.depth_for(((R.len(xs) >> 2n) + 3 : U32)))) == True{} : Bool}:
  OX.room(29n, {==}, {==}, {==}, B6.H1023(13n, 29n, 10n, {==}, {==}), xs, big)

def OUT.n(+xs: List<&2, U32>, +big: {R.large(xs) == True{} : Bool}) -> {U32.to_nat(R.len(xs)) == Pk.lenn(xs) : Nat}:
  OX.n(29n, {==}, {==}, {==}, B6.H1023(13n, 29n, 10n, {==}, {==}), xs, big)

# Exported: Gz.decode at tar's depth of header ++ w ++ trailer (cat_bytes): w's bits are a well-formed
# stream fs then P; FLG (h3) is 0; the trailer's last four bytes s0..s3
# are n (le32), the stream's output length; w + 38 <= Bd(Ki) bytes,
# n + 1024 <= Bd(Ko), 2 + K < 32
def GZC8(+w: List<&2, U32>, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +hF: {U32.and(h3, 255) == 0 : U32}, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(w) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(w), 38n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), []))), Tar.llen(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n) : Array<U32> & U32}:
  +hB2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))), 20n), 1n+Lk.Bd(Ki)), Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), 1n+Lk.Bd(Ki)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 20n), 1n+Lk.Bd(Ki)), Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))), Nat.add(Pk.lenn(w), 18n), Gc.gz.len(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), 1n+Lk.Bd(Ki)), Nat.is_lt(Nat.add(Pk.lenn(w), 38n), 1n+Lk.Bd(Ki)), True{},
      Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Lk.Bd(Ki)), Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), Nat.add(Pk.lenn(w), 38n), Gc.a20(Pk.lenn(w))), hB))
  +hF2 = Equal.trans(U32, Pk.Sp(Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), []), 3n), U32.and(h3, 255), 0, Gt.flg(h0, h1, h2, h3, Con{h4, Con{h5, Con{h6, Con{h7, Con{h8, Con{h9, R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])}}}}}}), hF)
  +hP8 = Equal.trans(Bool, Nat.is_lt(S.blen(S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), 64n), Nat.is_lt(Nat.add(S.blen(P), S.blen(S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), 64n), False{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(k, 64n), S.blen(S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), Nat.add(S.blen(P), S.blen(S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), Ta.blen.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))),
    Ta.ge.addl(S.blen(P), S.blen(S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), 64n, {==}))
  G2.GZT8(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), S.bbits([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]), {==}, fs, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), Gc.gz.bits(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3, St.enc(fs, 0n), P, hz), hP8, hF2, s0, s1, s2, s3, Con{t3, Con{t2, Con{t1, Con{t0, Gc.uapp(Lk.rev_onto(w, []), [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0])}}}}, Gc.gz.rr(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3), n, hI, hne, hw, Ki, hKi, hB2, hn, Ko, hKo, hN)

