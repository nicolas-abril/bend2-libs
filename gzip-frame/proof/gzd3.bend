# gzip decode at any depth with room, part 3: GZC8 (gzc.bend's GZC for
# Gz.decode at any depth with room, with the output array), and PO/PS: the
# decoder's sem(fs, []) packs as the input bytes reversed (packr masks each
# byte, so BL.bytes drops out).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/gzc.bend as Gc
import ./gzt.bend as Gt
import ./gzd2.bend as G2
import ../../deflate/roundtrip.bend as R
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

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

# a byte list pushed through BL.bytes onto A packs as the list itself onto
# B, when A and B pack alike and have the same length
def PO(+d: Nat, +xs: List<&2, U32>, +A: List<&2, U32>, +B: List<&2, U32>, +hA: {Pk.packr(d, A) == Pk.packr(d, B) : Arr.D.BT}, +hL: {Pk.lenn(A) == Pk.lenn(B) : Nat}) -> {Pk.packr(d, St.onto(BL.bytes(xs), A)) == Pk.packr(d, Lk.rev_onto(xs, B)) : Arr.D.BT}:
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
def PS(+e: Nat, +fs: List<&2, St.Fb>, +T: List<&2, U32>, +hs: {St.sem(fs, []) == St.onto(BL.bytes(T), []) : List<&2, U32>}) -> {Pk.packr(e, St.sem(fs, [])) == Pk.packr(e, Lk.rev_onto(T, [])) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, Pk.packr(e, St.sem(fs, [])), Pk.packr(e, St.onto(BL.bytes(T), [])), Pk.packr(e, Lk.rev_onto(T, [])),
    Equal.cong(List<&2, U32>, Arr.D.BT, l => Pk.packr(e, l), St.sem(fs, []), St.onto(BL.bytes(T), []), hs),
    PO(e, T, [], [], {==}, {==}))

# Gz.decode at any depth dz with room of header ++ w ++ trailer
# (cat_bytes): w's bits are a well-formed stream fs then P; FLG (h3) is 0;
# the trailer's last four bytes s0..s3 are n (le32), the stream's output
# length; the whole and 8 bytes fit in Bd(dz), 2 + dz < 32;
# n + 1024 <= Bd(Ko), 2 + Ko < 32
def GZC8(+w: List<&2, U32>, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +hF: {U32.and(h3, 255) == 0 : U32}, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(w) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +dz: Nat, +hD: {Nat.is_lt(2n+dz, 32n) == True{} : Bool}, +hm: {Nat.is_lt(Nat.add(Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))), 8n), Lk.Bd(dz)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {Gz.decode(Arr.AR.toArr(Pk.packr(dz, Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), []))), BL.len(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])))) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n) : Array<U32> & U32}:
  +hF2 = Equal.trans(U32, Pk.Sp(Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), []), 3n), U32.and(h3, 255), 0, Gt.flg(h0, h1, h2, h3, Con{h4, Con{h5, Con{h6, Con{h7, Con{h8, Con{h9, R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])}}}}}}), hF)
  +hP8 = Equal.trans(Bool, Nat.is_lt(S.blen(S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), 64n), Nat.is_lt(Nat.add(S.blen(P), S.blen(S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), 64n), False{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(k, 64n), S.blen(S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), Nat.add(S.blen(P), S.blen(S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), Ta.blen.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))),
    Lk.ge.addl(S.blen(P), S.blen(S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), 64n, {==}))
  G2.GZT8(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), S.bbits([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]), {==}, fs, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), Gc.gz.bits(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3, St.enc(fs, 0n), P, hz), hP8, hF2, s0, s1, s2, s3, Con{t3, Con{t2, Con{t1, Con{t0, Gc.uapp(Lk.rev_onto(w, []), [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0])}}}}, Gc.gz.rr(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3), n, hI, hne, hw, dz, hD, hm, hn, Ko, hKo, hN)
