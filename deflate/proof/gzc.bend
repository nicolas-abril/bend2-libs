# gunzip on the framed stream as a byte list (PROOF-PLAN.md, "Decoder at
# size"): GZC states GZT for header ++ stream ++ trailer, built with
# roundtrip.bend's cat_bytes.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ./link.bend as Lk
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ../../gzip-frame/proof/gzt.bend as Gt
import ../roundtrip.bend as R

def uapp(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{x, t}:
      Con{x, uapp(t, ys)}

def pb.ro(+xs: List<&2, U32>, +h: List<&2, U32>) -> {R.push_bytes(xs, h) == Lk.rev_onto(xs, h) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      pb.ro(t, Con{x, h})

def rr.app(+a: List<&2, U32>, +t: List<&2, U32>, +acc: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(a, t), acc) == Lk.rev_onto(t, uapp(a, acc)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +b}:
      rr.app(b, Con{x, t}, acc)

def cat.ro(+w: List<&2, U32>, +t: List<&2, U32>) -> {R.cat_bytes(w, t) == Lk.rev_onto(Lk.rev_onto(w, []), t) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.push_bytes(R.push_bytes(w, []), t), R.push_bytes(Lk.rev_onto(w, []), t), Lk.rev_onto(Lk.rev_onto(w, []), t),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => R.push_bytes(l, t), R.push_bytes(w, []), Lk.rev_onto(w, []), pb.ro(w, [])), pb.ro(Lk.rev_onto(w, []), t))

# cat_bytes is append
def cat.app(+w: List<&2, U32>, +t: List<&2, U32>) -> {R.cat_bytes(w, t) == uapp(w, t) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.cat_bytes(w, t), Lk.rev_onto(Lk.rev_onto(w, []), t), uapp(w, t), cat.ro(w, t), rr.app(w, [], t))

def bb.uapp(+w: List<&2, U32>, +t: List<&2, U32>) -> {S.bbits(uapp(w, t)) == S.app(S.bbits(w), S.bbits(t)) : List<&2, Bool>}:
  match w:
    case Nil{}:
      {==}
    case Con{+x, +v}:
      Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, x), S.bbits(uapp(v, t))), S.app(S.bitsn(8n, x), S.app(S.bbits(v), S.bbits(t))), S.app(S.app(S.bitsn(8n, x), S.bbits(v)), S.bbits(t)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bitsn(8n, x), l), S.bbits(uapp(v, t)), S.app(S.bbits(v), S.bbits(t)), bb.uapp(v, t)),
        Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(8n, x), S.bbits(v)), S.bbits(t)), S.app(S.bitsn(8n, x), S.app(S.bbits(v), S.bbits(t))), RB.app.assoc(S.bitsn(8n, x), S.bbits(v), S.bbits(t))))

def bb.cat(+w: List<&2, U32>, +t: List<&2, U32>) -> {S.bbits(R.cat_bytes(w, t)) == S.app(S.bbits(w), S.bbits(t)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bbits(R.cat_bytes(w, t)), S.bbits(uapp(w, t)), S.app(S.bbits(w), S.bbits(t)), Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.bbits(l), R.cat_bytes(w, t), uapp(w, t), cat.app(w, t)), bb.uapp(w, t))

def ln.uapp(+w: List<&2, U32>, +t: List<&2, U32>) -> {Pk.lenn(uapp(w, t)) == Nat.add(Pk.lenn(w), Pk.lenn(t)) : Nat}:
  match w:
    case Nil{}:
      {==}
    case Con{+x, +v}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(uapp(v, t)), Nat.add(Pk.lenn(v), Pk.lenn(t)), ln.uapp(v, t))

def a38(+a: Nat) -> {10n+Nat.add(a, 8n) == Nat.add(a, 18n) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => 1n+k, 10n+Nat.add(p, 8n), Nat.add(p, 18n), a38(p))

def a20(+a: Nat) -> {Nat.add(Nat.add(a, 18n), 20n) == Nat.add(a, 38n) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(Nat.add(p, 18n), 20n), Nat.add(p, 38n), a20(p))

# the framed list's length
def gz.len(+w: List<&2, U32>, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32) -> {Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))) == Nat.add(Pk.lenn(w), 18n) : Nat}:
  Equal.trans(Nat, 10n+Pk.lenn(R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), 10n+Nat.add(Pk.lenn(w), 8n), Nat.add(Pk.lenn(w), 18n),
    Equal.cong(Nat, Nat, k => 10n+k, Pk.lenn(R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), Nat.add(Pk.lenn(w), 8n),
      Equal.trans(Nat, Pk.lenn(R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), Pk.lenn(uapp(w, [t0, t1, t2, t3, s0, s1, s2, s3])), Nat.add(Pk.lenn(w), 8n), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]), uapp(w, [t0, t1, t2, t3, s0, s1, s2, s3]), cat.app(w, [t0, t1, t2, t3, s0, s1, s2, s3])), ln.uapp(w, [t0, t1, t2, t3, s0, s1, s2, s3]))),
    a38(Pk.lenn(w)))

# the framed list reversed ends with the trailer
def gz.rr(+w: List<&2, U32>, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32) -> {Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), []) == Con{s3, Con{s2, Con{s1, Con{s0, Con{t3, Con{t2, Con{t1, Con{t0, uapp(Lk.rev_onto(w, []), [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0])}}}}}}}} : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.rev_onto(R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]), [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]), Lk.rev_onto(Lk.rev_onto(Lk.rev_onto(w, []), [t0, t1, t2, t3, s0, s1, s2, s3]), [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]), Con{s3, Con{s2, Con{s1, Con{s0, Con{t3, Con{t2, Con{t1, Con{t0, uapp(Lk.rev_onto(w, []), [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0])}}}}}}}},
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]), R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]), Lk.rev_onto(Lk.rev_onto(w, []), [t0, t1, t2, t3, s0, s1, s2, s3]), cat.ro(w, [t0, t1, t2, t3, s0, s1, s2, s3])),
    rr.app(Lk.rev_onto(w, []), [t0, t1, t2, t3, s0, s1, s2, s3], [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]))

# the framed list's bits: the header's, the stream's, then P and the trailer's
def gz.bits(+w: List<&2, U32>, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +Y: List<&2, Bool>, +P: List<&2, Bool>, +hw: {S.bbits(w) == S.app(Y, P) : List<&2, Bool>}) -> {S.bbits(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))) == S.app(S.bbits([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]), S.app(Y, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])))) : List<&2, Bool>}:
  +B = S.bbits(R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))
  Equal.trans(List<&2, Bool>, S.bbits(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))), S.app(S.bbits([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]), B), S.app(S.bbits([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]), S.app(Y, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])))), {==},
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bbits([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]), l), B, S.app(Y, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))),
      Equal.trans(List<&2, Bool>, B, S.app(S.bbits(w), S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), S.app(Y, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))), bb.cat(w, [t0, t1, t2, t3, s0, s1, s2, s3]),
        Equal.trans(List<&2, Bool>, S.app(S.bbits(w), S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), S.app(S.app(Y, P), S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), S.app(Y, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), S.bbits(w), S.app(Y, P), hw), RB.app.assoc(Y, P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3]))))))

# gunzip of header ++ w ++ trailer (cat_bytes): w's bits are a well-formed
# stream fs then P; FLG (h3) is 0; the trailer's last four bytes s0..s3
# are n (le32), the stream's output length; w + 38 <= Bd(Ki) bytes,
# n + 1024 <= Bd(Ko), 2 + K < 32
def GZC(+w: List<&2, U32>, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +hF: {U32.and(h3, 255) == 0 : U32}, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(w) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(w), 38n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {R.gunzip(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  +hB2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))), 20n), 1n+Lk.Bd(Ki)), Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), 1n+Lk.Bd(Ki)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 20n), 1n+Lk.Bd(Ki)), Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3]))), Nat.add(Pk.lenn(w), 18n), gz.len(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), 1n+Lk.Bd(Ki)), Nat.is_lt(Nat.add(Pk.lenn(w), 38n), 1n+Lk.Bd(Ki)), True{},
      Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Lk.Bd(Ki)), Nat.add(Nat.add(Pk.lenn(w), 18n), 20n), Nat.add(Pk.lenn(w), 38n), a20(Pk.lenn(w))), hB))
  +hF2 = Equal.trans(U32, Pk.Sp(Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), []), 3n), U32.and(h3, 255), 0, Gt.flg(h0, h1, h2, h3, Con{h4, Con{h5, Con{h6, Con{h7, Con{h8, Con{h9, R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])}}}}}}), hF)
  Gt.GZT(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(w, [t0, t1, t2, t3, s0, s1, s2, s3])), S.bbits([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]), {==}, fs, S.app(P, S.bbits([t0, t1, t2, t3, s0, s1, s2, s3])), gz.bits(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3, St.enc(fs, 0n), P, hz), hF2, s0, s1, s2, s3, Con{t3, Con{t2, Con{t1, Con{t0, uapp(Lk.rev_onto(w, []), [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0])}}}}, gz.rr(w, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3), n, hI, hne, hw, Ki, hKi, hB2, hn, Ko, hKo, hN)

# put_le32's four bytes read back as v (for GZC's hI)
def le4.w(+v: U32) -> {By.b4(By.byte0(v), By.byte0(U32.shrn(v, 8n)), By.byte0(U32.shrn(v, 16n)), By.byte0(U32.shrn(v, 24n))) == v : U32}:
  match v:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def le4(+v: U32) -> {By.b4(By.byte0(U32.and(v, 255)), By.byte0(U32.and(U32.shrn(v, 8n), 255)), By.byte0(U32.and(U32.shrn(v, 16n), 255)), By.byte0(U32.shrn(v, 24n))) == v : U32}:
  Equal.trans(U32, By.b4(By.byte0(U32.and(v, 255)), By.byte0(U32.and(U32.shrn(v, 8n), 255)), By.byte0(U32.and(U32.shrn(v, 16n), 255)), By.byte0(U32.shrn(v, 24n))), By.b4(By.byte0(v), By.byte0(U32.shrn(v, 8n)), By.byte0(U32.shrn(v, 16n)), By.byte0(U32.shrn(v, 24n))), v,
    Gt.b4c(By.byte0(U32.and(v, 255)), By.byte0(U32.and(U32.shrn(v, 8n), 255)), By.byte0(U32.and(U32.shrn(v, 16n), 255)), By.byte0(U32.shrn(v, 24n)), By.byte0(v), By.byte0(U32.shrn(v, 8n)), By.byte0(U32.shrn(v, 16n)), By.byte0(U32.shrn(v, 24n)),
      Gt.b0m(v), Gt.b0m(U32.shrn(v, 8n)), Gt.b0m(U32.shrn(v, 16n)), {==}),
    le4.w(v))
