# The encoder's bit writer against bit lists (PROOF-PLAN.md, Writer layer).
# A writer is Bw{Sink of history h, buf, cnt, more}; its bits are those of
# the history's bytes, then the low cnt bits of buf.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./wsink.bend as Ws
import ./ubits.bend as U
import ./sinkread.bend as Sr
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# the history's bytes as bits, first byte first
def hb(+h: List<&2, Sk.SEv>) -> List<&2, Bool>:
  match h:
    case Nil{}:
      []
    case Con{Sk.EvB{+B}, +t}:
      S.app(hb(t), U.wbits(8n, B))
    case Con{Sk.EvG{}, +t}:
      hb(t)

# the writer's bits
def view(+h: List<&2, Sk.SEv>, +buf: U32, +cnt: U32) -> List<&2, Bool>:
  S.app(hb(h), U.take(U32.to_nat(cnt), U.ub(buf)))

# k + (f + c) is c + (k + f)
def add3(+c: Nat, +k: Nat, +f: Nat) -> {Nat.add(k, Nat.add(f, c)) == Nat.add(c, Nat.add(k, f)) : Nat}:
  Equal.trans(Nat, Nat.add(k, Nat.add(f, c)), Nat.add(Nat.add(f, c), k), Nat.add(c, Nat.add(k, f)), Arr.C4.Nat.add_comm(k, Nat.add(f, c)),
    Equal.trans(Nat, Nat.add(Nat.add(f, c), k), Nat.add(f, Nat.add(c, k)), Nat.add(c, Nat.add(k, f)), Arr.C4.Nat.add_assoc(f, c, k),
      Equal.trans(Nat, Nat.add(f, Nat.add(c, k)), Nat.add(Nat.add(c, k), f), Nat.add(c, Nat.add(k, f)), Arr.C4.Nat.add_comm(f, Nat.add(c, k)), Arr.C4.Nat.add_assoc(c, k, f))))

# a sum of two small U32s
def add.small(+a: U32, +b: U32, +h: {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), 64n) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Arr.BP.U.add(a, b, Arr.BP.lt.trans(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(6n), Arr.C4.Nat.up(32n, 1n), h, Sk.p2.up(6n, 32n, {==})))

# bw_put that does not fill a word
def put.small(-ob: Words.Sink, +buf: U32, +cnt: U32, +more: Bool, +v: U32, +k: U32, +ef: {U32.is_ge((cnt + k : U32), 32) == False{} : Bool}) -> {D.bw_put(D.Bw{ob, buf, cnt, more}, v, k) == D.Bw{ob, U32.or(buf, U32.shln(v, U32.to_nat(cnt))), (cnt + k : U32), False{}} : D.Bw}:
  %Equal.sym(Bool, U32.is_ge((cnt + k : U32), 32), False{}, ef) : {D.bw_go(ob, buf, cnt, v, (cnt + k : U32), _) == D.Bw{ob, U32.or(buf, U32.shln(v, U32.to_nat(cnt))), (cnt + k : U32), False{}} : D.Bw}
  {==}

# bw_put that fills a word: it goes out through bw_word
def put.big(-ob: Words.Sink, +buf: U32, +cnt: U32, +more: Bool, +v: U32, +k: U32, +et: {U32.is_ge((cnt + k : U32), 32) == True{} : Bool}) -> {D.bw_put(D.Bw{ob, buf, cnt, more}, v, k) == D.Bw{D.bw_word(ob, U32.or(buf, U32.shln(v, U32.to_nat(cnt)))), U32.shrn(v, U32.to_nat((32 - cnt : U32))), ((cnt + k : U32) - 32 : U32), False{}} : D.Bw}:
  %Equal.sym(Bool, U32.is_ge((cnt + k : U32), 32), True{}, et) : {D.bw_go(ob, buf, cnt, v, (cnt + k : U32), _) == D.Bw{D.bw_word(ob, U32.or(buf, U32.shln(v, U32.to_nat(cnt)))), U32.shrn(v, U32.to_nat((32 - cnt : U32))), ((cnt + k : U32) - 32 : U32), False{}} : D.Bw}
  {==}

# the bits after a small put: the old bits, then k bits of v
def put.small.view(+h: List<&2, Sk.SEv>, +buf: U32, +cnt: U32, +v: U32, +k: U32, +f: Nat, +h32: {Nat.add(U32.to_nat(cnt), Nat.add(U32.to_nat(k), f)) == 32n : Nat}, +hz: {U.drop(U32.to_nat(cnt), U.ub(buf)) == S.zeros(Nat.add(U32.to_nat(k), f)) : List<&2, Bool>}, +hs: {U32.to_nat((cnt + k : U32)) == Nat.add(U32.to_nat(cnt), U32.to_nat(k)) : Nat}) -> {view(h, U32.or(buf, U32.shln(v, U32.to_nat(cnt))), (cnt + k : U32)) == S.app(view(h, buf, cnt), S.bitsn(U32.to_nat(k), v)) : List<&2, Bool>}:
  +c = U32.to_nat(cnt)
  +kk = U32.to_nat(k)
  +nb = U32.or(buf, U32.shln(v, c))
  +pb = U.put.bits(buf, v, c, kk, f, h32, hz)
  +hk32 = U.le.add(kk, Nat.add(f, c), 32n, Equal.trans(Nat, Nat.add(kk, Nat.add(f, c)), Nat.add(c, Nat.add(kk, f)), 32n, add3(c, kk, f), h32))
  +bt = Equal.sym(List<&2, Bool>, S.bitsn(kk, v), U.take(kk, U.ub(v)), U.bitsn.take(kk, v, hk32))
  Equal.trans(List<&2, Bool>, S.app(hb(h), U.take(U32.to_nat((cnt + k : U32)), U.ub(nb))), S.app(hb(h), U.take(Nat.add(c, kk), U.ub(nb))), S.app(S.app(hb(h), U.take(c, U.ub(buf))), S.bitsn(kk, v)),
    Equal.cong(Nat, List<&2, Bool>, z => S.app(hb(h), U.take(z, U.ub(nb))), U32.to_nat((cnt + k : U32)), Nat.add(c, kk), hs),
    Equal.trans(List<&2, Bool>, S.app(hb(h), U.take(Nat.add(c, kk), U.ub(nb))), S.app(hb(h), S.app(U.take(c, U.ub(buf)), U.take(kk, U.ub(v)))), S.app(S.app(hb(h), U.take(c, U.ub(buf))), S.bitsn(kk, v)),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(hb(h), l), U.take(Nat.add(c, kk), U.ub(nb)), S.app(U.take(c, U.ub(buf)), U.take(kk, U.ub(v))), pb),
      Equal.trans(List<&2, Bool>, S.app(hb(h), S.app(U.take(c, U.ub(buf)), U.take(kk, U.ub(v)))), S.app(S.app(hb(h), U.take(c, U.ub(buf))), U.take(kk, U.ub(v))), S.app(S.app(hb(h), U.take(c, U.ub(buf))), S.bitsn(kk, v)),
        Equal.sym(List<&2, Bool>, S.app(S.app(hb(h), U.take(c, U.ub(buf))), U.take(kk, U.ub(v))), S.app(hb(h), S.app(U.take(c, U.ub(buf)), U.take(kk, U.ub(v)))), U.app.assoc(hb(h), U.take(c, U.ub(buf)), U.take(kk, U.ub(v)))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.app(hb(h), U.take(c, U.ub(buf))), l), U.take(kk, U.ub(v)), S.bitsn(kk, v), bt))))

# and the new buffer has nothing past its count
def put.small.zero(+buf: U32, +cnt: U32, +v: U32, +k: U32, +f: Nat, +h32: {Nat.add(U32.to_nat(cnt), Nat.add(U32.to_nat(k), f)) == 32n : Nat}, +hz: {U.drop(U32.to_nat(cnt), U.ub(buf)) == S.zeros(Nat.add(U32.to_nat(k), f)) : List<&2, Bool>}, +hv: {U.drop(U32.to_nat(k), U.ub(v)) == S.zeros(Nat.add(f, U32.to_nat(cnt))) : List<&2, Bool>}, +hs: {U32.to_nat((cnt + k : U32)) == Nat.add(U32.to_nat(cnt), U32.to_nat(k)) : Nat}) -> {U.drop(U32.to_nat((cnt + k : U32)), U.ub(U32.or(buf, U32.shln(v, U32.to_nat(cnt))))) == S.zeros(f) : List<&2, Bool>}:
  +c = U32.to_nat(cnt)
  +kk = U32.to_nat(k)
  Equal.trans(List<&2, Bool>, U.drop(U32.to_nat((cnt + k : U32)), U.ub(U32.or(buf, U32.shln(v, c)))), U.drop(Nat.add(c, kk), U.ub(U32.or(buf, U32.shln(v, c)))), S.zeros(f),
    Equal.cong(Nat, List<&2, Bool>, z => U.drop(z, U.ub(U32.or(buf, U32.shln(v, c)))), U32.to_nat((cnt + k : U32)), Nat.add(c, kk), hs),
    U.put.zero(buf, v, c, kk, f, h32, hz, hv))

# a word's four bytes, low first, are its 32 bits
def bytes.ub(+w: U32) -> {S.app(U.wbits(8n, By.byte0(w)), S.app(U.wbits(8n, By.byte1(w)), S.app(U.wbits(8n, By.byte2(w)), U.wbits(8n, By.byte3(w))))) == U.ub(w) : List<&2, Bool>}:
  match w:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def hb.W4(+w: U32, +H: List<&2, Sk.SEv>) -> {hb(Ws.W4(w, H)) == S.app(hb(H), U.ub(w)) : List<&2, Bool>}:
  +X = hb(H)
  +A0 = U.wbits(8n, By.byte0(w))
  +A1 = U.wbits(8n, By.byte1(w))
  +A2 = U.wbits(8n, By.byte2(w))
  +A3 = U.wbits(8n, By.byte3(w))
  Equal.trans(List<&2, Bool>, S.app(S.app(S.app(S.app(X, A0), A1), A2), A3), S.app(S.app(S.app(X, A0), A1), S.app(A2, A3)), S.app(X, U.ub(w)), U.app.assoc(S.app(S.app(X, A0), A1), A2, A3),
    Equal.trans(List<&2, Bool>, S.app(S.app(S.app(X, A0), A1), S.app(A2, A3)), S.app(S.app(X, A0), S.app(A1, S.app(A2, A3))), S.app(X, U.ub(w)), U.app.assoc(S.app(X, A0), A1, S.app(A2, A3)),
      Equal.trans(List<&2, Bool>, S.app(S.app(X, A0), S.app(A1, S.app(A2, A3))), S.app(X, S.app(A0, S.app(A1, S.app(A2, A3)))), S.app(X, U.ub(w)), U.app.assoc(X, A0, S.app(A1, S.app(A2, A3))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(X, l), S.app(A0, S.app(A1, S.app(A2, A3))), U.ub(w), bytes.ub(w)))))

# growth keeps the bits
def hb.gh(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +need: U32, ok: Bool) -> {hb(Sk.gh(n, d0, h, C, need, ok)) == hb(h) : List<&2, Bool>}:
  match n ok:
    case 0n True{}:
      {==}
    case 1n+p True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+(+p) False{}:
      hb.gh(p, d0, Con{Sk.EvG{}, h}, U32.mul(C, 2), need, U32.is_ge(U32.mul(C, 2), need))

def hb.rm(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +need: U32) -> {hb(Sk.rmH(d0, h, C, need)) == hb(h) : List<&2, Bool>}:
  hb.gh(32n, d0, h, C, Sk.room.N(need), U32.is_ge(C, Sk.room.N(need)))

def sub.add(+c: Nat, +e: Nat) -> {Nat.sub(Nat.add(c, e), c) == e : Nat}:
  match c:
    case 0n:
      Lk.sub0(e)
    case 1n+(+i):
      sub.add(i, e)

def le.ce.go(+e: Nat, +c: Nat, +g: Nat, h: {Nat.is_lt(c, g) == False{} : Bool}) -> {Nat.is_lt(Nat.add(e, c), Nat.add(e, g)) == False{} : Bool}:
  match e:
    case 0n:
      h
    case 1n+(+i):
      le.ce.go(i, c, g, h)

def le.ce(+c: Nat, +e: Nat, +g: Nat, h: {Nat.is_lt(c, g) == False{} : Bool}) -> {Nat.is_lt(Nat.add(c, e), Nat.add(e, g)) == False{} : Bool}:
  %Equal.sym(Nat, Nat.add(c, e), Nat.add(e, c), Arr.C4.Nat.add_comm(c, e)) : {Nat.is_lt(_, Nat.add(e, g)) == False{} : Bool}
  le.ce.go(e, c, g, h)

# k = e + g, g <= c, c + e = 32: k <= 32
def kk.le(+kk: Nat, +e: Nat, +g: Nat, +c: Nat, +hk: {kk == Nat.add(e, g) : Nat}, +hg: {Nat.is_lt(c, g) == False{} : Bool}, +he: {Nat.add(c, e) == 32n : Nat}) -> {Nat.is_lt(32n, kk) == False{} : Bool}:
  %he : {Nat.is_lt(_, kk) == False{} : Bool}
  %Equal.sym(Nat, kk, Nat.add(e, g), hk) : {Nat.is_lt(Nat.add(c, e), _) == False{} : Bool}
  le.ce(c, e, g, hg)

# the bits after a put that fills a word: the word's 32 go out, the rest of
# v waits; together the old bits, then k bits of v
def put.big.view(+h2: List<&2, Sk.SEv>, +h: List<&2, Sk.SEv>, +hh: {hb(h2) == hb(h) : List<&2, Bool>}, +buf: U32, +cnt: U32, +v: U32, +k: U32, +e: Nat, +g: Nat, +he: {Nat.add(U32.to_nat(cnt), e) == 32n : Nat}, +hk: {U32.to_nat(k) == Nat.add(e, g) : Nat}, +hg: {Nat.is_lt(U32.to_nat(cnt), g) == False{} : Bool}, +hz: {U.drop(U32.to_nat(cnt), U.ub(buf)) == S.zeros(e) : List<&2, Bool>}, +e1: {U32.to_nat((32 - cnt : U32)) == e : Nat}, +g1: {U32.to_nat(((cnt + k : U32) - 32 : U32)) == g : Nat}) -> {S.app(hb(Ws.W4(U32.or(buf, U32.shln(v, U32.to_nat(cnt))), h2)), U.take(U32.to_nat(((cnt + k : U32) - 32 : U32)), U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32)))))) == S.app(view(h, buf, cnt), S.bitsn(U32.to_nat(k), v)) : List<&2, Bool>}:
  +c = U32.to_nat(cnt)
  +w = U32.or(buf, U32.shln(v, c))
  +Wb = U.ub(buf)
  +Wv = U.ub(v)
  +A = U.take(c, Wb)
  +B = U.take(e, Wv)
  +T = U.take(g, U.drop(e, Wv))
  +hec = Equal.trans(Nat, Nat.add(e, c), Nat.add(c, e), 32n, Arr.C4.Nat.add_comm(e, c), he)
  +lv = Equal.trans(Nat, S.blen(Wv), 32n, Nat.add(e, c), U.ub.len(v), Equal.sym(Nat, Nat.add(e, c), 32n, hec))
  +ld = U.drop.len(e, c, Wv, lv)
  +hgl = Equal.trans(Bool, Nat.is_lt(S.blen(U.drop(e, Wv)), g), Nat.is_lt(c, g), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, g), S.blen(U.drop(e, Wv)), c, ld), hg)
  +s1 = Equal.trans(List<&2, Bool>, U.take(U32.to_nat(((cnt + k : U32) - 32 : U32)), U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32))))), U.take(g, U.ub(U32.shrn(v, e))), T,
    Equal.trans(List<&2, Bool>, U.take(U32.to_nat(((cnt + k : U32) - 32 : U32)), U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32))))), U.take(g, U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32))))), U.take(g, U.ub(U32.shrn(v, e))),
      Equal.cong(Nat, List<&2, Bool>, z => U.take(z, U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32))))), U32.to_nat(((cnt + k : U32) - 32 : U32)), g, g1),
      Equal.cong(Nat, List<&2, Bool>, z => U.take(g, U.ub(U32.shrn(v, z))), U32.to_nat((32 - cnt : U32)), e, e1)),
    Equal.trans(List<&2, Bool>, U.take(g, U.ub(U32.shrn(v, e))), U.take(g, S.app(U.drop(e, Wv), S.zeros(e))), T, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => U.take(g, l), U.ub(U32.shrn(v, e)), S.app(U.drop(e, Wv), S.zeros(e)), U.ub.shrn(v, e, c, hec)), U.take.app(g, U.drop(e, Wv), S.zeros(e), hgl)))
  +s2 = Equal.trans(List<&2, Bool>, hb(Ws.W4(w, h2)), S.app(hb(h2), U.ub(w)), S.app(hb(h), S.app(A, B)), hb.W4(w, h2),
    Equal.trans(List<&2, Bool>, S.app(hb(h2), U.ub(w)), S.app(hb(h), U.ub(w)), S.app(hb(h), S.app(A, B)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, U.ub(w)), hb(h2), hb(h), hh), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(hb(h), l), U.ub(w), S.app(A, B), U.or.bits(buf, v, c, e, he, hz))))
  +hk32 = kk.le(U32.to_nat(k), e, g, U32.to_nat(cnt), hk, hg, he)
  +bt = Equal.trans(List<&2, Bool>, U.take(Nat.add(e, g), Wv), U.take(U32.to_nat(k), Wv), S.bitsn(U32.to_nat(k), v), Equal.cong(Nat, List<&2, Bool>, z => U.take(z, Wv), Nat.add(e, g), U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), Nat.add(e, g), hk)), Equal.sym(List<&2, Bool>, S.bitsn(U32.to_nat(k), v), U.take(U32.to_nat(k), Wv), U.bitsn.take(U32.to_nat(k), v, hk32)))
  Equal.trans(List<&2, Bool>, S.app(hb(Ws.W4(w, h2)), U.take(U32.to_nat(((cnt + k : U32) - 32 : U32)), U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32)))))), S.app(S.app(hb(h), S.app(A, B)), T), S.app(S.app(hb(h), A), S.bitsn(U32.to_nat(k), v)),
    Equal.trans(List<&2, Bool>, S.app(hb(Ws.W4(w, h2)), U.take(U32.to_nat(((cnt + k : U32) - 32 : U32)), U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32)))))), S.app(S.app(hb(h), S.app(A, B)), U.take(U32.to_nat(((cnt + k : U32) - 32 : U32)), U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32)))))), S.app(S.app(hb(h), S.app(A, B)), T),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, U.take(U32.to_nat(((cnt + k : U32) - 32 : U32)), U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32)))))), hb(Ws.W4(w, h2)), S.app(hb(h), S.app(A, B)), s2),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.app(hb(h), S.app(A, B)), l), U.take(U32.to_nat(((cnt + k : U32) - 32 : U32)), U.ub(U32.shrn(v, U32.to_nat((32 - cnt : U32))))), T, s1)),
    Equal.trans(List<&2, Bool>, S.app(S.app(hb(h), S.app(A, B)), T), S.app(S.app(S.app(hb(h), A), B), T), S.app(S.app(hb(h), A), S.bitsn(U32.to_nat(k), v)),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, T), S.app(hb(h), S.app(A, B)), S.app(S.app(hb(h), A), B), Equal.sym(List<&2, Bool>, S.app(S.app(hb(h), A), B), S.app(hb(h), S.app(A, B)), U.app.assoc(hb(h), A, B))),
      Equal.trans(List<&2, Bool>, S.app(S.app(S.app(hb(h), A), B), T), S.app(S.app(hb(h), A), S.app(B, T)), S.app(S.app(hb(h), A), S.bitsn(U32.to_nat(k), v)), U.app.assoc(S.app(hb(h), A), B, T),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.app(hb(h), A), l), S.app(B, T), S.bitsn(U32.to_nat(k), v), Equal.trans(List<&2, Bool>, S.app(B, T), U.take(Nat.add(e, g), Wv), S.bitsn(U32.to_nat(k), v), U.take.split(e, g, Wv), bt)))))

# 32 - cnt as a Nat
def sub32(+cnt: U32, +e: Nat, +he: {Nat.add(U32.to_nat(cnt), e) == 32n : Nat}) -> {U32.to_nat((32 - cnt : U32)) == e : Nat}:
  +c = U32.to_nat(cnt)
  +h = U.le.add(c, e, 32n, he)
  Equal.trans(Nat, U32.to_nat((32 - cnt : U32)), Nat.sub(32n, c), e, Arr.BP.U.sub(32, cnt, h),
    Equal.trans(Nat, Nat.sub(32n, c), Nat.sub(Nat.add(c, e), c), e, Equal.cong(Nat, Nat, z => Nat.sub(z, c), 32n, Nat.add(c, e), Equal.sym(Nat, Nat.add(c, e), 32n, he)), sub.add(c, e)))

# (cnt + k) - 32 as a Nat
def subk(+cnt: U32, +k: U32, +e: Nat, +g: Nat, +he: {Nat.add(U32.to_nat(cnt), e) == 32n : Nat}, +hk: {U32.to_nat(k) == Nat.add(e, g) : Nat}, +hs: {U32.to_nat((cnt + k : U32)) == Nat.add(U32.to_nat(cnt), U32.to_nat(k)) : Nat}) -> {U32.to_nat(((cnt + k : U32) - 32 : U32)) == g : Nat}:
  +c = U32.to_nat(cnt)
  +s1 = Equal.trans(Nat, U32.to_nat((cnt + k : U32)), Nat.add(c, U32.to_nat(k)), Nat.add(32n, g), hs,
    Equal.trans(Nat, Nat.add(c, U32.to_nat(k)), Nat.add(c, Nat.add(e, g)), Nat.add(32n, g), Equal.cong(Nat, Nat, z => Nat.add(c, z), U32.to_nat(k), Nat.add(e, g), hk),
      Equal.trans(Nat, Nat.add(c, Nat.add(e, g)), Nat.add(Nat.add(c, e), g), Nat.add(32n, g), Equal.sym(Nat, Nat.add(Nat.add(c, e), g), Nat.add(c, Nat.add(e, g)), Arr.C4.Nat.add_assoc(c, e, g)), Equal.cong(Nat, Nat, z => Nat.add(z, g), Nat.add(c, e), 32n, he))))
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat((cnt + k : U32)), 32n), Nat.is_lt(Nat.add(32n, g), 32n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), U32.to_nat((cnt + k : U32)), Nat.add(32n, g), s1), U.le.add.go(32n, g))
  Equal.trans(Nat, U32.to_nat(((cnt + k : U32) - 32 : U32)), Nat.sub(U32.to_nat((cnt + k : U32)), 32n), g, Arr.BP.U.sub((cnt + k : U32), 32, h),
    Equal.trans(Nat, Nat.sub(U32.to_nat((cnt + k : U32)), 32n), Nat.sub(Nat.add(32n, g), 32n), g, Equal.cong(Nat, Nat, z => Nat.sub(z, 32n), U32.to_nat((cnt + k : U32)), Nat.add(32n, g), s1), sub.add(32n, g)))

# after a put that fills a word, the waiting bits have nothing past g
def put.big.zero(+v: U32, +k: U32, +c: Nat, +e: Nat, +g: Nat, +m: Nat, +hec: {Nat.add(e, c) == 32n : Nat}, +hk: {U32.to_nat(k) == Nat.add(e, g) : Nat}, +hg: {Nat.is_lt(c, g) == False{} : Bool}, +hv: {U.drop(U32.to_nat(k), U.ub(v)) == S.zeros(m) : List<&2, Bool>}) -> {U.drop(g, U.ub(U32.shrn(v, e))) == S.zeros(Nat.add(m, e)) : List<&2, Bool>}:
  +Wv = U.ub(v)
  +lv = Equal.trans(Nat, S.blen(Wv), 32n, Nat.add(e, c), U.ub.len(v), Equal.sym(Nat, Nat.add(e, c), 32n, hec))
  +ld = U.drop.len(e, c, Wv, lv)
  +hgl = Equal.trans(Bool, Nat.is_lt(S.blen(U.drop(e, Wv)), g), Nat.is_lt(c, g), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, g), S.blen(U.drop(e, Wv)), c, ld), hg)
  +hce = Equal.trans(Nat, Nat.add(c, e), Nat.add(e, c), 32n, Arr.C4.Nat.add_comm(c, e), hec)
  Equal.trans(List<&2, Bool>, U.drop(g, U.ub(U32.shrn(v, e))), U.drop(g, S.app(U.drop(e, Wv), S.zeros(e))), S.zeros(Nat.add(m, e)),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => U.drop(g, l), U.ub(U32.shrn(v, e)), S.app(U.drop(e, Wv), S.zeros(e)), U.ub.shrn(v, e, c, hec)),
    Equal.trans(List<&2, Bool>, U.drop(g, S.app(U.drop(e, Wv), S.zeros(e))), S.app(U.drop(g, U.drop(e, Wv)), S.zeros(e)), S.zeros(Nat.add(m, e)), U.drop.app.s(g, U.drop(e, Wv), S.zeros(e), hgl),
      Equal.trans(List<&2, Bool>, S.app(U.drop(g, U.drop(e, Wv)), S.zeros(e)), S.app(S.zeros(m), S.zeros(e)), S.zeros(Nat.add(m, e)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.zeros(e)), U.drop(g, U.drop(e, Wv)), S.zeros(m),
          Equal.trans(List<&2, Bool>, U.drop(g, U.drop(e, Wv)), U.drop(Nat.add(e, g), Wv), S.zeros(m), U.drop.drop(e, g, Wv),
            Equal.trans(List<&2, Bool>, U.drop(Nat.add(e, g), Wv), U.drop(U32.to_nat(k), Wv), S.zeros(m), Equal.cong(Nat, List<&2, Bool>, z => U.drop(z, Wv), Nat.add(e, g), U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), Nat.add(e, g), hk)), hv))),
        U.app.zeros(m, e))))

# the code: a put that fills a word on the Sink model
def put.big.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +buf: U32, +cnt: U32, +more: Bool, +v: U32, +k: U32, +et: {U32.is_ge((cnt + k : U32), 32) == True{} : Bool}, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_put(D.Bw{Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, buf, cnt, more}, v, k) == D.Bw{Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(U32.or(buf, U32.shln(v, U32.to_nat(cnt))), Sk.rmH(d0, h, C, (p + 4 : U32))))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32)}, U32.shrn(v, U32.to_nat((32 - cnt : U32))), ((cnt + k : U32) - 32 : U32), False{}} : D.Bw}:
  +w = U32.or(buf, U32.shln(v, U32.to_nat(cnt)))
  +pw = Ws.put_word.ok(d0, h, C, p, dm, w, hi, hdm30, hB)
  Equal.trans(D.Bw, D.bw_put(D.Bw{Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, buf, cnt, more}, v, k), D.Bw{D.bw_word(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, w), U32.shrn(v, U32.to_nat((32 - cnt : U32))), ((cnt + k : U32) - 32 : U32), False{}}, D.Bw{Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(w, Sk.rmH(d0, h, C, (p + 4 : U32))))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32)}, U32.shrn(v, U32.to_nat((32 - cnt : U32))), ((cnt + k : U32) - 32 : U32), False{}},
    put.big(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, buf, cnt, more, v, k, et),
    Equal.cong(Words.Sink, D.Bw, s => D.Bw{s, U32.shrn(v, U32.to_nat((32 - cnt : U32))), ((cnt + k : U32) - 32 : U32), False{}}, D.bw_word(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, w), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(w, Sk.rmH(d0, h, C, (p + 4 : U32))))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32)}, pw))

# The abstract writer
# -------------------

type AW is Data:
  AW{h: List<&2, Sk.SEv>, C: U32, p: U32, buf: U32, cnt: U32}

def real(+d0: Nat, +a: AW, +more: Bool) -> D.Bw:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      D.Bw{Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, buf, cnt, more}

def aw.h(+a: AW) -> List<&2, Sk.SEv>:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      h

def aw.view(+a: AW) -> List<&2, Bool>:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      view(h, buf, cnt)

# one byte out of the buffer
def fl.step(+d0: Nat, +a: AW) -> AW:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      AW{Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32)}

def aw.cnt(+a: AW) -> U32:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      cnt

# bw_flush on the model: the writer it leaves, and its more flag
def afl(n: Nat, +d0: Nat, +a: AW, m: Bool) -> AW:
  match n m:
    case 0n m:
      a
    case 1n+p False{}:
      a
    case 1n+p True{}:
      afl(p, d0, fl.step(d0, a), U32.is_ge(aw.cnt(fl.step(d0, a)), 8))

def mfl(n: Nat, +d0: Nat, +a: AW, m: Bool) -> Bool:
  match n m:
    case 0n m:
      m
    case 1n+p False{}:
      False{}
    case 1n+p True{}:
      mfl(p, d0, fl.step(d0, a), U32.is_ge(aw.cnt(fl.step(d0, a)), 8))

# Flushing
# --------

def byte0.take(+x: U32) -> {U.wbits(8n, By.byte0(x)) == U.take(8n, U.ub(x)) : List<&2, Bool>}:
  match x:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# cnt - 8 for cnt >= 8
def cnt8(+cnt: U32, +c: Nat, +hc: {U32.to_nat(cnt) == Nat.add(8n, c) : Nat}) -> {U32.to_nat((cnt - 8 : U32)) == c : Nat}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cnt), 8n), Nat.is_lt(Nat.add(8n, c), 8n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 8n), U32.to_nat(cnt), Nat.add(8n, c), hc), U.le.add.go(8n, c))
  Equal.trans(Nat, U32.to_nat((cnt - 8 : U32)), Nat.sub(U32.to_nat(cnt), 8n), c, Arr.BP.U.sub(cnt, 8, h),
    Equal.trans(Nat, Nat.sub(U32.to_nat(cnt), 8n), Nat.sub(Nat.add(8n, c), 8n), c, Equal.cong(Nat, Nat, z => Nat.sub(z, 8n), U32.to_nat(cnt), Nat.add(8n, c), hc), sub.add(8n, c)))

# a flush step keeps the bits: the low byte moves from buf to the history
def step.view(+h: List<&2, Sk.SEv>, +H2: List<&2, Sk.SEv>, +hh: {hb(H2) == hb(h) : List<&2, Bool>}, +buf: U32, +cnt: U32, +c: Nat, +e: Nat, +hc: {U32.to_nat(cnt) == Nat.add(8n, c) : Nat}, +he: {Nat.add(Nat.add(8n, c), e) == 32n : Nat}) -> {view(Con{Sk.EvB{By.byte0(buf)}, H2}, (buf >> 8n : U32), (cnt - 8 : U32)) == view(h, buf, cnt) : List<&2, Bool>}:
  +Wb = U.ub(buf)
  +h24 = Equal.trans(Nat, Nat.add(8n, Nat.add(c, e)), Nat.add(Nat.add(8n, c), e), 32n, Equal.sym(Nat, Nat.add(Nat.add(8n, c), e), Nat.add(8n, Nat.add(c, e)), Arr.C4.Nat.add_assoc(8n, c, e)), he)
  +lv = Equal.trans(Nat, S.blen(Wb), 32n, Nat.add(8n, Nat.add(c, e)), U.ub.len(buf), Equal.sym(Nat, Nat.add(8n, Nat.add(c, e)), 32n, h24))
  +ld = U.drop.len(8n, Nat.add(c, e), Wb, lv)
  +hcl = Equal.trans(Bool, Nat.is_lt(S.blen(U.drop(8n, Wb)), c), Nat.is_lt(Nat.add(c, e), c), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), S.blen(U.drop(8n, Wb)), Nat.add(c, e), ld), U.le.add.go(c, e))
  +h8e = Equal.trans(Nat, Nat.add(8n, Nat.add(c, e)), 32n, 32n, h24, {==})
  +sh = U.ub.shrn(buf, 8n, Nat.add(c, e), h8e)
  +t1 = Equal.trans(List<&2, Bool>, U.take(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32))), U.take(c, U.ub((buf >> 8n : U32))), U.take(c, U.drop(8n, Wb)),
    Equal.cong(Nat, List<&2, Bool>, z => U.take(z, U.ub((buf >> 8n : U32))), U32.to_nat((cnt - 8 : U32)), c, cnt8(cnt, c, hc)),
    Equal.trans(List<&2, Bool>, U.take(c, U.ub((buf >> 8n : U32))), U.take(c, S.app(U.drop(8n, Wb), S.zeros(8n))), U.take(c, U.drop(8n, Wb)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => U.take(c, l), U.ub((buf >> 8n : U32)), S.app(U.drop(8n, Wb), S.zeros(8n)), sh), U.take.app(c, U.drop(8n, Wb), S.zeros(8n), hcl)))
  +t2 = Equal.trans(List<&2, Bool>, hb(Con{Sk.EvB{By.byte0(buf)}, H2}), S.app(hb(h), U.wbits(8n, By.byte0(buf))), S.app(hb(h), U.take(8n, Wb)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, U.wbits(8n, By.byte0(buf))), hb(H2), hb(h), hh), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(hb(h), l), U.wbits(8n, By.byte0(buf)), U.take(8n, Wb), byte0.take(buf)))
  +ec = Equal.trans(Nat, Nat.add(8n, c), U32.to_nat(cnt), U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), Nat.add(8n, c), hc), {==})
  Equal.trans(List<&2, Bool>, S.app(hb(Con{Sk.EvB{By.byte0(buf)}, H2}), U.take(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32)))), S.app(S.app(hb(h), U.take(8n, Wb)), U.take(c, U.drop(8n, Wb))), view(h, buf, cnt),
    Equal.trans(List<&2, Bool>, S.app(hb(Con{Sk.EvB{By.byte0(buf)}, H2}), U.take(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32)))), S.app(S.app(hb(h), U.take(8n, Wb)), U.take(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32)))), S.app(S.app(hb(h), U.take(8n, Wb)), U.take(c, U.drop(8n, Wb))),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, U.take(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32)))), hb(Con{Sk.EvB{By.byte0(buf)}, H2}), S.app(hb(h), U.take(8n, Wb)), t2),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.app(hb(h), U.take(8n, Wb)), l), U.take(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32))), U.take(c, U.drop(8n, Wb)), t1)),
    Equal.trans(List<&2, Bool>, S.app(S.app(hb(h), U.take(8n, Wb)), U.take(c, U.drop(8n, Wb))), S.app(hb(h), S.app(U.take(8n, Wb), U.take(c, U.drop(8n, Wb)))), view(h, buf, cnt), U.app.assoc(hb(h), U.take(8n, Wb), U.take(c, U.drop(8n, Wb))),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(hb(h), l), S.app(U.take(8n, Wb), U.take(c, U.drop(8n, Wb))), U.take(U32.to_nat(cnt), Wb), Equal.trans(List<&2, Bool>, S.app(U.take(8n, Wb), U.take(c, U.drop(8n, Wb))), U.take(Nat.add(8n, c), Wb), U.take(U32.to_nat(cnt), Wb), U.take.split(8n, c, Wb), Equal.cong(Nat, List<&2, Bool>, z => U.take(z, Wb), Nat.add(8n, c), U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), Nat.add(8n, c), hc))))))

# and nothing past the new count
def step.zero(+buf: U32, +cnt: U32, +c: Nat, +e: Nat, +hc: {U32.to_nat(cnt) == Nat.add(8n, c) : Nat}, +he: {Nat.add(Nat.add(8n, c), e) == 32n : Nat}, +hz: {U.drop(U32.to_nat(cnt), U.ub(buf)) == S.zeros(e) : List<&2, Bool>}) -> {U.drop(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32))) == S.zeros(Nat.add(e, 8n)) : List<&2, Bool>}:
  +Wb = U.ub(buf)
  +h24 = Equal.trans(Nat, Nat.add(8n, Nat.add(c, e)), Nat.add(Nat.add(8n, c), e), 32n, Equal.sym(Nat, Nat.add(Nat.add(8n, c), e), Nat.add(8n, Nat.add(c, e)), Arr.C4.Nat.add_assoc(8n, c, e)), he)
  +lv = Equal.trans(Nat, S.blen(Wb), 32n, Nat.add(8n, Nat.add(c, e)), U.ub.len(buf), Equal.sym(Nat, Nat.add(8n, Nat.add(c, e)), 32n, h24))
  +ld = U.drop.len(8n, Nat.add(c, e), Wb, lv)
  +hcl = Equal.trans(Bool, Nat.is_lt(S.blen(U.drop(8n, Wb)), c), Nat.is_lt(Nat.add(c, e), c), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), S.blen(U.drop(8n, Wb)), Nat.add(c, e), ld), U.le.add.go(c, e))
  +sh = U.ub.shrn(buf, 8n, Nat.add(c, e), h24)
  Equal.trans(List<&2, Bool>, U.drop(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32))), U.drop(c, S.app(U.drop(8n, Wb), S.zeros(8n))), S.zeros(Nat.add(e, 8n)),
    Equal.trans(List<&2, Bool>, U.drop(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32))), U.drop(c, U.ub((buf >> 8n : U32))), U.drop(c, S.app(U.drop(8n, Wb), S.zeros(8n))), Equal.cong(Nat, List<&2, Bool>, z => U.drop(z, U.ub((buf >> 8n : U32))), U32.to_nat((cnt - 8 : U32)), c, cnt8(cnt, c, hc)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => U.drop(c, l), U.ub((buf >> 8n : U32)), S.app(U.drop(8n, Wb), S.zeros(8n)), sh)),
    Equal.trans(List<&2, Bool>, U.drop(c, S.app(U.drop(8n, Wb), S.zeros(8n))), S.app(U.drop(c, U.drop(8n, Wb)), S.zeros(8n)), S.zeros(Nat.add(e, 8n)), U.drop.app.s(c, U.drop(8n, Wb), S.zeros(8n), hcl),
      Equal.trans(List<&2, Bool>, S.app(U.drop(c, U.drop(8n, Wb)), S.zeros(8n)), S.app(S.zeros(e), S.zeros(8n)), S.zeros(Nat.add(e, 8n)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.zeros(8n)), U.drop(c, U.drop(8n, Wb)), S.zeros(e), Equal.trans(List<&2, Bool>, U.drop(c, U.drop(8n, Wb)), U.drop(Nat.add(8n, c), Wb), S.zeros(e), U.drop.drop(8n, c, Wb), Equal.trans(List<&2, Bool>, U.drop(Nat.add(8n, c), Wb), U.drop(U32.to_nat(cnt), Wb), S.zeros(e), Equal.cong(Nat, List<&2, Bool>, z => U.drop(z, Wb), Nat.add(8n, c), U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), Nat.add(8n, c), hc)), hz))),
        U.app.zeros(e, 8n))))

# one byte of slack used
def slack.step(+q: Nat, +X: Nat, +B: Nat, h: {Nat.is_lt(Nat.add(1n+q, Nat.add(16n, X)), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(q, Nat.add(16n, 1n+X)), B) == True{} : Bool}:
  +eq = Equal.trans(Nat, Nat.add(q, Nat.add(16n, 1n+X)), Nat.add(q, 1n+Nat.add(16n, X)), 1n+Nat.add(q, Nat.add(16n, X)), Equal.cong(Nat, Nat, z => Nat.add(q, z), Nat.add(16n, 1n+X), 1n+Nat.add(16n, X), {==}), Arr.C4.Nat.add_succ(q, Nat.add(16n, X)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(q, Nat.add(16n, 1n+X)), B), Nat.is_lt(1n+Nat.add(q, Nat.add(16n, X)), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(q, Nat.add(16n, 1n+X)), 1n+Nat.add(q, Nat.add(16n, X)), eq), h)

# bw_flush on the model, for n flushes of slack
def FL.ok(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, m: Bool, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(n, Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_flush(n, real(d0, AW{h, C, p, buf, cnt}, m)) == real(d0, afl(n, d0, AW{h, C, p, buf, cnt}, m), mfl(n, d0, AW{h, C, p, buf, cnt}, m)) : D.Bw}:
  match n m:
    case 0n m:
      {==}
    case 1n+q False{}:
      {==}
    case 1n+(+q) True{}:
      +hB = Sk.lt.k(1n+q, Nat.add(16n, Sk.hn(h)), Lk.Bd(dm), hs)
      +H2 = Sk.rmH(d0, h, C, (p + 1 : U32))
      +C2 = Sk.rmC(C, (p + 1 : U32))
      +pb = Sk.put_byte.ok(d0, h, C, p, dm, By.byte0(buf), hi, hdm30, hB)
      +eS = Equal.trans(Words.Sink, Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, U32.and(buf, 255)), Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, Sk.bv(By.byte0(buf))), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Con{Sk.EvB{By.byte0(buf)}, H2})), C2, (p + 1 : U32)},
        Equal.cong(U32, Words.Sink, b => Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, b), U32.and(buf, 255), Sk.bv(By.byte0(buf)), Pk.mask.b4(buf)), pb)
      +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 1 : U32)))
      +hs2 = Equal.trans(Bool, Nat.is_lt(Nat.add(q, Nat.add(16n, 1n+Sk.hn(H2))), Lk.Bd(dm)), Nat.is_lt(Nat.add(q, Nat.add(16n, 1n+Sk.hn(h))), Lk.Bd(dm)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(q, Nat.add(16n, 1n+z)), Lk.Bd(dm)), Sk.hn(H2), Sk.hn(h), eb), slack.step(q, Sk.hn(h), Lk.Bd(dm), hs))
      +ih = FL.ok(q, d0, Con{Sk.EvB{By.byte0(buf)}, H2}, C2, (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8), dm, Sk.put_byte.inv(d0, h, C, p, dm, By.byte0(buf), hi, hdm30, hB), hdm30, hs2)
      Equal.trans(D.Bw, D.bw_flush(q, D.Bw{Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, U32.and(buf, 255)), (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8)}), D.bw_flush(q, real(d0, AW{Con{Sk.EvB{By.byte0(buf)}, H2}, C2, (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32)}, U32.is_ge((cnt - 8 : U32), 8))), real(d0, afl(q, d0, AW{Con{Sk.EvB{By.byte0(buf)}, H2}, C2, (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32)}, U32.is_ge((cnt - 8 : U32), 8)), mfl(q, d0, AW{Con{Sk.EvB{By.byte0(buf)}, H2}, C2, (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32)}, U32.is_ge((cnt - 8 : U32), 8))),
        Equal.cong(Words.Sink, D.Bw, s => D.bw_flush(q, D.Bw{s, (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8)}), Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, U32.and(buf, 255)), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Con{Sk.EvB{By.byte0(buf)}, H2})), C2, (p + 1 : U32)}, eS), ih)

# The writer invariant
# --------------------

def allf(+xs: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+b, +t}:
      Bool.and(Bool.not(b), allf(t))

def allf.zeros(+n: Nat) -> {allf(S.zeros(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      allf.zeros(m)

def allf.eq(+xs: List<&2, Bool>, +h: {allf(xs) == True{} : Bool}) -> {xs == S.zeros(S.blen(xs)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{False{}, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, t, S.zeros(S.blen(t)), allf.eq(t, h))
    case Con{True{}, +t}:
      Arr.C1.Bool.clash.ft({Con{True{}, t} == S.zeros(S.blen(Con{True{}, t})) : List<&2, Bool>}, h)

def allf.mk(+xs: List<&2, Bool>, +n: Nat, +h: {xs == S.zeros(n) : List<&2, Bool>}) -> {allf(xs) == True{} : Bool}:
  Equal.trans(Bool, allf(xs), allf(S.zeros(n)), True{}, Equal.cong(List<&2, Bool>, Bool, l => allf(l), xs, S.zeros(n), h), allf.zeros(n))

# the writer's state is sound: the Sink's invariant, fewer than 32 bits
# waiting, and nothing past them in buf
def wi(+d0: Nat, +a: AW, +dm: Nat) -> Bool:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      Bool.and(Sk.inv(d0, h, C, p, dm), Bool.and(Nat.is_lt(U32.to_nat(cnt), 32n), allf(U.drop(U32.to_nat(cnt), U.ub(buf)))))

def wi.mk(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(cnt), 32n) == True{} : Bool}, +hz: {allf(U.drop(U32.to_nat(cnt), U.ub(buf))) == True{} : Bool}) -> {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}:
  Arr.BP.and.mk(Sk.inv(d0, h, C, p, dm), Bool.and(Nat.is_lt(U32.to_nat(cnt), 32n), allf(U.drop(U32.to_nat(cnt), U.ub(buf)))), hi, Arr.BP.and.mk(Nat.is_lt(U32.to_nat(cnt), 32n), allf(U.drop(U32.to_nat(cnt), U.ub(buf))), hc, hz))

def wi.inv(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}) -> {Sk.inv(d0, h, C, p, dm) == True{} : Bool}:
  Arr.BP.and.l(Sk.inv(d0, h, C, p, dm), Bool.and(Nat.is_lt(U32.to_nat(cnt), 32n), allf(U.drop(U32.to_nat(cnt), U.ub(buf)))), hw)

def wi.cnt(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(cnt), 32n) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(U32.to_nat(cnt), 32n), allf(U.drop(U32.to_nat(cnt), U.ub(buf))), Arr.BP.and.r(Sk.inv(d0, h, C, p, dm), Bool.and(Nat.is_lt(U32.to_nat(cnt), 32n), allf(U.drop(U32.to_nat(cnt), U.ub(buf)))), hw))

def wi.z(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}) -> {allf(U.drop(U32.to_nat(cnt), U.ub(buf))) == True{} : Bool}:
  Arr.BP.and.r(Nat.is_lt(U32.to_nat(cnt), 32n), allf(U.drop(U32.to_nat(cnt), U.ub(buf))), Arr.BP.and.r(Sk.inv(d0, h, C, p, dm), Bool.and(Nat.is_lt(U32.to_nat(cnt), 32n), allf(U.drop(U32.to_nat(cnt), U.ub(buf)))), hw))

# c <= n: c + (n - c) = n
def add.sub(+c: Nat, +n: Nat, h: {Nat.is_lt(n, c) == False{} : Bool}) -> {Nat.add(c, Nat.sub(n, c)) == n : Nat}:
  match c n:
    case 0n n:
      Lk.sub0(n)
    case 1n+i 0n:
      Arr.C1.Bool.clash.tf({Nat.add(1n+i, Nat.sub(0n, 1n+i)) == 0n : Nat}, h)
    case 1n+(+i) 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(i, Nat.sub(m, i)), m, add.sub(i, m, h))

# the zero bits past cnt, with their count
def wi.zeros(+cnt: U32, +buf: U32, +hc: {Nat.is_lt(U32.to_nat(cnt), 32n) == True{} : Bool}, +hz: {allf(U.drop(U32.to_nat(cnt), U.ub(buf))) == True{} : Bool}) -> {U.drop(U32.to_nat(cnt), U.ub(buf)) == S.zeros(Nat.sub(32n, U32.to_nat(cnt))) : List<&2, Bool>}:
  +c = U32.to_nat(cnt)
  +hle = Sk.le.nlt(c, 32n, Arr.V.Lt.succ(c, 32n, hc))
  +he = add.sub(c, 32n, hle)
  +hl = Equal.trans(Nat, S.blen(U.ub(buf)), 32n, Nat.add(c, Nat.sub(32n, c)), U.ub.len(buf), Equal.sym(Nat, Nat.add(c, Nat.sub(32n, c)), 32n, he))
  Equal.trans(List<&2, Bool>, U.drop(c, U.ub(buf)), S.zeros(S.blen(U.drop(c, U.ub(buf)))), S.zeros(Nat.sub(32n, c)), allf.eq(U.drop(c, U.ub(buf)), hz),
    Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), S.blen(U.drop(c, U.ub(buf))), Nat.sub(32n, c), U.drop.len(c, Nat.sub(32n, c), U.ub(buf), hl)))

# more = cnt >= 8 as Nats
def ge8.t(+cnt: U32, +h: {True{} == U32.is_ge(cnt, 8) : Bool}) -> {Nat.is_lt(U32.to_nat(cnt), 8n) == False{} : Bool}:
  Sk.not.get(Nat.is_lt(U32.to_nat(cnt), 8n), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(cnt), U32.to_nat(8))), U32.is_ge(cnt, 8), True{}, Equal.sym(Bool, U32.is_ge(cnt, 8), Bool.not(Nat.is_lt(U32.to_nat(cnt), U32.to_nat(8))), Sk.uge(cnt, 8)), Equal.sym(Bool, True{}, U32.is_ge(cnt, 8), h)))

def ge8.f(+cnt: U32, +h: {False{} == U32.is_ge(cnt, 8) : Bool}) -> {Nat.is_lt(U32.to_nat(cnt), 8n) == True{} : Bool}:
  Nt.not.f(Nat.is_lt(U32.to_nat(cnt), 8n), Equal.trans(Bool, False{}, U32.is_ge(cnt, 8), Bool.not(Nat.is_lt(U32.to_nat(cnt), U32.to_nat(8))), h, Sk.uge(cnt, 8)))

# the state after one flush step is sound
def step.wi(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +h8: {Nat.is_lt(U32.to_nat(cnt), 8n) == False{} : Bool}) -> {wi(d0, fl.step(d0, AW{h, C, p, buf, cnt}), dm) == True{} : Bool}:
  +c = U32.to_nat(cnt)
  +c2 = Nat.sub(c, 8n)
  +hc = Equal.sym(Nat, Nat.add(8n, c2), c, add.sub(8n, c, h8))
  +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
  +e = Nat.sub(32n, c)
  +hz = wi.zeros(cnt, buf, hc32, wi.z(d0, h, C, p, buf, cnt, dm, hw))
  +he = Equal.trans(Nat, Nat.add(Nat.add(8n, c2), e), Nat.add(c, e), 32n, Equal.cong(Nat, Nat, z => Nat.add(z, e), Nat.add(8n, c2), c, Equal.sym(Nat, c, Nat.add(8n, c2), hc)), add.sub(c, 32n, Sk.le.nlt(c, 32n, Arr.V.Lt.succ(c, 32n, hc32))))
  +zs = step.zero(buf, cnt, c2, e, hc, he, hz)
  +hlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat((cnt - 8 : U32)), 32n), Nat.is_lt(c2, 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), U32.to_nat((cnt - 8 : U32)), c2, cnt8(cnt, c2, hc)), Sk.lt.k(8n, c2, 32n, Equal.trans(Bool, Nat.is_lt(Nat.add(8n, c2), 32n), Nat.is_lt(c, 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(8n, c2), c, Equal.sym(Nat, c, Nat.add(8n, c2), hc)), hc32)))
  wi.mk(d0, Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32), dm, Sk.put_byte.inv(d0, h, C, p, dm, By.byte0(buf), wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, hB), hlt, allf.mk(U.drop(U32.to_nat((cnt - 8 : U32)), U.ub((buf >> 8n : U32))), Nat.add(e, 8n), zs))

def step.vw(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +h8: {Nat.is_lt(U32.to_nat(cnt), 8n) == False{} : Bool}) -> {aw.view(fl.step(d0, AW{h, C, p, buf, cnt})) == view(h, buf, cnt) : List<&2, Bool>}:
  +c = U32.to_nat(cnt)
  +c2 = Nat.sub(c, 8n)
  +hc = Equal.sym(Nat, Nat.add(8n, c2), c, add.sub(8n, c, h8))
  +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
  +e = Nat.sub(32n, c)
  +he = Equal.trans(Nat, Nat.add(Nat.add(8n, c2), e), Nat.add(c, e), 32n, Equal.cong(Nat, Nat, z => Nat.add(z, e), Nat.add(8n, c2), c, Equal.sym(Nat, c, Nat.add(8n, c2), hc)), add.sub(c, 32n, Sk.le.nlt(c, 32n, Arr.V.Lt.succ(c, 32n, hc32))))
  step.view(h, Sk.rmH(d0, h, C, (p + 1 : U32)), hb.rm(d0, h, C, (p + 1 : U32)), buf, cnt, c2, e, hc, he)

# the slack left after one step
def step.slack(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +q: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(1n+q, Nat.add(16n, Sk.hn(h))), B) == True{} : Bool}, +b: Word(8n)) -> {Nat.is_lt(Nat.add(q, Nat.add(16n, Sk.hn(Con{Sk.EvB{b}, Sk.rmH(d0, h, C, (p + 1 : U32))}))), B) == True{} : Bool}:
  +H2 = Sk.rmH(d0, h, C, (p + 1 : U32))
  +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 1 : U32)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(q, Nat.add(16n, 1n+Sk.hn(H2))), B), Nat.is_lt(Nat.add(q, Nat.add(16n, 1n+Sk.hn(h))), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(q, Nat.add(16n, 1n+z)), B), Sk.hn(H2), Sk.hn(h), eb), slack.step(q, Sk.hn(h), B, hs))

def FL.vw(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, m: Bool, +em: {m == U32.is_ge(cnt, 8) : Bool}, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(n, Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}) -> {aw.view(afl(n, d0, AW{h, C, p, buf, cnt}, m)) == view(h, buf, cnt) : List<&2, Bool>}:
  match n m:
    case 0n m:
      {==}
    case 1n+q False{}:
      {==}
    case 1n+(+q) True{}:
      +h8 = ge8.t(cnt, em)
      +hB = Sk.lt.k(1n+q, Nat.add(16n, Sk.hn(h)), Lk.Bd(dm), hs)
      +H3 : List<&2, Sk.SEv> = Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))}
      Equal.trans(List<&2, Bool>, aw.view(afl(q, d0, AW{H3, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32)}, U32.is_ge((cnt - 8 : U32), 8))), view(H3, (buf >> 8n : U32), (cnt - 8 : U32)), view(h, buf, cnt),
        FL.vw(q, d0, H3, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8), {==}, dm, step.wi(d0, h, C, p, buf, cnt, dm, hw, hdm30, hB, h8), hdm30, step.slack(d0, h, C, p, q, Lk.Bd(dm), hs, By.byte0(buf))),
        step.vw(d0, h, C, p, buf, cnt, dm, hw, h8))

def FL.wi(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, m: Bool, +em: {m == U32.is_ge(cnt, 8) : Bool}, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(n, Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, afl(n, d0, AW{h, C, p, buf, cnt}, m), dm) == True{} : Bool}:
  match n m:
    case 0n m:
      hw
    case 1n+q False{}:
      hw
    case 1n+(+q) True{}:
      +h8 = ge8.t(cnt, em)
      +hB = Sk.lt.k(1n+q, Nat.add(16n, Sk.hn(h)), Lk.Bd(dm), hs)
      +H3 : List<&2, Sk.SEv> = Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))}
      FL.wi(q, d0, H3, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8), {==}, dm, step.wi(d0, h, C, p, buf, cnt, dm, hw, hdm30, hB, h8), hdm30, step.slack(d0, h, C, p, q, Lk.Bd(dm), hs, By.byte0(buf)))

# the more flag it leaves is whether 8 bits still wait
def FL.m(n: Nat, +d0: Nat, +a: AW, m: Bool, +em: {m == U32.is_ge(aw.cnt(a), 8) : Bool}) -> {mfl(n, d0, a, m) == U32.is_ge(aw.cnt(afl(n, d0, a, m)), 8) : Bool}:
  match n m:
    case 0n m:
      em
    case 1n+q False{}:
      em
    case 1n+(+q) True{}:
      FL.m(q, d0, fl.step(d0, a), U32.is_ge(aw.cnt(fl.step(d0, a)), 8), {==})

# eight times n
def d8(+n: Nat) -> Nat:
  Nat.double(Nat.double(Nat.double(n)))

# with n flushes for cnt < 8 n bits, fewer than 8 bits are left
def FL.small(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, m: Bool, +em: {m == U32.is_ge(cnt, 8) : Bool}, +hf: {Nat.is_lt(U32.to_nat(cnt), d8(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(aw.cnt(afl(n, d0, AW{h, C, p, buf, cnt}, m))), 8n) == True{} : Bool}:
  match n m:
    case 0n m:
      Sk.clash.lt0({Nat.is_lt(U32.to_nat(aw.cnt(afl(0n, d0, AW{h, C, p, buf, cnt}, m))), 8n) == True{} : Bool}, U32.to_nat(cnt), hf)
    case 1n+q False{}:
      ge8.f(cnt, em)
    case 1n+(+q) True{}:
      +c = U32.to_nat(cnt)
      +c2 = Nat.sub(c, 8n)
      +hc = Equal.sym(Nat, Nat.add(8n, c2), c, add.sub(8n, c, ge8.t(cnt, em)))
      +hf1 = Equal.trans(Bool, Nat.is_lt(Nat.add(8n, c2), 8n+d8(q)), Nat.is_lt(c, 8n+d8(q)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 8n+d8(q)), Nat.add(8n, c2), c, Equal.sym(Nat, c, Nat.add(8n, c2), hc)), hf)
      +hf2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((cnt - 8 : U32)), d8(q)), Nat.is_lt(c2, d8(q)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, d8(q)), U32.to_nat((cnt - 8 : U32)), c2, cnt8(cnt, c2, hc)), hf1)
      FL.small(q, d0, Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8), {==}, hf2)

# bw_drain: the whole bytes waiting go out
def drain(+d0: Nat, +a: AW) -> AW:
  afl(4n, d0, a, U32.is_ge(aw.cnt(a), 8))

def lt8.ge(+x: U32, +h: {Nat.is_lt(U32.to_nat(x), 8n) == True{} : Bool}) -> {U32.is_ge(x, 8) == False{} : Bool}:
  Equal.trans(Bool, U32.is_ge(x, 8), Bool.not(Nat.is_lt(U32.to_nat(x), 8n)), False{}, Sk.uge(x, 8), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(U32.to_nat(x), 8n), True{}, h))

def DR.lt8(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hc: {Nat.is_lt(U32.to_nat(cnt), 32n) == True{} : Bool}) -> {U32.is_ge(aw.cnt(afl(4n, d0, AW{h, C, p, buf, cnt}, U32.is_ge(cnt, 8))), 8) == False{} : Bool}:
  lt8.ge(aw.cnt(afl(4n, d0, AW{h, C, p, buf, cnt}, U32.is_ge(cnt, 8))), FL.small(4n, d0, h, C, p, buf, cnt, U32.is_ge(cnt, 8), {==}, hc))

def DR.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}, +hc32: {Nat.is_lt(U32.to_nat(cnt), 32n) == True{} : Bool}) -> {D.bw_drain(real(d0, AW{h, C, p, buf, cnt}, more)) == real(d0, drain(d0, AW{h, C, p, buf, cnt}), False{}) : D.Bw}:
  +a : AW = AW{h, C, p, buf, cnt}
  +m : Bool = U32.is_ge(cnt, 8)
  Equal.trans(D.Bw, D.bw_flush(4n, real(d0, a, m)), real(d0, afl(4n, d0, a, m), mfl(4n, d0, a, m)), real(d0, afl(4n, d0, a, m), False{}),
    FL.ok(4n, d0, h, C, p, buf, cnt, m, dm, hi, hdm30, hs),
    Equal.cong(Bool, D.Bw, z => real(d0, afl(4n, d0, a, m), z), mfl(4n, d0, a, m), False{}, Equal.trans(Bool, mfl(4n, d0, a, m), U32.is_ge(aw.cnt(afl(4n, d0, a, m)), 8), False{}, FL.m(4n, d0, a, m, {==}), DR.lt8(d0, h, C, p, buf, cnt, dm, hc32))))

# Ending
# ------

def endh(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, g: Bool) -> List<&2, Sk.SEv>:
  match g:
    case True{}:
      Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))}
    case False{}:
      h

def endC(+C: U32, +p: U32, g: Bool) -> U32:
  match g:
    case True{}:
      Sk.rmC(C, (p + 1 : U32))
    case False{}:
      C

def endp(+p: U32, g: Bool) -> U32:
  match g:
    case True{}:
      (p + 1 : U32)
    case False{}:
      p

# bw_end: a partial last byte goes out
def END.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, g: Bool, +eg: {g == U32.is_gt(cnt, 0) : Bool}) -> {D.bw_end(real(d0, AW{h, C, p, buf, cnt}, more)) == Words.Sink{Arr.AR.toArr(Sk.tree(d0, endh(d0, h, C, p, buf, g))), endC(C, p, g), endp(p, g)} : Words.Sink}:
  match g:
    case True{}:
      %eg : {D.bw_last(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, buf, _) == Words.Sink{Arr.AR.toArr(Sk.tree(d0, Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))})), Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32)} : Words.Sink}
      Equal.trans(Words.Sink, Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, U32.and(buf, 255)), Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, Sk.bv(By.byte0(buf))), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))})), Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32)},
        Equal.cong(U32, Words.Sink, b => Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, b), U32.and(buf, 255), Sk.bv(By.byte0(buf)), Pk.mask.b4(buf)), Sk.put_byte.ok(d0, h, C, p, dm, By.byte0(buf), hi, hdm30, hB))
    case False{}:
      %eg : {D.bw_last(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, buf, _) == Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p} : Words.Sink}
      {==}

# the zero bits padding the last byte
def padb(+c: Nat) -> Nat:
  match c:
    case 0n:
      0n
    case 1n+x:
      Nat.sub(8n, 1n+x)

def gt0.n(+n: Nat, h: {False{} == Cmp.is_gt(Nat.cmp(n, 0n)) : Bool}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+y:
      Arr.C1.Bool.clash.ft({1n+y == 0n : Nat}, h)

def gt0(+cnt: U32, +h: {False{} == U32.is_gt(cnt, 0) : Bool}) -> {U32.to_nat(cnt) == 0n : Nat}:
  gt0.n(U32.to_nat(cnt), Equal.trans(Bool, False{}, U32.is_gt(cnt, 0), Cmp.is_gt(Nat.cmp(U32.to_nat(cnt), U32.to_nat(0))), h, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), U32.cmp(cnt, 0), Nat.cmp(U32.to_nat(cnt), U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(cnt), U32.to_nat(0)), U32.cmp(cnt, 0), Arr.BP.U.cmp(cnt, 0)))))

# take m of n zeros, m <= n
def take.zeros2(+m: Nat, +n: Nat, h: {Nat.is_lt(n, m) == False{} : Bool}) -> {U.take(m, S.zeros(n)) == S.zeros(m) : List<&2, Bool>}:
  match m n:
    case 0n n:
      {==}
    case 1n+i 0n:
      Arr.C1.Bool.clash.tf({U.take(1n+i, S.zeros(0n)) == S.zeros(1n+i) : List<&2, Bool>}, h)
    case 1n+(+i) 1n+(+j):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, U.take(i, S.zeros(j)), S.zeros(i), take.zeros2(i, j, h))

# c < 8: 8 - c <= 32 - c
def sub.le(+c: Nat, h: {Nat.is_lt(c, 8n) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(32n, c), Nat.sub(8n, c)) == False{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+x:
      Sk.clash.lt0({Nat.is_lt(Nat.sub(32n, 8n+x), Nat.sub(8n, 8n+x)) == False{} : Bool}, x, h)

def padb.go(+n: Nat, h: {True{} == Cmp.is_gt(Nat.cmp(n, 0n)) : Bool}) -> {Nat.sub(8n, n) == padb(n) : Nat}:
  match n:
    case 0n:
      Arr.C1.Bool.clash.tf({Nat.sub(8n, 0n) == padb(0n) : Nat}, h)
    case 1n+y:
      {==}

# a positive count c pads 8 - c
def padb.r(+cnt: U32, +eg: {True{} == U32.is_gt(cnt, 0) : Bool}) -> {Nat.sub(8n, U32.to_nat(cnt)) == padb(U32.to_nat(cnt)) : Nat}:
  padb.go(U32.to_nat(cnt), Equal.trans(Bool, True{}, U32.is_gt(cnt, 0), Cmp.is_gt(Nat.cmp(U32.to_nat(cnt), U32.to_nat(0))), eg, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), U32.cmp(cnt, 0), Nat.cmp(U32.to_nat(cnt), U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(cnt), U32.to_nat(0)), U32.cmp(cnt, 0), Arr.BP.U.cmp(cnt, 0)))))

# the ended history's bits: the writer's, then zeros to the byte
def END.bits(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, g: Bool, +eg: {g == U32.is_gt(cnt, 0) : Bool}, +h8: {Nat.is_lt(U32.to_nat(cnt), 8n) == True{} : Bool}, +hz: {allf(U.drop(U32.to_nat(cnt), U.ub(buf))) == True{} : Bool}) -> {hb(endh(d0, h, C, p, buf, g)) == S.app(view(h, buf, cnt), S.zeros(padb(U32.to_nat(cnt)))) : List<&2, Bool>}:
  match g:
    case True{}:
      +c = U32.to_nat(cnt)
      +Wb = U.ub(buf)
      +r = Nat.sub(8n, c)
      +h32 = Arr.BP.lt.trans(c, 8n, 32n, h8, {==})
      +ez = wi.zeros(cnt, buf, h32, hz)
      +hc8 = add.sub(c, 8n, Sk.le.nlt(c, 8n, Arr.V.Lt.succ(c, 8n, h8)))
            +t1 = Equal.trans(List<&2, Bool>, U.take(8n, Wb), U.take(Nat.add(c, r), Wb), S.app(U.take(c, Wb), U.take(r, U.drop(c, Wb))), Equal.cong(Nat, List<&2, Bool>, z => U.take(z, Wb), 8n, Nat.add(c, r), Equal.sym(Nat, Nat.add(c, r), 8n, hc8)), Equal.sym(List<&2, Bool>, S.app(U.take(c, Wb), U.take(r, U.drop(c, Wb))), U.take(Nat.add(c, r), Wb), U.take.split(c, r, Wb)))
      +t2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(U.take(c, Wb), U.take(r, l)), U.drop(c, Wb), S.zeros(Nat.sub(32n, c)), ez)
      +t3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(U.take(c, Wb), l), U.take(r, S.zeros(Nat.sub(32n, c))), S.zeros(r), take.zeros2(r, Nat.sub(32n, c), sub.le(c, h8)))
      +hp = padb.r(cnt, eg)
      Equal.trans(List<&2, Bool>, S.app(hb(Sk.rmH(d0, h, C, (p + 1 : U32))), U.wbits(8n, By.byte0(buf))), S.app(hb(h), U.take(8n, Wb)), S.app(view(h, buf, cnt), S.zeros(padb(c))),
        Equal.trans(List<&2, Bool>, S.app(hb(Sk.rmH(d0, h, C, (p + 1 : U32))), U.wbits(8n, By.byte0(buf))), S.app(hb(h), U.wbits(8n, By.byte0(buf))), S.app(hb(h), U.take(8n, Wb)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, U.wbits(8n, By.byte0(buf))), hb(Sk.rmH(d0, h, C, (p + 1 : U32))), hb(h), hb.rm(d0, h, C, (p + 1 : U32))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(hb(h), l), U.wbits(8n, By.byte0(buf)), U.take(8n, Wb), byte0.take(buf))),
        Equal.trans(List<&2, Bool>, S.app(hb(h), U.take(8n, Wb)), S.app(hb(h), S.app(U.take(c, Wb), S.zeros(r))), S.app(view(h, buf, cnt), S.zeros(padb(c))),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(hb(h), l), U.take(8n, Wb), S.app(U.take(c, Wb), S.zeros(r)), Equal.trans(List<&2, Bool>, U.take(8n, Wb), S.app(U.take(c, Wb), U.take(r, U.drop(c, Wb))), S.app(U.take(c, Wb), S.zeros(r)), t1, Equal.trans(List<&2, Bool>, S.app(U.take(c, Wb), U.take(r, U.drop(c, Wb))), S.app(U.take(c, Wb), U.take(r, S.zeros(Nat.sub(32n, c)))), S.app(U.take(c, Wb), S.zeros(r)), t2, t3))),
          Equal.trans(List<&2, Bool>, S.app(hb(h), S.app(U.take(c, Wb), S.zeros(r))), S.app(view(h, buf, cnt), S.zeros(r)), S.app(view(h, buf, cnt), S.zeros(padb(c))), Equal.sym(List<&2, Bool>, S.app(view(h, buf, cnt), S.zeros(r)), S.app(hb(h), S.app(U.take(c, Wb), S.zeros(r))), U.app.assoc(hb(h), U.take(c, Wb), S.zeros(r))), Equal.cong(Nat, List<&2, Bool>, z => S.app(view(h, buf, cnt), S.zeros(z)), r, padb(c), hp))))
    case False{}:
      +e0 = gt0(cnt, eg)
      +ev = Equal.cong(Nat, List<&2, Bool>, z => S.app(S.app(hb(h), U.take(z, U.ub(buf))), S.zeros(padb(z))), U32.to_nat(cnt), 0n, e0)
      Equal.sym(List<&2, Bool>, S.app(view(h, buf, cnt), S.zeros(padb(U32.to_nat(cnt)))), hb(h), Equal.trans(List<&2, Bool>, S.app(view(h, buf, cnt), S.zeros(padb(U32.to_nat(cnt)))), S.app(S.app(hb(h), []), []), hb(h), ev, Equal.trans(List<&2, Bool>, S.app(S.app(hb(h), []), []), S.app(hb(h), []), hb(h), U.app.nil(S.app(hb(h), [])), U.app.nil(hb(h)))))

# Reading the stream back
# -----------------------

def bv.take(+B: Word(8n)) -> {U.take(8n, U.ub(Sk.bv(B))) == U.wbits(8n, B) : List<&2, Bool>}:
  match B:
    case WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WNil{}}}}}}}}}:
      {==}

def bv.bits(+B: Word(8n)) -> {S.bitsn(8n, U32.and(Sk.bv(B), 255)) == U.wbits(8n, B) : List<&2, Bool>}:
  +e1 = Equal.cong(U32, List<&2, Bool>, x => S.bitsn(8n, x), U32.and(Sk.bv(B), 255), Sk.bv(B), By.get0(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)))
  Equal.trans(List<&2, Bool>, S.bitsn(8n, U32.and(Sk.bv(B), 255)), S.bitsn(8n, Sk.bv(B)), U.wbits(8n, B), e1, Equal.trans(List<&2, Bool>, S.bitsn(8n, Sk.bv(B)), U.take(8n, U.ub(Sk.bv(B))), U.wbits(8n, B), U.bitsn.take(8n, Sk.bv(B), {==}), bv.take(B)))

# the bytes read back from a history are its bits
def bbits.hb(+h: List<&2, Sk.SEv>, +acc: List<&2, U32>) -> {S.bbits(Lk.RM(Sk.hrs(h), acc)) == S.app(hb(h), S.bbits(acc)) : List<&2, Bool>}:
  match h:
    case Nil{}:
      {==}
    case Con{Sk.EvB{+B}, +t}:
      +x = U32.and(Sk.bv(B), 255)
      Equal.trans(List<&2, Bool>, S.bbits(Lk.RM(Sk.hrs(t), Con{x, acc})), S.app(hb(t), S.app(S.bitsn(8n, x), S.bbits(acc))), S.app(S.app(hb(t), U.wbits(8n, B)), S.bbits(acc)),
        bbits.hb(t, Con{x, acc}),
        Equal.trans(List<&2, Bool>, S.app(hb(t), S.app(S.bitsn(8n, x), S.bbits(acc))), S.app(hb(t), S.app(U.wbits(8n, B), S.bbits(acc))), S.app(S.app(hb(t), U.wbits(8n, B)), S.bbits(acc)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(hb(t), S.app(l, S.bbits(acc))), S.bitsn(8n, x), U.wbits(8n, B), bv.bits(B)),
          Equal.sym(List<&2, Bool>, S.app(S.app(hb(t), U.wbits(8n, B)), S.bbits(acc)), S.app(hb(t), S.app(U.wbits(8n, B), S.bbits(acc))), U.app.assoc(hb(t), U.wbits(8n, B), S.bbits(acc)))))
    case Con{Sk.EvG{}, +t}:
      bbits.hb(t, acc)

# a Sink of the model read back, as bits
def sink.bits(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}) -> {S.bbits(BL.sink_onto(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, [])) == hb(h) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bbits(BL.sink_onto(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, [])), S.bbits(Lk.RM(Sk.hrs(h), [])), hb(h),
    Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.bbits(l), BL.sink_onto(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, []), Lk.RM(Sk.hrs(h), []), Sr.sink.read(d0, h, C, p, dm, hi, hdm32)),
    Equal.trans(List<&2, Bool>, S.bbits(Lk.RM(Sk.hrs(h), [])), S.app(hb(h), []), hb(h), bbits.hb(h, []), U.app.nil(hb(h))))

# the flushes leave room: n bytes of slack covered them
def FL.sl(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, m: Bool, +B: Nat, +hs: {Nat.is_lt(Nat.add(n, Nat.add(16n, Sk.hn(h))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(afl(n, d0, AW{h, C, p, buf, cnt}, m)))), B) == True{} : Bool}:
  match n m:
    case 0n m:
      hs
    case 1n+q False{}:
      Sk.lt.k(1n+q, Nat.add(16n, Sk.hn(h)), B, hs)
    case 1n+(+q) True{}:
      FL.sl(q, d0, Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8), B, step.slack(d0, h, C, p, q, B, hs, By.byte0(buf)))

def END.inv(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, g: Bool) -> {Sk.inv(d0, endh(d0, h, C, p, buf, g), endC(C, p, g), endp(p, g), dm) == True{} : Bool}:
  match g:
    case True{}:
      Sk.put_byte.inv(d0, h, C, p, dm, By.byte0(buf), hi, hdm30, hB)
    case False{}:
      hi

# bw_end of a drained writer, read back
def ENDA(+d0: Nat, +a: AW, +more: Bool, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +h8: {Nat.is_lt(U32.to_nat(aw.cnt(a)), 8n) == True{} : Bool}) -> {S.bbits(BL.sink_onto(D.bw_end(real(d0, a, more)), [])) == S.app(aw.view(a), S.zeros(padb(U32.to_nat(aw.cnt(a))))) : List<&2, Bool>}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      +g = U32.is_gt(cnt, 0)
      +hi = wi.inv(d0, h, C, p, buf, cnt, dm, hw)
      +hdm32 = Sk.lt.k(2n, dm, 32n, hdm30)
      Equal.trans(List<&2, Bool>, S.bbits(BL.sink_onto(D.bw_end(real(d0, AW{h, C, p, buf, cnt}, more)), [])), hb(endh(d0, h, C, p, buf, g)), S.app(view(h, buf, cnt), S.zeros(padb(U32.to_nat(cnt)))),
        Equal.trans(List<&2, Bool>, S.bbits(BL.sink_onto(D.bw_end(real(d0, AW{h, C, p, buf, cnt}, more)), [])), S.bbits(BL.sink_onto(Words.Sink{Arr.AR.toArr(Sk.tree(d0, endh(d0, h, C, p, buf, g))), endC(C, p, g), endp(p, g)}, [])), hb(endh(d0, h, C, p, buf, g)),
          Equal.cong(Words.Sink, List<&2, Bool>, s => S.bbits(BL.sink_onto(s, [])), D.bw_end(real(d0, AW{h, C, p, buf, cnt}, more)), Words.Sink{Arr.AR.toArr(Sk.tree(d0, endh(d0, h, C, p, buf, g))), endC(C, p, g), endp(p, g)}, END.ok(d0, h, C, p, buf, cnt, more, dm, hi, hdm30, hB, g, {==})),
          sink.bits(d0, endh(d0, h, C, p, buf, g), endC(C, p, g), endp(p, g), dm, END.inv(d0, h, C, p, buf, dm, hi, hdm30, hB, g), hdm32)),
        END.bits(d0, h, C, p, buf, cnt, g, {==}, h8, wi.z(d0, h, C, p, buf, cnt, dm, hw)))

# bw_fin: the stream's bytes read back are the writer's bits, then zeros to
# the byte
def FIN(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}) -> {S.bbits(BL.sink_onto(D.bw_fin(real(d0, AW{h, C, p, buf, cnt}, more)), [])) == S.app(view(h, buf, cnt), S.zeros(padb(U32.to_nat(aw.cnt(drain(d0, AW{h, C, p, buf, cnt})))))) : List<&2, Bool>}:
  +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
  +a : AW = AW{h, C, p, buf, cnt}
  +m : Bool = U32.is_ge(cnt, 8)
  +a2 : AW = drain(d0, a)
  +d1 = DR.ok(d0, h, C, p, buf, cnt, more, dm, wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, hs, hc32)
  +en = ENDA(d0, a2, False{}, dm, FL.wi(4n, d0, h, C, p, buf, cnt, m, {==}, dm, hw, hdm30, hs), hdm30, FL.sl(4n, d0, h, C, p, buf, cnt, m, Lk.Bd(dm), hs), FL.small(4n, d0, h, C, p, buf, cnt, m, {==}, hc32))
  +vw = FL.vw(4n, d0, h, C, p, buf, cnt, m, {==}, dm, hw, hdm30, hs)
  Equal.trans(List<&2, Bool>, S.bbits(BL.sink_onto(D.bw_end(D.bw_drain(real(d0, a, more))), [])), S.bbits(BL.sink_onto(D.bw_end(real(d0, a2, False{})), [])), S.app(view(h, buf, cnt), S.zeros(padb(U32.to_nat(aw.cnt(a2))))),
    Equal.cong(D.Bw, List<&2, Bool>, s => S.bbits(BL.sink_onto(D.bw_end(s), [])), D.bw_drain(real(d0, a, more)), real(d0, a2, False{}), d1),
    Equal.trans(List<&2, Bool>, S.bbits(BL.sink_onto(D.bw_end(real(d0, a2, False{})), [])), S.app(aw.view(a2), S.zeros(padb(U32.to_nat(aw.cnt(a2))))), S.app(view(h, buf, cnt), S.zeros(padb(U32.to_nat(aw.cnt(a2))))), en,
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.zeros(padb(U32.to_nat(aw.cnt(a2))))), aw.view(a2), view(h, buf, cnt), vw)))

# Putting bits
# ------------

# bw_put on the model; f says whether a word fills
def aput(+d0: Nat, +a: AW, +v: U32, +k: U32, f: Bool) -> AW:
  match a f:
    case AW{+h, +C, +p, +buf, +cnt} False{}:
      AW{h, C, p, U32.or(buf, U32.shln(v, U32.to_nat(cnt))), (cnt + k : U32)}
    case AW{+h, +C, +p, +buf, +cnt} True{}:
      AW{Ws.W4(U32.or(buf, U32.shln(v, U32.to_nat(cnt))), Sk.rmH(d0, h, C, (p + 4 : U32))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32), U32.shrn(v, U32.to_nat((32 - cnt : U32))), ((cnt + k : U32) - 32 : U32)}

def full(+a: AW, +k: U32) -> Bool:
  U32.is_ge((aw.cnt(a) + k : U32), 32)

def PUT.go(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +v: U32, +k: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, f: Bool, +ef: {U32.is_ge((cnt + k : U32), 32) == f : Bool}) -> {D.bw_put(real(d0, AW{h, C, p, buf, cnt}, more), v, k) == real(d0, aput(d0, AW{h, C, p, buf, cnt}, v, k, f), False{}) : D.Bw}:
  match f:
    case False{}:
      put.small(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, buf, cnt, more, v, k, ef)
    case True{}:
      put.big.ok(d0, h, C, p, dm, buf, cnt, more, v, k, ef, hi, hdm30, hB)

# bw_put on the model
def PUT.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +v: U32, +k: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_put(real(d0, AW{h, C, p, buf, cnt}, more), v, k) == real(d0, aput(d0, AW{h, C, p, buf, cnt}, v, k, full(AW{h, C, p, buf, cnt}, k)), False{}) : D.Bw}:
  PUT.go(d0, h, C, p, buf, cnt, more, v, k, dm, hi, hdm30, hB, U32.is_ge((cnt + k : U32), 32), {==})

# Nat glue
def add.cancel(+c: Nat, +x: Nat, +y: Nat, +h: {Nat.add(c, x) == Nat.add(c, y) : Nat}) -> {x == y : Nat}:
  match c:
    case 0n:
      h
    case 1n+(+i):
      add.cancel(i, x, y, Equal.cong(Nat, Nat, z => U.npred(z), 1n+Nat.add(i, x), 1n+Nat.add(i, y), h))

def lt.cancel(+e: Nat, +c: Nat, +g: Nat, +h: {Nat.is_lt(Nat.add(e, c), Nat.add(e, g)) == False{} : Bool}) -> {Nat.is_lt(c, g) == False{} : Bool}:
  match e:
    case 0n:
      h
    case 1n+(+i):
      lt.cancel(i, c, g, h)

# the zero bits of a value with nothing past j, j <= 32
def zeros.of(+x: U32, +j: Nat, +hj: {Nat.is_lt(32n, j) == False{} : Bool}, +hz: {allf(U.drop(j, U.ub(x))) == True{} : Bool}) -> {U.drop(j, U.ub(x)) == S.zeros(Nat.sub(32n, j)) : List<&2, Bool>}:
  +he = add.sub(j, 32n, hj)
  +hl = Equal.trans(Nat, S.blen(U.ub(x)), 32n, Nat.add(j, Nat.sub(32n, j)), U.ub.len(x), Equal.sym(Nat, Nat.add(j, Nat.sub(32n, j)), 32n, he))
  Equal.trans(List<&2, Bool>, U.drop(j, U.ub(x)), S.zeros(S.blen(U.drop(j, U.ub(x)))), S.zeros(Nat.sub(32n, j)), allf.eq(U.drop(j, U.ub(x)), hz),
    Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), S.blen(U.drop(j, U.ub(x))), Nat.sub(32n, j), U.drop.len(j, Nat.sub(32n, j), U.ub(x), hl)))

# a U32 >= comparison with 32 as a Nat one
def ge32(+x: U32, +f: Bool, +ef: {U32.is_ge(x, 32) == f : Bool}) -> {Nat.is_lt(U32.to_nat(x), 32n) == Bool.not(f) : Bool}:
  match f:
    case True{}:
      Sk.not.get(Nat.is_lt(U32.to_nat(x), 32n), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(32))), U32.is_ge(x, 32), True{}, Equal.sym(Bool, U32.is_ge(x, 32), Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(32))), Sk.uge(x, 32)), ef))
    case False{}:
      Nt.not.f(Nat.is_lt(U32.to_nat(x), 32n), Equal.trans(Bool, False{}, U32.is_ge(x, 32), Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(32))), Equal.sym(Bool, U32.is_ge(x, 32), False{}, ef), Sk.uge(x, 32)))

def le.add2(+c: Nat, +j: Nat, +kk: Nat, +h: {Nat.is_lt(j, kk) == False{} : Bool}) -> {Nat.is_lt(Nat.add(c, j), Nat.add(c, kk)) == False{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+i):
      le.add2(i, j, kk, h)

def lt.add.r(+c: Nat, +d: Nat, +k: Nat, +h: {Nat.is_lt(c, d) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, k), Nat.add(d, k)) == True{} : Bool}:
  match c d:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(0n, k), Nat.add(0n, k)) == True{} : Bool}, h)
    case 0n 1n+(+e):
      Sk.lt.addk(e, k)
    case 1n+i 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(1n+i, k), Nat.add(0n, k)) == True{} : Bool}, h)
    case 1n+(+i) 1n+(+e):
      lt.add.r(i, e, k, h)

# c < 32, kk <= 32: c + kk < 64
def lt64(+c: Nat, +kk: Nat, +h1: {Nat.is_lt(c, 32n) == True{} : Bool}, +h2: {Nat.is_lt(32n, kk) == False{} : Bool}) -> {Nat.is_lt(Nat.add(c, kk), 64n) == True{} : Bool}:
  Sk.le.lt(Nat.add(c, kk), Nat.add(c, 32n), 64n, le.add2(c, 32n, kk, h2), lt.add.r(c, 32n, 32n, h1))

def PUT.vw.go(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +v: U32, +k: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hk32: {Nat.is_lt(32n, U32.to_nat(k)) == False{} : Bool}, f: Bool, +ef: {U32.is_ge((cnt + k : U32), 32) == f : Bool}) -> {aw.view(aput(d0, AW{h, C, p, buf, cnt}, v, k, f)) == S.app(view(h, buf, cnt), S.bitsn(U32.to_nat(k), v)) : List<&2, Bool>}:
  match f:
    case False{}:
      +c = U32.to_nat(cnt)
      +kk = U32.to_nat(k)
      +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
      +hs = add.small(cnt, k, lt64(c, kk, hc32, hk32))
      +hl = Equal.trans(Bool, Nat.is_lt(Nat.add(c, kk), 32n), Nat.is_lt(U32.to_nat((cnt + k : U32)), 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(c, kk), U32.to_nat((cnt + k : U32)), Equal.sym(Nat, U32.to_nat((cnt + k : U32)), Nat.add(c, kk), hs)), ge32((cnt + k : U32), False{}, ef))
      +fr = Nat.sub(32n, Nat.add(c, kk))
      +h32 = Equal.trans(Nat, Nat.add(c, Nat.add(kk, fr)), Nat.add(Nat.add(c, kk), fr), 32n, Equal.sym(Nat, Nat.add(Nat.add(c, kk), fr), Nat.add(c, Nat.add(kk, fr)), Arr.C4.Nat.add_assoc(c, kk, fr)), add.sub(Nat.add(c, kk), 32n, Sk.le.nlt(Nat.add(c, kk), 32n, Arr.V.Lt.succ(Nat.add(c, kk), 32n, hl))))
      +es = Equal.trans(Nat, Nat.sub(32n, c), Nat.sub(Nat.add(c, Nat.add(kk, fr)), c), Nat.add(kk, fr), Equal.cong(Nat, Nat, z => Nat.sub(z, c), 32n, Nat.add(c, Nat.add(kk, fr)), Equal.sym(Nat, Nat.add(c, Nat.add(kk, fr)), 32n, h32)), sub.add(c, Nat.add(kk, fr)))
      +hz = Equal.trans(List<&2, Bool>, U.drop(c, U.ub(buf)), S.zeros(Nat.sub(32n, c)), S.zeros(Nat.add(kk, fr)), wi.zeros(cnt, buf, hc32, wi.z(d0, h, C, p, buf, cnt, dm, hw)), Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), Nat.sub(32n, c), Nat.add(kk, fr), es))
      put.small.view(h, buf, cnt, v, k, fr, h32, hz, hs)
    case True{}:
      +c = U32.to_nat(cnt)
      +kk = U32.to_nat(k)
      +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
      +hs = add.small(cnt, k, lt64(c, kk, hc32, hk32))
      +hl = Equal.trans(Bool, Nat.is_lt(Nat.add(c, kk), 32n), Nat.is_lt(U32.to_nat((cnt + k : U32)), 32n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(c, kk), U32.to_nat((cnt + k : U32)), Equal.sym(Nat, U32.to_nat((cnt + k : U32)), Nat.add(c, kk), hs)), ge32((cnt + k : U32), True{}, ef))
      +e = Nat.sub(32n, c)
      +he = add.sub(c, 32n, Sk.le.nlt(c, 32n, Arr.V.Lt.succ(c, 32n, hc32)))
      +g = Nat.sub(Nat.add(c, kk), 32n)
      +hsg = add.sub(32n, Nat.add(c, kk), hl)
      +hk = add.cancel(c, kk, Nat.add(e, g), Equal.trans(Nat, Nat.add(c, kk), Nat.add(32n, g), Nat.add(c, Nat.add(e, g)), Equal.sym(Nat, Nat.add(32n, g), Nat.add(c, kk), hsg), Equal.trans(Nat, Nat.add(32n, g), Nat.add(Nat.add(c, e), g), Nat.add(c, Nat.add(e, g)), Equal.cong(Nat, Nat, z => Nat.add(z, g), 32n, Nat.add(c, e), Equal.sym(Nat, Nat.add(c, e), 32n, he)), Arr.C4.Nat.add_assoc(c, e, g))))
      +hec = Equal.trans(Nat, Nat.add(e, c), Nat.add(c, e), 32n, Arr.C4.Nat.add_comm(e, c), he)
      +hg = lt.cancel(e, c, g, Equal.trans(Bool, Nat.is_lt(Nat.add(e, c), Nat.add(e, g)), Nat.is_lt(32n, kk), False{}, Equal.trans(Bool, Nat.is_lt(Nat.add(e, c), Nat.add(e, g)), Nat.is_lt(32n, Nat.add(e, g)), Nat.is_lt(32n, kk), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(e, g)), Nat.add(e, c), 32n, hec), Equal.cong(Nat, Bool, z => Nat.is_lt(32n, z), Nat.add(e, g), kk, Equal.sym(Nat, kk, Nat.add(e, g), hk))), hk32))
      +hz = wi.zeros(cnt, buf, hc32, wi.z(d0, h, C, p, buf, cnt, dm, hw))
      put.big.view(Sk.rmH(d0, h, C, (p + 4 : U32)), h, hb.rm(d0, h, C, (p + 4 : U32)), buf, cnt, v, k, e, g, he, hk, hg, hz, sub32(cnt, e, he), subk(cnt, k, e, g, he, hk, hs))

# bw_put adds k bits of v to the writer's bits
def PUT.view(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +v: U32, +k: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hk32: {Nat.is_lt(32n, U32.to_nat(k)) == False{} : Bool}) -> {aw.view(aput(d0, AW{h, C, p, buf, cnt}, v, k, full(AW{h, C, p, buf, cnt}, k))) == S.app(view(h, buf, cnt), S.bitsn(U32.to_nat(k), v)) : List<&2, Bool>}:
  PUT.vw.go(d0, h, C, p, buf, cnt, v, k, dm, hw, hk32, U32.is_ge((cnt + k : U32), 32), {==})

def PUT.wi.go(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +v: U32, +k: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hk32: {Nat.is_lt(32n, U32.to_nat(k)) == False{} : Bool}, +hv: {allf(U.drop(U32.to_nat(k), U.ub(v))) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, f: Bool, +ef: {U32.is_ge((cnt + k : U32), 32) == f : Bool}) -> {wi(d0, aput(d0, AW{h, C, p, buf, cnt}, v, k, f), dm) == True{} : Bool}:
  match f:
    case False{}:
      +c = U32.to_nat(cnt)
      +kk = U32.to_nat(k)
      +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
      +hs = add.small(cnt, k, lt64(c, kk, hc32, hk32))
      +hl = Equal.trans(Bool, Nat.is_lt(Nat.add(c, kk), 32n), Nat.is_lt(U32.to_nat((cnt + k : U32)), 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(c, kk), U32.to_nat((cnt + k : U32)), Equal.sym(Nat, U32.to_nat((cnt + k : U32)), Nat.add(c, kk), hs)), ge32((cnt + k : U32), False{}, ef))
      +fr = Nat.sub(32n, Nat.add(c, kk))
      +h32 = Equal.trans(Nat, Nat.add(c, Nat.add(kk, fr)), Nat.add(Nat.add(c, kk), fr), 32n, Equal.sym(Nat, Nat.add(Nat.add(c, kk), fr), Nat.add(c, Nat.add(kk, fr)), Arr.C4.Nat.add_assoc(c, kk, fr)), add.sub(Nat.add(c, kk), 32n, Sk.le.nlt(Nat.add(c, kk), 32n, Arr.V.Lt.succ(Nat.add(c, kk), 32n, hl))))
      +es = Equal.trans(Nat, Nat.sub(32n, c), Nat.sub(Nat.add(c, Nat.add(kk, fr)), c), Nat.add(kk, fr), Equal.cong(Nat, Nat, z => Nat.sub(z, c), 32n, Nat.add(c, Nat.add(kk, fr)), Equal.sym(Nat, Nat.add(c, Nat.add(kk, fr)), 32n, h32)), sub.add(c, Nat.add(kk, fr)))
      +hz = Equal.trans(List<&2, Bool>, U.drop(c, U.ub(buf)), S.zeros(Nat.sub(32n, c)), S.zeros(Nat.add(kk, fr)), wi.zeros(cnt, buf, hc32, wi.z(d0, h, C, p, buf, cnt, dm, hw)), Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), Nat.sub(32n, c), Nat.add(kk, fr), es))
      +h32b = Equal.trans(Nat, Nat.add(kk, Nat.add(fr, c)), Nat.add(c, Nat.add(kk, fr)), 32n, add3(c, kk, fr), h32)
      +ev = Equal.trans(Nat, Nat.sub(32n, kk), Nat.sub(Nat.add(kk, Nat.add(fr, c)), kk), Nat.add(fr, c), Equal.cong(Nat, Nat, z => Nat.sub(z, kk), 32n, Nat.add(kk, Nat.add(fr, c)), Equal.sym(Nat, Nat.add(kk, Nat.add(fr, c)), 32n, h32b)), sub.add(kk, Nat.add(fr, c)))
      +hvz = Equal.trans(List<&2, Bool>, U.drop(kk, U.ub(v)), S.zeros(Nat.sub(32n, kk)), S.zeros(Nat.add(fr, c)), zeros.of(v, kk, hk32, hv), Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), Nat.sub(32n, kk), Nat.add(fr, c), ev))
      +zs = put.small.zero(buf, cnt, v, k, fr, h32, hz, hvz, hs)
      wi.mk(d0, h, C, p, U32.or(buf, U32.shln(v, c)), (cnt + k : U32), dm, wi.inv(d0, h, C, p, buf, cnt, dm, hw), Equal.trans(Bool, Nat.is_lt(U32.to_nat((cnt + k : U32)), 32n), Nat.is_lt(Nat.add(c, kk), 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), U32.to_nat((cnt + k : U32)), Nat.add(c, kk), hs), hl), allf.mk(U.drop(U32.to_nat((cnt + k : U32)), U.ub(U32.or(buf, U32.shln(v, c)))), fr, zs))
    case True{}:
      +c = U32.to_nat(cnt)
      +kk = U32.to_nat(k)
      +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
      +hs = add.small(cnt, k, lt64(c, kk, hc32, hk32))
      +hl = Equal.trans(Bool, Nat.is_lt(Nat.add(c, kk), 32n), Nat.is_lt(U32.to_nat((cnt + k : U32)), 32n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(c, kk), U32.to_nat((cnt + k : U32)), Equal.sym(Nat, U32.to_nat((cnt + k : U32)), Nat.add(c, kk), hs)), ge32((cnt + k : U32), True{}, ef))
      +e = Nat.sub(32n, c)
      +he = add.sub(c, 32n, Sk.le.nlt(c, 32n, Arr.V.Lt.succ(c, 32n, hc32)))
      +g = Nat.sub(Nat.add(c, kk), 32n)
      +hsg = add.sub(32n, Nat.add(c, kk), hl)
      +hk = add.cancel(c, kk, Nat.add(e, g), Equal.trans(Nat, Nat.add(c, kk), Nat.add(32n, g), Nat.add(c, Nat.add(e, g)), Equal.sym(Nat, Nat.add(32n, g), Nat.add(c, kk), hsg), Equal.trans(Nat, Nat.add(32n, g), Nat.add(Nat.add(c, e), g), Nat.add(c, Nat.add(e, g)), Equal.cong(Nat, Nat, z => Nat.add(z, g), 32n, Nat.add(c, e), Equal.sym(Nat, Nat.add(c, e), 32n, he)), Arr.C4.Nat.add_assoc(c, e, g))))
      +hec = Equal.trans(Nat, Nat.add(e, c), Nat.add(c, e), 32n, Arr.C4.Nat.add_comm(e, c), he)
      +hg = lt.cancel(e, c, g, Equal.trans(Bool, Nat.is_lt(Nat.add(e, c), Nat.add(e, g)), Nat.is_lt(32n, kk), False{}, Equal.trans(Bool, Nat.is_lt(Nat.add(e, c), Nat.add(e, g)), Nat.is_lt(32n, Nat.add(e, g)), Nat.is_lt(32n, kk), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(e, g)), Nat.add(e, c), 32n, hec), Equal.cong(Nat, Bool, z => Nat.is_lt(32n, z), Nat.add(e, g), kk, Equal.sym(Nat, kk, Nat.add(e, g), hk))), hk32))
      +g1 = subk(cnt, k, e, g, he, hk, hs)
      +e1 = sub32(cnt, e, he)
      +hvz = zeros.of(v, kk, hk32, hv)
      +bz = put.big.zero(v, k, c, e, g, Nat.sub(32n, kk), hec, hk, hg, hvz)
      +nb = U32.shrn(v, U32.to_nat((32 - cnt : U32)))
      +nc = ((cnt + k : U32) - 32 : U32)
      +bz2 = Equal.trans(List<&2, Bool>, U.drop(U32.to_nat(nc), U.ub(nb)), U.drop(g, U.ub(U32.shrn(v, e))), S.zeros(Nat.add(Nat.sub(32n, kk), e)),
        Equal.trans(List<&2, Bool>, U.drop(U32.to_nat(nc), U.ub(nb)), U.drop(g, U.ub(nb)), U.drop(g, U.ub(U32.shrn(v, e))), Equal.cong(Nat, List<&2, Bool>, z => U.drop(z, U.ub(nb)), U32.to_nat(nc), g, g1), Equal.cong(Nat, List<&2, Bool>, z => U.drop(g, U.ub(U32.shrn(v, z))), U32.to_nat((32 - cnt : U32)), e, e1)), bz)
      +hc2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(nc), 32n), Nat.is_lt(g, 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), U32.to_nat(nc), g, g1), Sk.le.lt(g, c, 32n, hg, hc32))
      +pw = Ws.put_word.inv(d0, h, C, p, dm, U32.or(buf, U32.shln(v, c)), wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, hB)
      wi.mk(d0, Ws.W4(U32.or(buf, U32.shln(v, c)), Sk.rmH(d0, h, C, (p + 4 : U32))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32), nb, nc, dm, pw, hc2, allf.mk(U.drop(U32.to_nat(nc), U.ub(nb)), Nat.add(Nat.sub(32n, kk), e), bz2))

# bw_put keeps the writer sound, for k <= 32 and v below 2^k
def PUT.wi(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +v: U32, +k: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hk32: {Nat.is_lt(32n, U32.to_nat(k)) == False{} : Bool}, +hv: {allf(U.drop(U32.to_nat(k), U.ub(v))) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, aput(d0, AW{h, C, p, buf, cnt}, v, k, full(AW{h, C, p, buf, cnt}, k)), dm) == True{} : Bool}:
  PUT.wi.go(d0, h, C, p, buf, cnt, v, k, dm, hw, hk32, hv, hdm30, hB, U32.is_ge((cnt + k : U32), 32), {==})

# Whole bytes and reserving
# -------------------------

def BYTE.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +B: Word(8n), +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_byte(real(d0, AW{h, C, p, buf, cnt}, more), Sk.bv(B)) == real(d0, AW{Con{Sk.EvB{B}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), buf, cnt}, more) : D.Bw}:
  Equal.cong(Words.Sink, D.Bw, s => D.Bw{s, buf, cnt, more}, Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, Sk.bv(B)), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Con{Sk.EvB{B}, Sk.rmH(d0, h, C, (p + 1 : U32))})), Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32)}, Sk.put_byte.ok(d0, h, C, p, dm, B, hi, hdm30, hB))

def bv.bitsn(+B: Word(8n)) -> {S.bitsn(8n, Sk.bv(B)) == U.wbits(8n, B) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(8n, Sk.bv(B)), U.take(8n, U.ub(Sk.bv(B))), U.wbits(8n, B), U.bitsn.take(8n, Sk.bv(B), {==}), bv.take(B))

# with no bits waiting, a byte adds its 8 bits
def BYTE.view(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +B: Word(8n), +hc0: {U32.to_nat(cnt) == 0n : Nat}) -> {aw.view(AW{Con{Sk.EvB{B}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), buf, cnt}) == S.app(view(h, buf, cnt), S.bitsn(8n, Sk.bv(B))) : List<&2, Bool>}:
  +H2 = Sk.rmH(d0, h, C, (p + 1 : U32))
  +L = S.app(S.app(hb(h), U.wbits(8n, B)), U.take(U32.to_nat(cnt), U.ub(buf)))
  +R = S.app(S.app(hb(h), U.take(U32.to_nat(cnt), U.ub(buf))), U.wbits(8n, B))
  +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.app(l, U.wbits(8n, B)), U.take(U32.to_nat(cnt), U.ub(buf))), hb(H2), hb(h), hb.rm(d0, h, C, (p + 1 : U32)))
  +e2 = Equal.cong(Nat, List<&2, Bool>, z => S.app(S.app(hb(h), U.wbits(8n, B)), U.take(z, U.ub(buf))), U32.to_nat(cnt), 0n, hc0)
  +e3 = Equal.cong(Nat, List<&2, Bool>, z => S.app(S.app(hb(h), U.take(z, U.ub(buf))), U.wbits(8n, B)), U32.to_nat(cnt), 0n, hc0)
  +e4 = Equal.trans(List<&2, Bool>, S.app(S.app(hb(h), U.wbits(8n, B)), []), S.app(hb(h), U.wbits(8n, B)), S.app(S.app(hb(h), []), U.wbits(8n, B)), U.app.nil(S.app(hb(h), U.wbits(8n, B))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, U.wbits(8n, B)), hb(h), S.app(hb(h), []), Equal.sym(List<&2, Bool>, S.app(hb(h), []), hb(h), U.app.nil(hb(h)))))
  Equal.trans(List<&2, Bool>, S.app(S.app(hb(H2), U.wbits(8n, B)), U.take(U32.to_nat(cnt), U.ub(buf))), R, S.app(view(h, buf, cnt), S.bitsn(8n, Sk.bv(B))),
    Equal.trans(List<&2, Bool>, S.app(S.app(hb(H2), U.wbits(8n, B)), U.take(U32.to_nat(cnt), U.ub(buf))), L, R, e1,
      Equal.trans(List<&2, Bool>, L, S.app(S.app(hb(h), U.wbits(8n, B)), []), R, e2, Equal.trans(List<&2, Bool>, S.app(S.app(hb(h), U.wbits(8n, B)), []), S.app(S.app(hb(h), []), U.wbits(8n, B)), R, e4, Equal.sym(List<&2, Bool>, R, S.app(S.app(hb(h), []), U.wbits(8n, B)), e3)))),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(view(h, buf, cnt), l), U.wbits(8n, B), S.bitsn(8n, Sk.bv(B)), Equal.sym(List<&2, Bool>, S.bitsn(8n, Sk.bv(B)), U.wbits(8n, B), bv.bitsn(B))))

def BYTE.wi(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +B: Word(8n), +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, AW{Con{Sk.EvB{B}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), buf, cnt}, dm) == True{} : Bool}:
  wi.mk(d0, Con{Sk.EvB{B}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), buf, cnt, dm, Sk.put_byte.inv(d0, h, C, p, dm, B, wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, hB), wi.cnt(d0, h, C, p, buf, cnt, dm, hw), wi.z(d0, h, C, p, buf, cnt, dm, hw))

# bw_reserve: room for n more bytes, the bits unchanged
def RES.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +n: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Sk.room.N((p + n : U32)))) == False{} : Bool}) -> {D.bw_reserve(real(d0, AW{h, C, p, buf, cnt}, more), n) == real(d0, AW{Sk.rmH(d0, h, C, (p + n : U32)), Sk.rmC(C, (p + n : U32)), p, buf, cnt}, more) : D.Bw}:
  Equal.cong(Words.Sink, D.Bw, s => D.Bw{s, buf, cnt, more}, Words.ob_room(Arr.AR.toArr(Sk.tree(d0, h)), C, p, (p + n : U32)), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Sk.rmH(d0, h, C, (p + n : U32)))), Sk.rmC(C, (p + n : U32)), p}, Sk.RM(d0, h, C, p, (p + n : U32), dm, hi, hdm32, hneed))

def RES.view(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +n: U32) -> {aw.view(AW{Sk.rmH(d0, h, C, (p + n : U32)), Sk.rmC(C, (p + n : U32)), p, buf, cnt}) == view(h, buf, cnt) : List<&2, Bool>}:
  Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, U.take(U32.to_nat(cnt), U.ub(buf))), hb(Sk.rmH(d0, h, C, (p + n : U32))), hb(h), hb.rm(d0, h, C, (p + n : U32)))

def RES.wi(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +n: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Sk.room.N((p + n : U32)))) == False{} : Bool}) -> {wi(d0, AW{Sk.rmH(d0, h, C, (p + n : U32)), Sk.rmC(C, (p + n : U32)), p, buf, cnt}, dm) == True{} : Bool}:
  wi.mk(d0, Sk.rmH(d0, h, C, (p + n : U32)), Sk.rmC(C, (p + n : U32)), p, buf, cnt, dm, Sk.RM.inv(d0, h, C, p, (p + n : U32), dm, wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm32, hneed), wi.cnt(d0, h, C, p, buf, cnt, dm, hw), wi.z(d0, h, C, p, buf, cnt, dm, hw))

# Aligning
# --------

# double t is never 1 + double x
def dbl.odd(+t: Nat, +x: Nat, e: {Nat.double(t) == 1n+Nat.double(x) : Nat}) -> Empty:
  match t x:
    case 0n x:
      U.clash0(Empty, Nat.double(x), e)
    case 1n+i 0n:
      U.clash0(Empty, Nat.double(i), Equal.sym(Nat, 1n+Nat.double(i), 0n, Equal.cong(Nat, Nat, z => U.npred(z), 2n+Nat.double(i), 1n, e)))
    case 1n+(+i) 1n+(+j):
      dbl.odd(i, j, Equal.cong(Nat, Nat, z => U.npred(U.npred(z)), 2n+Nat.double(i), 3n+Nat.double(j), e))

def winj(+n: Nat, +a: Word(n), +b: Word(n), +e: {Word.to_nat(n, a) == Word.to_nat(n, b) : Nat}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, s, t, winj(p, s, t, Arr.AR.dbl.inj(Word.to_nat(p, s), Word.to_nat(p, t), e)))
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, s, t, winj(p, s, t, Arr.AR.dbl.inj(Word.to_nat(p, s), Word.to_nat(p, t), Equal.cong(Nat, Nat, z => U.npred(z), 1n+Nat.double(Word.to_nat(p, s)), 1n+Nat.double(Word.to_nat(p, t)), e))))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t}:
      Empty.absurd({WCon{False{}, s} == WCon{True{}, t} : Word(1n+p)}, dbl.odd(Word.to_nat(p, s), Word.to_nat(p, t), e))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t}:
      Empty.absurd({WCon{True{}, s} == WCon{False{}, t} : Word(1n+p)}, dbl.odd(Word.to_nat(p, t), Word.to_nat(p, s), Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, s)), Nat.double(Word.to_nat(p, t)), e)))

def uinj(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, winj(32n, x, y, e))

# the zero bits to the next byte
def pad8(+c: Nat) -> Nat:
  match c:
    case 0n:
      0n
    case 1n:
      7n
    case 2n:
      6n
    case 3n:
      5n
    case 4n:
      4n
    case 5n:
      3n
    case 6n:
      2n
    case 7n:
      1n
    case 8n+(+x):
      pad8(x)


def alignk.go(+cnt: U32, +c: Nat, +hc: {U32.to_nat(cnt) == c : Nat}, +h32: {Nat.is_lt(c, 32n) == True{} : Bool}) -> {U32.to_nat(((8 - cnt % 8) % 8 : U32)) == pad8(c) : Nat}:
  match c:
    case 0n:
      %Equal.sym(U32, cnt, 0, uinj(cnt, 0, Equal.trans(Nat, U32.to_nat(cnt), 0n, U32.to_nat(0), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(0n) : Nat}
      {==}
    case 1n:
      %Equal.sym(U32, cnt, 1, uinj(cnt, 1, Equal.trans(Nat, U32.to_nat(cnt), 1n, U32.to_nat(1), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(1n) : Nat}
      {==}
    case 2n:
      %Equal.sym(U32, cnt, 2, uinj(cnt, 2, Equal.trans(Nat, U32.to_nat(cnt), 2n, U32.to_nat(2), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(2n) : Nat}
      {==}
    case 3n:
      %Equal.sym(U32, cnt, 3, uinj(cnt, 3, Equal.trans(Nat, U32.to_nat(cnt), 3n, U32.to_nat(3), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(3n) : Nat}
      {==}
    case 4n:
      %Equal.sym(U32, cnt, 4, uinj(cnt, 4, Equal.trans(Nat, U32.to_nat(cnt), 4n, U32.to_nat(4), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(4n) : Nat}
      {==}
    case 5n:
      %Equal.sym(U32, cnt, 5, uinj(cnt, 5, Equal.trans(Nat, U32.to_nat(cnt), 5n, U32.to_nat(5), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(5n) : Nat}
      {==}
    case 6n:
      %Equal.sym(U32, cnt, 6, uinj(cnt, 6, Equal.trans(Nat, U32.to_nat(cnt), 6n, U32.to_nat(6), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(6n) : Nat}
      {==}
    case 7n:
      %Equal.sym(U32, cnt, 7, uinj(cnt, 7, Equal.trans(Nat, U32.to_nat(cnt), 7n, U32.to_nat(7), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(7n) : Nat}
      {==}
    case 8n:
      %Equal.sym(U32, cnt, 8, uinj(cnt, 8, Equal.trans(Nat, U32.to_nat(cnt), 8n, U32.to_nat(8), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(8n) : Nat}
      {==}
    case 9n:
      %Equal.sym(U32, cnt, 9, uinj(cnt, 9, Equal.trans(Nat, U32.to_nat(cnt), 9n, U32.to_nat(9), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(9n) : Nat}
      {==}
    case 10n:
      %Equal.sym(U32, cnt, 10, uinj(cnt, 10, Equal.trans(Nat, U32.to_nat(cnt), 10n, U32.to_nat(10), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(10n) : Nat}
      {==}
    case 11n:
      %Equal.sym(U32, cnt, 11, uinj(cnt, 11, Equal.trans(Nat, U32.to_nat(cnt), 11n, U32.to_nat(11), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(11n) : Nat}
      {==}
    case 12n:
      %Equal.sym(U32, cnt, 12, uinj(cnt, 12, Equal.trans(Nat, U32.to_nat(cnt), 12n, U32.to_nat(12), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(12n) : Nat}
      {==}
    case 13n:
      %Equal.sym(U32, cnt, 13, uinj(cnt, 13, Equal.trans(Nat, U32.to_nat(cnt), 13n, U32.to_nat(13), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(13n) : Nat}
      {==}
    case 14n:
      %Equal.sym(U32, cnt, 14, uinj(cnt, 14, Equal.trans(Nat, U32.to_nat(cnt), 14n, U32.to_nat(14), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(14n) : Nat}
      {==}
    case 15n:
      %Equal.sym(U32, cnt, 15, uinj(cnt, 15, Equal.trans(Nat, U32.to_nat(cnt), 15n, U32.to_nat(15), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(15n) : Nat}
      {==}
    case 16n:
      %Equal.sym(U32, cnt, 16, uinj(cnt, 16, Equal.trans(Nat, U32.to_nat(cnt), 16n, U32.to_nat(16), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(16n) : Nat}
      {==}
    case 17n:
      %Equal.sym(U32, cnt, 17, uinj(cnt, 17, Equal.trans(Nat, U32.to_nat(cnt), 17n, U32.to_nat(17), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(17n) : Nat}
      {==}
    case 18n:
      %Equal.sym(U32, cnt, 18, uinj(cnt, 18, Equal.trans(Nat, U32.to_nat(cnt), 18n, U32.to_nat(18), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(18n) : Nat}
      {==}
    case 19n:
      %Equal.sym(U32, cnt, 19, uinj(cnt, 19, Equal.trans(Nat, U32.to_nat(cnt), 19n, U32.to_nat(19), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(19n) : Nat}
      {==}
    case 20n:
      %Equal.sym(U32, cnt, 20, uinj(cnt, 20, Equal.trans(Nat, U32.to_nat(cnt), 20n, U32.to_nat(20), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(20n) : Nat}
      {==}
    case 21n:
      %Equal.sym(U32, cnt, 21, uinj(cnt, 21, Equal.trans(Nat, U32.to_nat(cnt), 21n, U32.to_nat(21), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(21n) : Nat}
      {==}
    case 22n:
      %Equal.sym(U32, cnt, 22, uinj(cnt, 22, Equal.trans(Nat, U32.to_nat(cnt), 22n, U32.to_nat(22), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(22n) : Nat}
      {==}
    case 23n:
      %Equal.sym(U32, cnt, 23, uinj(cnt, 23, Equal.trans(Nat, U32.to_nat(cnt), 23n, U32.to_nat(23), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(23n) : Nat}
      {==}
    case 24n:
      %Equal.sym(U32, cnt, 24, uinj(cnt, 24, Equal.trans(Nat, U32.to_nat(cnt), 24n, U32.to_nat(24), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(24n) : Nat}
      {==}
    case 25n:
      %Equal.sym(U32, cnt, 25, uinj(cnt, 25, Equal.trans(Nat, U32.to_nat(cnt), 25n, U32.to_nat(25), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(25n) : Nat}
      {==}
    case 26n:
      %Equal.sym(U32, cnt, 26, uinj(cnt, 26, Equal.trans(Nat, U32.to_nat(cnt), 26n, U32.to_nat(26), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(26n) : Nat}
      {==}
    case 27n:
      %Equal.sym(U32, cnt, 27, uinj(cnt, 27, Equal.trans(Nat, U32.to_nat(cnt), 27n, U32.to_nat(27), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(27n) : Nat}
      {==}
    case 28n:
      %Equal.sym(U32, cnt, 28, uinj(cnt, 28, Equal.trans(Nat, U32.to_nat(cnt), 28n, U32.to_nat(28), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(28n) : Nat}
      {==}
    case 29n:
      %Equal.sym(U32, cnt, 29, uinj(cnt, 29, Equal.trans(Nat, U32.to_nat(cnt), 29n, U32.to_nat(29), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(29n) : Nat}
      {==}
    case 30n:
      %Equal.sym(U32, cnt, 30, uinj(cnt, 30, Equal.trans(Nat, U32.to_nat(cnt), 30n, U32.to_nat(30), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(30n) : Nat}
      {==}
    case 31n:
      %Equal.sym(U32, cnt, 31, uinj(cnt, 31, Equal.trans(Nat, U32.to_nat(cnt), 31n, U32.to_nat(31), hc, {==}))) : {U32.to_nat(((8 - _ % 8) % 8 : U32)) == pad8(31n) : Nat}
      {==}
    case 32n+x:
      Sk.clash.lt0({U32.to_nat(((8 - cnt % 8) % 8 : U32)) == pad8(32n+x) : Nat}, x, h32)

# bw_align's count, for a count below 32
def alignk(+cnt: U32, +c: Nat, +hc: {U32.to_nat(cnt) == c : Nat}, +h32: {Nat.is_lt(c, 32n) == True{} : Bool}) -> {U32.to_nat(((8 - cnt % 8) % 8 : U32)) == pad8(c) : Nat}:
  alignk.go(cnt, c, hc, h32)

# c rounded up to bytes, in bytes
def al8(+c: Nat) -> Nat:
  match c:
    case 0n:
      0n
    case 1n:
      1n
    case 2n:
      1n
    case 3n:
      1n
    case 4n:
      1n
    case 5n:
      1n
    case 6n:
      1n
    case 7n:
      1n
    case 8n+(+x):
      1n+al8(x)

def cp8(+c: Nat) -> {Nat.add(c, pad8(c)) == d8(al8(c)) : Nat}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+x):
      Equal.cong(Nat, Nat, z => 8n+z, Nat.add(x, pad8(x)), d8(al8(x)), cp8(x))

def pad8.le(+c: Nat) -> {Nat.is_lt(7n, pad8(c)) == False{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+x):
      pad8.le(x)

def ge8.d(+i: Nat) -> {False{} == Nat.is_lt(8n+d8(i), 8n) : Bool}:
  Equal.sym(Bool, Nat.is_lt(8n+d8(i), 8n), False{}, Pk.lt0(d8(i)))

# a count that is 8 j bytes, j <= n, flushes to 0
def FL.zero8(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, m: Bool, +em: {m == U32.is_ge(cnt, 8) : Bool}, +j: Nat, +hj: {U32.to_nat(cnt) == d8(j) : Nat}, +hn: {Nat.is_lt(n, j) == False{} : Bool}) -> {U32.to_nat(aw.cnt(afl(n, d0, AW{h, C, p, buf, cnt}, m))) == 0n : Nat}:
  match n m j:
    case 0n m 0n:
      hj
    case 0n m 1n+i:
      Arr.C1.Bool.clash.tf({U32.to_nat(aw.cnt(afl(0n, d0, AW{h, C, p, buf, cnt}, m))) == 0n : Nat}, hn)
    case 1n+q False{} 0n:
      hj
    case 1n+q False{} 1n+i:
      Arr.C1.Bool.clash.ft({U32.to_nat(cnt) == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(8n+d8(i), 8n), True{}, ge8.d(i), Equal.trans(Bool, Nat.is_lt(8n+d8(i), 8n), Nat.is_lt(U32.to_nat(cnt), 8n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 8n), 8n+d8(i), U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), 8n+d8(i), hj)), ge8.f(cnt, em))))
    case 1n+q True{} 0n:
      Arr.C1.Bool.clash.tf({U32.to_nat(aw.cnt(afl(1n+q, d0, AW{h, C, p, buf, cnt}, True{}))) == 0n : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(U32.to_nat(cnt), 8n), False{}, Equal.trans(Bool, True{}, Nat.is_lt(0n, 8n), Nat.is_lt(U32.to_nat(cnt), 8n), {==}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 8n), 0n, U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), 0n, hj))), ge8.t(cnt, em)))
    case 1n+(+q) True{} 1n+(+i):
      FL.zero8(q, d0, Con{Sk.EvB{By.byte0(buf)}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8), {==}, i, cnt8(cnt, d8(i), hj), hn)

# drain on any abstract writer
def DR.okA(+d0: Nat, +a: AW, +more: Bool, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_drain(real(d0, a, more)) == real(d0, drain(d0, a), False{}) : D.Bw}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      DR.ok(d0, h, C, p, buf, cnt, more, dm, wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, hs, wi.cnt(d0, h, C, p, buf, cnt, dm, hw))

def DR.vwA(+d0: Nat, +a: AW, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {aw.view(drain(d0, a)) == aw.view(a) : List<&2, Bool>}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      FL.vw(4n, d0, h, C, p, buf, cnt, U32.is_ge(cnt, 8), {==}, dm, hw, hdm30, hs)

def DR.wiA(+d0: Nat, +a: AW, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, drain(d0, a), dm) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      FL.wi(4n, d0, h, C, p, buf, cnt, U32.is_ge(cnt, 8), {==}, dm, hw, hdm30, hs)

def DR.slA(+d0: Nat, +a: AW, +B: Nat, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(aw.h(a)))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(drain(d0, a)))), B) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      FL.sl(4n, d0, h, C, p, buf, cnt, U32.is_ge(cnt, 8), B, hs)

def DR.zeroA(+d0: Nat, +a: AW, +j: Nat, +hj: {U32.to_nat(aw.cnt(a)) == d8(j) : Nat}, +hn: {Nat.is_lt(4n, j) == False{} : Bool}) -> {U32.to_nat(aw.cnt(drain(d0, a))) == 0n : Nat}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      FL.zero8(4n, d0, h, C, p, buf, cnt, U32.is_ge(cnt, 8), {==}, j, hj, hn)

def add.s4(+j: Nat, +Z: Nat) -> {Nat.add(j, 4n+Z) == 4n+Nat.add(j, Z) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+(+i):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(i, 4n+Z), 4n+Nat.add(i, Z), add.s4(i, Z))

# the room a put used: at most 4 bytes
def PUT.sl(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +v: U32, +k: U32, +j: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(j, Nat.add(16n, Sk.hn(h)))), B) == True{} : Bool}, f: Bool) -> {Nat.is_lt(Nat.add(j, Nat.add(16n, Sk.hn(aw.h(aput(d0, AW{h, C, p, buf, cnt}, v, k, f))))), B) == True{} : Bool}:
  match f:
    case False{}:
      Sk.lt.k(4n, Nat.add(j, Nat.add(16n, Sk.hn(h))), B, hs)
    case True{}:
      +H2 = Sk.rmH(d0, h, C, (p + 4 : U32))
      +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 4 : U32)))
      +e1 = Equal.trans(Nat, Nat.add(j, Nat.add(16n, 4n+Sk.hn(H2))), Nat.add(j, 4n+Nat.add(16n, Sk.hn(H2))), 4n+Nat.add(j, Nat.add(16n, Sk.hn(H2))), Equal.cong(Nat, Nat, z => Nat.add(j, z), Nat.add(16n, 4n+Sk.hn(H2)), 4n+Nat.add(16n, Sk.hn(H2)), {==}), add.s4(j, Nat.add(16n, Sk.hn(H2))))
      +e2 = Equal.cong(Nat, Nat, z => 4n+Nat.add(j, Nat.add(16n, z)), Sk.hn(H2), Sk.hn(h), eb)
      Equal.trans(Bool, Nat.is_lt(Nat.add(j, Nat.add(16n, 4n+Sk.hn(H2))), B), Nat.is_lt(4n+Nat.add(j, Nat.add(16n, Sk.hn(h))), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(j, Nat.add(16n, 4n+Sk.hn(H2))), 4n+Nat.add(j, Nat.add(16n, Sk.hn(h))), Equal.trans(Nat, Nat.add(j, Nat.add(16n, 4n+Sk.hn(H2))), 4n+Nat.add(j, Nat.add(16n, Sk.hn(H2))), 4n+Nat.add(j, Nat.add(16n, Sk.hn(h))), e1, e2)), hs)

def lt.nlt(+x: Nat, +y: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(y, x) == False{} : Bool}:
  match x y:
    case 0n y:
      Pk.lt0(y)
    case 1n+i 0n:
      Sk.clash.lt0({Nat.is_lt(0n, 1n+i) == False{} : Bool}, 1n+i, h)
    case 1n+(+i) 1n+(+j):
      lt.nlt(i, j, h)

def allf.dz(+n: Nat, +m: Nat) -> {allf(U.drop(n, S.zeros(m))) == True{} : Bool}:
  match n m:
    case 0n m:
      allf.zeros(m)
    case 1n+i 0n:
      {==}
    case 1n+(+i) 1n+(+j):
      allf.dz(i, j)

def bitsn0(+k: Nat) -> {S.bitsn(k, 0) == S.zeros(k) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, S.bitsn(j, 0), S.zeros(j), bitsn0(j))

def al8.le(+c: Nat, +k: Nat, h: {Nat.is_lt(c, d8(k)) == True{} : Bool}) -> {Nat.is_lt(k, al8(c)) == False{} : Bool}:
  match c k:
    case 0n k:
      Pk.lt0(k)
    case 1n 0n:
      Sk.clash.lt0({Nat.is_lt(0n, al8(1n)) == False{} : Bool}, 1n, h)
    case 1n 1n+j:
      Pk.lt0(j)
    case 2n 0n:
      Sk.clash.lt0({Nat.is_lt(0n, al8(2n)) == False{} : Bool}, 2n, h)
    case 2n 1n+j:
      Pk.lt0(j)
    case 3n 0n:
      Sk.clash.lt0({Nat.is_lt(0n, al8(3n)) == False{} : Bool}, 3n, h)
    case 3n 1n+j:
      Pk.lt0(j)
    case 4n 0n:
      Sk.clash.lt0({Nat.is_lt(0n, al8(4n)) == False{} : Bool}, 4n, h)
    case 4n 1n+j:
      Pk.lt0(j)
    case 5n 0n:
      Sk.clash.lt0({Nat.is_lt(0n, al8(5n)) == False{} : Bool}, 5n, h)
    case 5n 1n+j:
      Pk.lt0(j)
    case 6n 0n:
      Sk.clash.lt0({Nat.is_lt(0n, al8(6n)) == False{} : Bool}, 6n, h)
    case 6n 1n+j:
      Pk.lt0(j)
    case 7n 0n:
      Sk.clash.lt0({Nat.is_lt(0n, al8(7n)) == False{} : Bool}, 7n, h)
    case 7n 1n+j:
      Pk.lt0(j)
    case 8n+x 0n:
      Sk.clash.lt0({Nat.is_lt(0n, al8(8n+x)) == False{} : Bool}, 8n+x, h)
    case 8n+(+x) 1n+(+j):
      al8.le(x, j, h)

def d8.full(+m: Nat, h1: {Nat.is_lt(4n, m) == False{} : Bool}, h2: {Nat.is_lt(d8(m), 32n) == False{} : Bool}) -> {d8(m) == 32n : Nat}:
  match m:
    case 0n:
      Arr.C1.Bool.clash.tf({d8(0n) == 32n : Nat}, h2)
    case 1n:
      Arr.C1.Bool.clash.tf({d8(1n) == 32n : Nat}, h2)
    case 2n:
      Arr.C1.Bool.clash.tf({d8(2n) == 32n : Nat}, h2)
    case 3n:
      Arr.C1.Bool.clash.tf({d8(3n) == 32n : Nat}, h2)
    case 4n:
      {==}
    case 5n+x:
      Arr.C1.Bool.clash.tf({d8(5n+x) == 32n : Nat}, h1)

# bw_align's pad
def K(+cnt: U32) -> U32:
  ((8 - cnt % 8) % 8 : U32)

def K.le(+cnt: U32, +hc32: {Nat.is_lt(U32.to_nat(cnt), 32n) == True{} : Bool}) -> {Nat.is_lt(32n, U32.to_nat(K(cnt))) == False{} : Bool}:
  +ek = alignk(cnt, U32.to_nat(cnt), {==}, hc32)
  +h7 = Equal.trans(Bool, Nat.is_lt(7n, U32.to_nat(K(cnt))), Nat.is_lt(7n, pad8(U32.to_nat(cnt))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(7n, z), U32.to_nat(K(cnt)), pad8(U32.to_nat(cnt)), ek), pad8.le(U32.to_nat(cnt)))
  lt.nlt(U32.to_nat(K(cnt)), 32n, Arr.BP.lt.trans(U32.to_nat(K(cnt)), 8n, 32n, Sk.nlt.le(U32.to_nat(K(cnt)), 7n, h7), {==}))

def K.zero(+cnt: U32) -> {allf(U.drop(U32.to_nat(K(cnt)), U.ub(0))) == True{} : Bool}:
  allf.dz(U32.to_nat(K(cnt)), 32n)

def jf(+c: Nat, f: Bool) -> Nat:
  match f:
    case False{}:
      al8(c)
    case True{}:
      0n

# after the pad, the count is a whole number of bytes, at most 4
def AL.hj(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +hc32: {Nat.is_lt(U32.to_nat(cnt), 32n) == True{} : Bool}, f: Bool, +ef: {U32.is_ge((cnt + K(cnt) : U32), 32) == f : Bool}) -> {U32.to_nat(aw.cnt(aput(d0, AW{h, C, p, buf, cnt}, 0, K(cnt), f))) == d8(jf(U32.to_nat(cnt), f)) : Nat}:
  match f:
    case False{}:
        +c = U32.to_nat(cnt)
        +ek = alignk(cnt, c, {==}, hc32)
        +hs = add.small(cnt, K(cnt), lt64(c, U32.to_nat(K(cnt)), hc32, K.le(cnt, hc32)))
        +es = Equal.trans(Nat, U32.to_nat((cnt + K(cnt) : U32)), Nat.add(c, U32.to_nat(K(cnt))), d8(al8(c)), hs, Equal.trans(Nat, Nat.add(c, U32.to_nat(K(cnt))), Nat.add(c, pad8(c)), d8(al8(c)), Equal.cong(Nat, Nat, z => Nat.add(c, z), U32.to_nat(K(cnt)), pad8(c), ek), cp8(c)))
      es
    case True{}:
        +c = U32.to_nat(cnt)
        +ek = alignk(cnt, c, {==}, hc32)
        +hs = add.small(cnt, K(cnt), lt64(c, U32.to_nat(K(cnt)), hc32, K.le(cnt, hc32)))
        +es = Equal.trans(Nat, U32.to_nat((cnt + K(cnt) : U32)), Nat.add(c, U32.to_nat(K(cnt))), d8(al8(c)), hs, Equal.trans(Nat, Nat.add(c, U32.to_nat(K(cnt))), Nat.add(c, pad8(c)), d8(al8(c)), Equal.cong(Nat, Nat, z => Nat.add(c, z), U32.to_nat(K(cnt)), pad8(c), ek), cp8(c)))
      +hl = Equal.trans(Bool, Nat.is_lt(d8(al8(c)), 32n), Nat.is_lt(U32.to_nat((cnt + K(cnt) : U32)), 32n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), d8(al8(c)), U32.to_nat((cnt + K(cnt) : U32)), Equal.sym(Nat, U32.to_nat((cnt + K(cnt) : U32)), d8(al8(c)), es)), ge32((cnt + K(cnt) : U32), True{}, ef))
      +e32 = d8.full(al8(c), al8.le(c, 4n, hc32), hl)
      +hl2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((cnt + K(cnt) : U32)), 32n), Nat.is_lt(32n, 32n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), U32.to_nat((cnt + K(cnt) : U32)), 32n, Equal.trans(Nat, U32.to_nat((cnt + K(cnt) : U32)), d8(al8(c)), 32n, es, e32)), {==})
      Equal.trans(Nat, U32.to_nat(((cnt + K(cnt) : U32) - 32 : U32)), Nat.sub(U32.to_nat((cnt + K(cnt) : U32)), 32n), 0n, Arr.BP.U.sub((cnt + K(cnt) : U32), 32, hl2),
        Equal.trans(Nat, Nat.sub(U32.to_nat((cnt + K(cnt) : U32)), 32n), Nat.sub(32n, 32n), 0n, Equal.cong(Nat, Nat, z => Nat.sub(z, 32n), U32.to_nat((cnt + K(cnt) : U32)), 32n, Equal.trans(Nat, U32.to_nat((cnt + K(cnt) : U32)), d8(al8(c)), 32n, es, e32)), {==}))

# bw_align on the model: the pad, then a drain
def aal(+d0: Nat, +a: AW) -> AW:
  drain(d0, aput(d0, a, 0, K(aw.cnt(a)), full(a, K(aw.cnt(a)))))

def AL.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs8: {Nat.is_lt(Nat.add(8n, Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_align(real(d0, AW{h, C, p, buf, cnt}, more)) == real(d0, aal(d0, AW{h, C, p, buf, cnt}), False{}) : D.Bw}:
  +A : AW = AW{h, C, p, buf, cnt}
  +ap : AW = aput(d0, A, 0, K(cnt), full(A, K(cnt)))
  +hB = Sk.lt.k(8n, Nat.add(16n, Sk.hn(h)), Lk.Bd(dm), hs8)
  +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
  +pu = PUT.ok(d0, h, C, p, buf, cnt, more, 0, K(cnt), dm, wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, hB)
  +pw = PUT.wi(d0, h, C, p, buf, cnt, 0, K(cnt), dm, hw, K.le(cnt, hc32), K.zero(cnt), hdm30, hB)
  +hs4 = PUT.sl(d0, h, C, p, buf, cnt, 0, K(cnt), 4n, Lk.Bd(dm), hs8, full(A, K(cnt)))
  Equal.trans(D.Bw, D.bw_drain(D.bw_put(real(d0, A, more), 0, K(cnt))), D.bw_drain(real(d0, ap, False{})), real(d0, drain(d0, ap), False{}),
    Equal.cong(D.Bw, D.Bw, x => D.bw_drain(x), D.bw_put(real(d0, A, more), 0, K(cnt)), real(d0, ap, False{}), pu),
    DR.okA(d0, ap, False{}, dm, pw, hdm30, hs4))

# its bits: zeros to the next byte
def AL.view(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs8: {Nat.is_lt(Nat.add(8n, Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}) -> {aw.view(aal(d0, AW{h, C, p, buf, cnt})) == S.app(view(h, buf, cnt), S.zeros(pad8(U32.to_nat(cnt)))) : List<&2, Bool>}:
  +A : AW = AW{h, C, p, buf, cnt}
  +ap : AW = aput(d0, A, 0, K(cnt), full(A, K(cnt)))
  +hB = Sk.lt.k(8n, Nat.add(16n, Sk.hn(h)), Lk.Bd(dm), hs8)
  +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
  +pw = PUT.wi(d0, h, C, p, buf, cnt, 0, K(cnt), dm, hw, K.le(cnt, hc32), K.zero(cnt), hdm30, hB)
  +hs4 = PUT.sl(d0, h, C, p, buf, cnt, 0, K(cnt), 4n, Lk.Bd(dm), hs8, full(A, K(cnt)))
  +ez = Equal.trans(List<&2, Bool>, S.bitsn(U32.to_nat(K(cnt)), 0), S.zeros(U32.to_nat(K(cnt))), S.zeros(pad8(U32.to_nat(cnt))), bitsn0(U32.to_nat(K(cnt))), Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), U32.to_nat(K(cnt)), pad8(U32.to_nat(cnt)), alignk(cnt, U32.to_nat(cnt), {==}, hc32)))
  Equal.trans(List<&2, Bool>, aw.view(drain(d0, ap)), aw.view(ap), S.app(view(h, buf, cnt), S.zeros(pad8(U32.to_nat(cnt)))), DR.vwA(d0, ap, dm, pw, hdm30, hs4),
    Equal.trans(List<&2, Bool>, aw.view(ap), S.app(view(h, buf, cnt), S.bitsn(U32.to_nat(K(cnt)), 0)), S.app(view(h, buf, cnt), S.zeros(pad8(U32.to_nat(cnt)))), PUT.view(d0, h, C, p, buf, cnt, 0, K(cnt), dm, hw, K.le(cnt, hc32)),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(view(h, buf, cnt), l), S.bitsn(U32.to_nat(K(cnt)), 0), S.zeros(pad8(U32.to_nat(cnt))), ez)))

def AL.wi(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs8: {Nat.is_lt(Nat.add(8n, Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, aal(d0, AW{h, C, p, buf, cnt}), dm) == True{} : Bool}:
  +A : AW = AW{h, C, p, buf, cnt}
  +hB = Sk.lt.k(8n, Nat.add(16n, Sk.hn(h)), Lk.Bd(dm), hs8)
  +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
  DR.wiA(d0, aput(d0, A, 0, K(cnt), full(A, K(cnt))), dm, PUT.wi(d0, h, C, p, buf, cnt, 0, K(cnt), dm, hw, K.le(cnt, hc32), K.zero(cnt), hdm30, hB), hdm30, PUT.sl(d0, h, C, p, buf, cnt, 0, K(cnt), 4n, Lk.Bd(dm), hs8, full(A, K(cnt))))

def AL.jn(+c: Nat, +hc32: {Nat.is_lt(c, 32n) == True{} : Bool}, f: Bool) -> {Nat.is_lt(4n, jf(c, f)) == False{} : Bool}:
  match f:
    case False{}:
      al8.le(c, 4n, hc32)
    case True{}:
      {==}

# after aligning no bits wait
def AL.cnt(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +dm: Nat, +hw: {wi(d0, AW{h, C, p, buf, cnt}, dm) == True{} : Bool}) -> {U32.to_nat(aw.cnt(aal(d0, AW{h, C, p, buf, cnt}))) == 0n : Nat}:
  +A : AW = AW{h, C, p, buf, cnt}
  +hc32 = wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
  DR.zeroA(d0, aput(d0, A, 0, K(cnt), full(A, K(cnt))), jf(U32.to_nat(cnt), full(A, K(cnt))), AL.hj(d0, h, C, p, buf, cnt, hc32, full(A, K(cnt)), {==}), AL.jn(U32.to_nat(cnt), hc32, full(A, K(cnt))))

# the room left after aligning
def AL.sl(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +B: Nat, +hs8: {Nat.is_lt(Nat.add(8n, Nat.add(16n, Sk.hn(h))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(aal(d0, AW{h, C, p, buf, cnt})))), B) == True{} : Bool}:
  +A : AW = AW{h, C, p, buf, cnt}
  DR.slA(d0, aput(d0, A, 0, K(cnt), full(A, K(cnt))), B, PUT.sl(d0, h, C, p, buf, cnt, 0, K(cnt), 4n, B, hs8, full(A, K(cnt))))

# On any abstract writer
# ----------------------

def aw.C(+a: AW) -> U32:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      C

def aw.p(+a: AW) -> U32:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      p

def aw.buf(+a: AW) -> U32:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      buf

def apA(+d0: Nat, +a: AW, +v: U32, +k: U32) -> AW:
  aput(d0, a, v, k, full(a, k))

def PUTA.ok(+d0: Nat, +a: AW, +more: Bool, +v: U32, +k: U32, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_put(real(d0, a, more), v, k) == real(d0, apA(d0, a, v, k), False{}) : D.Bw}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      PUT.ok(d0, h, C, p, buf, cnt, more, v, k, dm, wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, hB)

def PUTA.view(+d0: Nat, +a: AW, +v: U32, +k: U32, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hk32: {Nat.is_lt(32n, U32.to_nat(k)) == False{} : Bool}) -> {aw.view(apA(d0, a, v, k)) == S.app(aw.view(a), S.bitsn(U32.to_nat(k), v)) : List<&2, Bool>}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      PUT.view(d0, h, C, p, buf, cnt, v, k, dm, hw, hk32)

def PUTA.wi(+d0: Nat, +a: AW, +v: U32, +k: U32, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hk32: {Nat.is_lt(32n, U32.to_nat(k)) == False{} : Bool}, +hv: {allf(U.drop(U32.to_nat(k), U.ub(v))) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, apA(d0, a, v, k), dm) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      PUT.wi(d0, h, C, p, buf, cnt, v, k, dm, hw, hk32, hv, hdm30, hB)

def PUTA.sl(+d0: Nat, +a: AW, +v: U32, +k: U32, +j: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(j, Nat.add(16n, Sk.hn(aw.h(a))))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(j, Nat.add(16n, Sk.hn(aw.h(apA(d0, a, v, k))))), B) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      PUT.sl(d0, h, C, p, buf, cnt, v, k, j, B, hs, full(AW{h, C, p, buf, cnt}, k))

def ALA.ok(+d0: Nat, +a: AW, +more: Bool, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs8: {Nat.is_lt(Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_align(real(d0, a, more)) == real(d0, aal(d0, a), False{}) : D.Bw}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      AL.ok(d0, h, C, p, buf, cnt, more, dm, hw, hdm30, hs8)

def ALA.view(+d0: Nat, +a: AW, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs8: {Nat.is_lt(Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {aw.view(aal(d0, a)) == S.app(aw.view(a), S.zeros(pad8(U32.to_nat(aw.cnt(a))))) : List<&2, Bool>}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      AL.view(d0, h, C, p, buf, cnt, dm, hw, hdm30, hs8)

def ALA.wi(+d0: Nat, +a: AW, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs8: {Nat.is_lt(Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, aal(d0, a), dm) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      AL.wi(d0, h, C, p, buf, cnt, dm, hw, hdm30, hs8)

def ALA.cnt(+d0: Nat, +a: AW, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}) -> {U32.to_nat(aw.cnt(aal(d0, a))) == 0n : Nat}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      AL.cnt(d0, h, C, p, buf, cnt, dm, hw)

def ALA.sl(+d0: Nat, +a: AW, +B: Nat, +hs8: {Nat.is_lt(Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a)))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(aal(d0, a)))), B) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      AL.sl(d0, h, C, p, buf, cnt, B, hs8)

# a whole byte on the model
def abyte(+d0: Nat, +a: AW, +B: Word(8n)) -> AW:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      AW{Con{Sk.EvB{B}, Sk.rmH(d0, h, C, (p + 1 : U32))}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), buf, cnt}

def BYTEA.ok(+d0: Nat, +a: AW, +more: Bool, +B: Word(8n), +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_byte(real(d0, a, more), Sk.bv(B)) == real(d0, abyte(d0, a, B), more) : D.Bw}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      BYTE.ok(d0, h, C, p, buf, cnt, more, B, dm, wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, hB)

def BYTEA.view(+d0: Nat, +a: AW, +B: Word(8n), +hc0: {U32.to_nat(aw.cnt(a)) == 0n : Nat}) -> {aw.view(abyte(d0, a, B)) == S.app(aw.view(a), S.bitsn(8n, Sk.bv(B))) : List<&2, Bool>}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      BYTE.view(d0, h, C, p, buf, cnt, B, hc0)

def BYTEA.wi(+d0: Nat, +a: AW, +B: Word(8n), +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, abyte(d0, a, B), dm) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      BYTE.wi(d0, h, C, p, buf, cnt, B, dm, hw, hdm30, hB)

def BYTEA.cnt(+d0: Nat, +a: AW, +B: Word(8n)) -> {aw.cnt(abyte(d0, a, B)) == aw.cnt(a) : U32}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      {==}

# a byte uses one byte of room
def BYTEA.sl(+d0: Nat, +a: AW, +B: Word(8n), +j: Nat, +X: Nat, +hs: {Nat.is_lt(Nat.add(1n+j, Nat.add(16n, Sk.hn(aw.h(a)))), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(j, Nat.add(16n, Sk.hn(aw.h(abyte(d0, a, B))))), X) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      step.slack(d0, h, C, p, j, X, hs, B)

# Room, with any slack s
# ----------------------

def slack.stepS(+q: Nat, +s: Nat, +X: Nat, +B: Nat, h: {Nat.is_lt(Nat.add(1n+q, Nat.add(s, X)), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(q, Nat.add(s, 1n+X)), B) == True{} : Bool}:
  +eq = Equal.trans(Nat, Nat.add(q, Nat.add(s, 1n+X)), Nat.add(q, 1n+Nat.add(s, X)), 1n+Nat.add(q, Nat.add(s, X)), Equal.cong(Nat, Nat, z => Nat.add(q, z), Nat.add(s, 1n+X), 1n+Nat.add(s, X), Arr.C4.Nat.add_succ(s, X)), Arr.C4.Nat.add_succ(q, Nat.add(s, X)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(q, Nat.add(s, 1n+X)), B), Nat.is_lt(1n+Nat.add(q, Nat.add(s, X)), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(q, Nat.add(s, 1n+X)), 1n+Nat.add(q, Nat.add(s, X)), eq), h)

def FL.slS(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, m: Bool, +s: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(n, Nat.add(s, Sk.hn(h))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(s, Sk.hn(aw.h(afl(n, d0, AW{h, C, p, buf, cnt}, m)))), B) == True{} : Bool}:
  match n m:
    case 0n m:
      hs
    case 1n+q False{}:
      Sk.lt.k(1n+q, Nat.add(s, Sk.hn(h)), B, hs)
    case 1n+(+q) True{}:
      +H2 = Sk.rmH(d0, h, C, (p + 1 : U32))
      +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 1 : U32)))
      +hs2 = Equal.trans(Bool, Nat.is_lt(Nat.add(q, Nat.add(s, 1n+Sk.hn(H2))), B), Nat.is_lt(Nat.add(q, Nat.add(s, 1n+Sk.hn(h))), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(q, Nat.add(s, 1n+z)), B), Sk.hn(H2), Sk.hn(h), eb), slack.stepS(q, s, Sk.hn(h), B, hs))
      FL.slS(q, d0, Con{Sk.EvB{By.byte0(buf)}, H2}, Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32), (buf >> 8n : U32), (cnt - 8 : U32), U32.is_ge((cnt - 8 : U32), 8), s, B, hs2)

def DR.slS(+d0: Nat, +a: AW, +s: Nat, +B: Nat, +hs: {Nat.is_lt(4n+Nat.add(s, Sk.hn(aw.h(a))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(s, Sk.hn(aw.h(drain(d0, a)))), B) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      FL.slS(4n, d0, h, C, p, buf, cnt, U32.is_ge(cnt, 8), s, B, hs)

def PUT.slS(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +v: U32, +k: U32, +s: Nat, +B: Nat, +hs: {Nat.is_lt(4n+Nat.add(s, Sk.hn(h)), B) == True{} : Bool}, f: Bool) -> {Nat.is_lt(Nat.add(s, Sk.hn(aw.h(aput(d0, AW{h, C, p, buf, cnt}, v, k, f)))), B) == True{} : Bool}:
  match f:
    case False{}:
      Sk.lt.k(4n, Nat.add(s, Sk.hn(h)), B, hs)
    case True{}:
      +H2 = Sk.rmH(d0, h, C, (p + 4 : U32))
      +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 4 : U32)))
      +e1 = Equal.trans(Nat, Nat.add(s, 4n+Sk.hn(H2)), 4n+Nat.add(s, Sk.hn(H2)), 4n+Nat.add(s, Sk.hn(h)), add.s4(s, Sk.hn(H2)), Equal.cong(Nat, Nat, z => 4n+Nat.add(s, z), Sk.hn(H2), Sk.hn(h), eb))
      Equal.trans(Bool, Nat.is_lt(Nat.add(s, 4n+Sk.hn(H2)), B), Nat.is_lt(4n+Nat.add(s, Sk.hn(h)), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(s, 4n+Sk.hn(H2)), 4n+Nat.add(s, Sk.hn(h)), e1), hs)

def PUTA.slS(+d0: Nat, +a: AW, +v: U32, +k: U32, +s: Nat, +B: Nat, +hs: {Nat.is_lt(4n+Nat.add(s, Sk.hn(aw.h(a))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(s, Sk.hn(aw.h(apA(d0, a, v, k)))), B) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      PUT.slS(d0, h, C, p, buf, cnt, v, k, s, B, hs, full(AW{h, C, p, buf, cnt}, k))

def ALA.slS(+d0: Nat, +a: AW, +s: Nat, +B: Nat, +hs: {Nat.is_lt(8n+Nat.add(s, Sk.hn(aw.h(a))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(s, Sk.hn(aw.h(aal(d0, a)))), B) == True{} : Bool}:
  DR.slS(d0, apA(d0, a, 0, K(aw.cnt(a))), s, B, PUTA.slS(d0, a, 0, K(aw.cnt(a)), 4n+s, B, hs))

def BYTEA.slS(+d0: Nat, +a: AW, +B: Word(8n), +s: Nat, +X: Nat, +hs: {Nat.is_lt(1n+Nat.add(s, Sk.hn(aw.h(a))), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(s, Sk.hn(aw.h(abyte(d0, a, B)))), X) == True{} : Bool}:
  match a:
    case AW{+h, +C, +p, +buf, +cnt}:
      +H2 = Sk.rmH(d0, h, C, (p + 1 : U32))
      +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 1 : U32)))
      +e1 = Equal.trans(Nat, Nat.add(s, 1n+Sk.hn(H2)), 1n+Nat.add(s, Sk.hn(H2)), 1n+Nat.add(s, Sk.hn(h)), Arr.C4.Nat.add_succ(s, Sk.hn(H2)), Equal.cong(Nat, Nat, z => 1n+Nat.add(s, z), Sk.hn(H2), Sk.hn(h), eb))
      Equal.trans(Bool, Nat.is_lt(Nat.add(s, 1n+Sk.hn(H2)), X), Nat.is_lt(1n+Nat.add(s, Sk.hn(h)), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, X), Nat.add(s, 1n+Sk.hn(H2)), 1n+Nat.add(s, Sk.hn(h)), e1), hs)

# The empty stored block
# ----------------------
# BFINAL 0, BTYPE 00, zeros to the byte, LEN 0, NLEN 65535

def Z8() -> Word(8n):
  Word.zero(8n)

def O8() -> Word(8n):
  By.ones(8n)

def se1(+d0: Nat, +a: AW) -> AW:
  apA(d0, a, 0, 1)

def se2(+d0: Nat, +a: AW) -> AW:
  apA(d0, se1(d0, a), 0, 2)

def se3(+d0: Nat, +a: AW) -> AW:
  aal(d0, se2(d0, a))

def ase(+d0: Nat, +a: AW) -> AW:
  abyte(d0, abyte(d0, abyte(d0, abyte(d0, se3(d0, a), Z8()), Z8()), O8()), O8())

def SE.ok(+d0: Nat, +a: AW, +more: Bool, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {D.stored_empty(real(d0, a, more)) == real(d0, ase(d0, a), False{}) : D.Bw}:
  +B = Lk.Bd(dm)
  +a1 : AW = se1(d0, a)
  +a2 : AW = se2(d0, a)
  +a3 : AW = se3(d0, a)
  +a4 : AW = abyte(d0, a3, Z8())
  +a5 : AW = abyte(d0, a4, Z8())
  +a6 : AW = abyte(d0, a5, O8())
  +s1 = PUTA.slS(d0, a, 0, 1, 32n, B, hs)
  +s2 = PUTA.slS(d0, a1, 0, 2, 28n, B, s1)
  +s3 = ALA.slS(d0, a2, 20n, B, s2)
  +s4 = BYTEA.slS(d0, a3, Z8(), 19n, B, s3)
  +s5 = BYTEA.slS(d0, a4, Z8(), 18n, B, s4)
  +s6 = BYTEA.slS(d0, a5, O8(), 17n, B, s5)
  +w1 = PUTA.wi(d0, a, 0, 1, dm, hw, {==}, {==}, hdm30, Sk.lt.k(20n, Nat.add(16n, Sk.hn(aw.h(a))), B, hs))
  +w2 = PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Sk.lt.k(16n, Nat.add(16n, Sk.hn(aw.h(a1))), B, s1))
  +w3 = ALA.wi(d0, a2, dm, w2, hdm30, Sk.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a2)))), B, s2))
  +w4 = BYTEA.wi(d0, a3, Z8(), dm, w3, hdm30, Sk.lt.k(4n, Nat.add(16n, Sk.hn(aw.h(a3))), B, s3))
  +w5 = BYTEA.wi(d0, a4, Z8(), dm, w4, hdm30, Sk.lt.k(3n, Nat.add(16n, Sk.hn(aw.h(a4))), B, s4))
  +e1 = PUTA.ok(d0, a, more, 0, 1, dm, hw, hdm30, Sk.lt.k(20n, Nat.add(16n, Sk.hn(aw.h(a))), B, hs))
  +e2 = PUTA.ok(d0, a1, False{}, 0, 2, dm, w1, hdm30, Sk.lt.k(16n, Nat.add(16n, Sk.hn(aw.h(a1))), B, s1))
  +e3 = ALA.ok(d0, a2, False{}, dm, w2, hdm30, Sk.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a2)))), B, s2))
  +e4 = BYTEA.ok(d0, a3, False{}, Z8(), dm, w3, hdm30, Sk.lt.k(4n, Nat.add(16n, Sk.hn(aw.h(a3))), B, s3))
  +e5 = BYTEA.ok(d0, a4, False{}, Z8(), dm, w4, hdm30, Sk.lt.k(3n, Nat.add(16n, Sk.hn(aw.h(a4))), B, s4))
  +e6 = BYTEA.ok(d0, a5, False{}, O8(), dm, w5, hdm30, Sk.lt.k(2n, Nat.add(16n, Sk.hn(aw.h(a5))), B, s5))
  +e7 = BYTEA.ok(d0, a6, False{}, O8(), dm, BYTEA.wi(d0, a5, O8(), dm, w5, hdm30, Sk.lt.k(2n, Nat.add(16n, Sk.hn(aw.h(a5))), B, s5)), hdm30, Sk.lt.k(1n, Nat.add(16n, Sk.hn(aw.h(a6))), B, s6))
  +c2 = Equal.trans(D.Bw, D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2), D.bw_put(real(d0, a1, False{}), 0, 2), real(d0, a2, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_put(x, 0, 2), D.bw_put(real(d0, a, more), 0, 1), real(d0, a1, False{}), e1), e2)
  +c3 = Equal.trans(D.Bw, D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), D.bw_align(real(d0, a2, False{})), real(d0, a3, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_align(x), D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2), real(d0, a2, False{}), c2), e3)
  +c4 = Equal.trans(D.Bw, D.bw_byte(D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), 0), D.bw_byte(real(d0, a3, False{}), 0), real(d0, a4, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_byte(x, 0), D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), real(d0, a3, False{}), c3), e4)
  +c5 = Equal.trans(D.Bw, D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), 0), 0), D.bw_byte(real(d0, a4, False{}), 0), real(d0, a5, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_byte(x, 0), D.bw_byte(D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), 0), real(d0, a4, False{}), c4), e5)
  +c6 = Equal.trans(D.Bw, D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), 0), 0), 255), D.bw_byte(real(d0, a5, False{}), 255), real(d0, a6, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_byte(x, 255), D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), 0), 0), real(d0, a5, False{}), c5), e6)
  Equal.trans(D.Bw, D.bw_byte(D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), 0), 0), 255), 255), D.bw_byte(real(d0, a6, False{}), 255), real(d0, abyte(d0, a6, O8()), False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_byte(x, 255), D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(real(d0, a, more), 0, 1), 0, 2)), 0), 0), 255), real(d0, a6, False{}), c6), e7)

# its bits: 0, 00, zeros to the byte, then the bytes 0, 0, 255, 255
def SE.view(+d0: Nat, +a: AW, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {aw.view(ase(d0, a)) == S.app(S.app(S.app(S.app(S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(se2(d0, a)))))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(O8()))), S.bitsn(8n, Sk.bv(O8()))) : List<&2, Bool>}:
  +B = Lk.Bd(dm)
  +a1 : AW = se1(d0, a)
  +a2 : AW = se2(d0, a)
  +a3 : AW = se3(d0, a)
  +a4 : AW = abyte(d0, a3, Z8())
  +a5 : AW = abyte(d0, a4, Z8())
  +a6 : AW = abyte(d0, a5, O8())
  +s1 = PUTA.slS(d0, a, 0, 1, 32n, B, hs)
  +s2 = PUTA.slS(d0, a1, 0, 2, 28n, B, s1)
  +s3 = ALA.slS(d0, a2, 20n, B, s2)
  +s4 = BYTEA.slS(d0, a3, Z8(), 19n, B, s3)
  +s5 = BYTEA.slS(d0, a4, Z8(), 18n, B, s4)
  +s6 = BYTEA.slS(d0, a5, O8(), 17n, B, s5)
  +w1 = PUTA.wi(d0, a, 0, 1, dm, hw, {==}, {==}, hdm30, Sk.lt.k(20n, Nat.add(16n, Sk.hn(aw.h(a))), B, hs))
  +w2 = PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Sk.lt.k(16n, Nat.add(16n, Sk.hn(aw.h(a1))), B, s1))
  +hs8 = Sk.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a2)))), B, s2)
  +w3 = ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = BYTEA.wi(d0, a3, Z8(), dm, w3, hdm30, Sk.lt.k(4n, Nat.add(16n, Sk.hn(aw.h(a3))), B, s3))
  +w5 = BYTEA.wi(d0, a4, Z8(), dm, w4, hdm30, Sk.lt.k(3n, Nat.add(16n, Sk.hn(aw.h(a4))), B, s4))
  +w6 = BYTEA.wi(d0, a5, O8(), dm, w5, hdm30, Sk.lt.k(2n, Nat.add(16n, Sk.hn(aw.h(a5))), B, s5))
  +c3 = ALA.cnt(d0, a2, dm, w2)
  +c4 = Equal.trans(Nat, U32.to_nat(aw.cnt(a4)), U32.to_nat(aw.cnt(a3)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), aw.cnt(a4), aw.cnt(a3), BYTEA.cnt(d0, a3, Z8())), c3)
  +c5 = Equal.trans(Nat, U32.to_nat(aw.cnt(a5)), U32.to_nat(aw.cnt(a4)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), aw.cnt(a5), aw.cnt(a4), BYTEA.cnt(d0, a4, Z8())), c4)
  +c6 = Equal.trans(Nat, U32.to_nat(aw.cnt(a6)), U32.to_nat(aw.cnt(a5)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), aw.cnt(a6), aw.cnt(a5), BYTEA.cnt(d0, a5, O8())), c5)
  Equal.trans(List<&2, Bool>, aw.view(abyte(d0, a6, O8())), S.app(aw.view(a6), S.bitsn(8n, Sk.bv(O8()))), S.app(S.app(S.app(S.app(S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(O8()))), S.bitsn(8n, Sk.bv(O8()))), BYTEA.view(d0, a6, O8(), c6), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(O8()))), aw.view(a6), S.app(S.app(S.app(S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(O8()))), Equal.trans(List<&2, Bool>, aw.view(a6), S.app(aw.view(a5), S.bitsn(8n, Sk.bv(O8()))), S.app(S.app(S.app(S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(O8()))), BYTEA.view(d0, a5, O8(), c5), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(O8()))), aw.view(a5), S.app(S.app(S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(Z8()))), Equal.trans(List<&2, Bool>, aw.view(a5), S.app(aw.view(a4), S.bitsn(8n, Sk.bv(Z8()))), S.app(S.app(S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), S.bitsn(8n, Sk.bv(Z8()))), S.bitsn(8n, Sk.bv(Z8()))), BYTEA.view(d0, a4, Z8(), c4), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(Z8()))), aw.view(a4), S.app(S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), S.bitsn(8n, Sk.bv(Z8()))), Equal.trans(List<&2, Bool>, aw.view(a4), S.app(aw.view(a3), S.bitsn(8n, Sk.bv(Z8()))), S.app(S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), S.bitsn(8n, Sk.bv(Z8()))), BYTEA.view(d0, a3, Z8(), c3), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(Z8()))), aw.view(a3), S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), Equal.trans(List<&2, Bool>, aw.view(a3), S.app(aw.view(a2), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), S.app(S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), ALA.view(d0, a2, dm, w2, hdm30, hs8), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.zeros(pad8(U32.to_nat(aw.cnt(a2))))), aw.view(a2), S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), Equal.trans(List<&2, Bool>, aw.view(a2), S.app(aw.view(a1), S.bitsn(2n, 0)), S.app(S.app(aw.view(a), S.bitsn(1n, 0)), S.bitsn(2n, 0)), PUTA.view(d0, a1, 0, 2, dm, w1, {==}), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(2n, 0)), aw.view(a1), S.app(aw.view(a), S.bitsn(1n, 0)), Equal.trans(List<&2, Bool>, aw.view(a1), S.app(aw.view(a), S.bitsn(1n, 0)), S.app(aw.view(a), S.bitsn(1n, 0)), PUTA.view(d0, a, 0, 1, dm, hw, {==}), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(1n, 0)), aw.view(a), aw.view(a), {==}))))))))))))))

def SE.wi(+d0: Nat, +a: AW, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {wi(d0, ase(d0, a), dm) == True{} : Bool}:
  +B = Lk.Bd(dm)
  +a1 : AW = se1(d0, a)
  +a2 : AW = se2(d0, a)
  +a3 : AW = se3(d0, a)
  +a4 : AW = abyte(d0, a3, Z8())
  +a5 : AW = abyte(d0, a4, Z8())
  +a6 : AW = abyte(d0, a5, O8())
  +s1 = PUTA.slS(d0, a, 0, 1, 32n, B, hs)
  +s2 = PUTA.slS(d0, a1, 0, 2, 28n, B, s1)
  +s3 = ALA.slS(d0, a2, 20n, B, s2)
  +s4 = BYTEA.slS(d0, a3, Z8(), 19n, B, s3)
  +s5 = BYTEA.slS(d0, a4, Z8(), 18n, B, s4)
  +s6 = BYTEA.slS(d0, a5, O8(), 17n, B, s5)
  +w1 = PUTA.wi(d0, a, 0, 1, dm, hw, {==}, {==}, hdm30, Sk.lt.k(20n, Nat.add(16n, Sk.hn(aw.h(a))), B, hs))
  +w2 = PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Sk.lt.k(16n, Nat.add(16n, Sk.hn(aw.h(a1))), B, s1))
  +hs8 = Sk.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a2)))), B, s2)
  +w3 = ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = BYTEA.wi(d0, a3, Z8(), dm, w3, hdm30, Sk.lt.k(4n, Nat.add(16n, Sk.hn(aw.h(a3))), B, s3))
  +w5 = BYTEA.wi(d0, a4, Z8(), dm, w4, hdm30, Sk.lt.k(3n, Nat.add(16n, Sk.hn(aw.h(a4))), B, s4))
  +w6 = BYTEA.wi(d0, a5, O8(), dm, w5, hdm30, Sk.lt.k(2n, Nat.add(16n, Sk.hn(aw.h(a5))), B, s5))
  BYTEA.wi(d0, a6, O8(), dm, w6, hdm30, Sk.lt.k(1n, Nat.add(16n, Sk.hn(aw.h(a6))), B, s6))

def SE.sl(+d0: Nat, +a: AW, +dm: Nat, +hw: {wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, Sk.hn(aw.h(ase(d0, a)))), Lk.Bd(dm)) == True{} : Bool}:
  +B = Lk.Bd(dm)
  +a1 : AW = se1(d0, a)
  +a2 : AW = se2(d0, a)
  +a3 : AW = se3(d0, a)
  +a4 : AW = abyte(d0, a3, Z8())
  +a5 : AW = abyte(d0, a4, Z8())
  +a6 : AW = abyte(d0, a5, O8())
  +s1 = PUTA.slS(d0, a, 0, 1, 32n, B, hs)
  +s2 = PUTA.slS(d0, a1, 0, 2, 28n, B, s1)
  +s3 = ALA.slS(d0, a2, 20n, B, s2)
  +s4 = BYTEA.slS(d0, a3, Z8(), 19n, B, s3)
  +s5 = BYTEA.slS(d0, a4, Z8(), 18n, B, s4)
  +s6 = BYTEA.slS(d0, a5, O8(), 17n, B, s5)
  +w1 = PUTA.wi(d0, a, 0, 1, dm, hw, {==}, {==}, hdm30, Sk.lt.k(20n, Nat.add(16n, Sk.hn(aw.h(a))), B, hs))
  +w2 = PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Sk.lt.k(16n, Nat.add(16n, Sk.hn(aw.h(a1))), B, s1))
  +hs8 = Sk.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(aw.h(a2)))), B, s2)
  +w3 = ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = BYTEA.wi(d0, a3, Z8(), dm, w3, hdm30, Sk.lt.k(4n, Nat.add(16n, Sk.hn(aw.h(a3))), B, s3))
  +w5 = BYTEA.wi(d0, a4, Z8(), dm, w4, hdm30, Sk.lt.k(3n, Nat.add(16n, Sk.hn(aw.h(a4))), B, s4))
  +w6 = BYTEA.wi(d0, a5, O8(), dm, w5, hdm30, Sk.lt.k(2n, Nat.add(16n, Sk.hn(aw.h(a5))), B, s5))
  BYTEA.slS(d0, a6, O8(), 16n, B, s6)

# The empty writer
# ----------------

def INIT.ok() -> {D.Bw{Words.sink_new(), 0, 0, False{}} == real(16n, AW{[], 65536, 0, 0, 0}, False{}) : D.Bw}:
  Equal.cong(Words.Sink, D.Bw, s => D.Bw{s, 0, 0, False{}}, Words.sink_new(), Words.Sink{Arr.AR.toArr(Sk.tree(16n, [])), 65536, 0}, Sr.sink.new())

def INIT.wi(+dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}) -> {wi(16n, AW{[], 65536, 0, 0, 0}, dm) == True{} : Bool}:
  wi.mk(16n, [], 65536, 0, 0, 0, dm, Sr.sink.new.inv(dm, hdm), {==}, {==})

def INIT.view() -> {aw.view(AW{[], 65536, 0, 0, 0}) == [] : List<&2, Bool>}:
  {==}
