# The encoder's bit writer against bit lists (PROOF-PLAN.md, Writer layer).
# A writer is Bw{Sink of history h, buf, cnt, more}; its bits are those of
# the history's bytes, then the low cnt bits of buf.
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./link.bend as Lk
import ./sink.bend as Sk
import ./wsink.bend as Ws
import ./ubits.bend as U
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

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
