# The decoder's top lemma (PROOF-PLAN.md, "Top"): inflate_bytes(z, n) of
# bytes z whose bits are a well-formed stream (then anything) is the
# stream's bytes in order, for n the output length.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# a stream's bits are at least 8 per block
def encF.ge(+fs: List<&2, St.Fb>, +o: Nat) -> {Nat.is_lt(S.blen(St.enc(fs, o)), Ta.d8(Dc.lenF(fs))) == False{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +E = St.encb(fin, o, b)
          +R2 = St.enc(r, Nat.add(o, S.blen(E)))
          +D8 = Nat.add(8n, Ta.d8(Dc.lenF(r)))
          Equal.trans(Bool, Nat.is_lt(S.blen(S.app(E, R2)), D8), Nat.is_lt(Nat.add(S.blen(E), S.blen(R2)), D8), False{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(z, D8), S.blen(S.app(E, R2)), Nat.add(S.blen(E), S.blen(R2)), Ta.blen.app(E, R2)),
            Lk.ge.add2(S.blen(E), S.blen(R2), 8n, Ta.d8(Dc.lenF(r)), Ta.encb.ge(fin, o, b), encF.ge(r, Nat.add(o, S.blen(E)))))

# bytes holding a stream number at least its blocks
def hf.ok(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}) -> {Nat.is_lt(Pk.lenn(z), Dc.lenF(fs)) == False{} : Bool}:
  +A = S.blen(St.enc(fs, 0n))
  +X = S.blen(P)
  +F = Ta.d8(Dc.lenF(fs))
  +e = Equal.trans(Nat, Ta.d8(Pk.lenn(z)), S.blen(S.bbits(z)), Nat.add(A, X), Equal.sym(Nat, S.blen(S.bbits(z)), Ta.d8(Pk.lenn(z)), Ta.blen.bb(z)),
    Equal.trans(Nat, S.blen(S.bbits(z)), S.blen(S.app(St.enc(fs, 0n), P)), Nat.add(A, X), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(z), S.app(St.enc(fs, 0n), P), hz), Ta.blen.app(St.enc(fs, 0n), P)))
  +e2 = Equal.trans(Nat, Ta.d8(Pk.lenn(z)), Nat.add(A, X), Nat.add(X, A), e, Arr.C4.Nat.add_comm(A, X))
  +g = Lk.ge.addl(X, A, F, encF.ge(fs, 0n))
  Ta.d8.ge(Pk.lenn(z), Dc.lenF(fs), Equal.trans(Bool, Nat.is_lt(Ta.d8(Pk.lenn(z)), F), Nat.is_lt(Nat.add(X, A), F), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, F), Ta.d8(Pk.lenn(z)), Nat.add(X, A), e2), g))

# a nonempty stream's bits are not empty
def enc.nn(+fs: List<&2, St.Fb>, +o: Nat, +P: List<&2, Bool>, +hne: {Dc.isnilF(fs) == False{} : Bool}) -> {Dc.isnil(S.app(St.enc(fs, o), P)) == False{} : Bool}:
  match fs:
    case Nil{}:
      Arr.C1.Bool.clash.tf({Dc.isnil(S.app(St.enc([], o), P)) == False{} : Bool}, hne)
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          match b:
            case St.BS{+bs}:
              {==}
            case St.BF{+ts}:
              {==}
            case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
              {==}

# the packed input as the model's Sink
def pack.eq(+xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)) == True{} : Bool}) -> {BL.pack(xs) == Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)} : Words.Sink}:
  +e1 = Equal.cong(Array<U32>, Words.Sink, a => BL.pack_go(xs, Words.Sink{a, 8388608, 0}), Array.new(U32, BL.pack_depth(xs), 0), Arr.AR.toArr(Pk.Zt(BL.pack_depth(xs))), Pk.Zt.new(BL.pack_depth(xs)))
  Equal.trans(Words.Sink, BL.pack(xs), BL.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(BL.pack_depth(xs))), 8388608, 0}), Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)}, e1, Lk.PG(BL.pack_depth(xs), Lk.pd.lt(xs), Lk.pd.lt2(xs), 8388608, xs, [], 0, {==}, Lk.pd.bd(xs, hb)))

def ib(+z: List<&2, U32>, +n: U32) -> {R.inflate_bytes(z, n) == R.inflate_sink(BL.pack(z), n) : List<&2, U32>}:
  {==}

def isk(+t: Arr.D.BT, +c: U32, +p: U32, +n: U32) -> {R.inflate_sink(Words.Sink{Arr.AR.toArr(t), c, p}, n) == R.inf_list(D.inflate(Arr.AR.toArr(t), 0, p, n)) : List<&2, U32>}:
  {==}

def pdc(+x: U32, +t: List<&2, U32>, +n: U32) -> {R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x, t}), Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)) == R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)) : List<&2, U32>}:
  Equal.cong(Nat, List<&2, U32>, d => R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)), BL.pack_depth(Con{x, t}), 23n, {==})

# inflate_bytes of a nonempty z is inflate on its packed array of depth 23
def DT.b(+x: U32, +t: List<&2, U32>, +n: U32, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(Con{x, t}, [])), Lk.Bd(23n)) == True{} : Bool}) -> {R.inflate_bytes(Con{x, t}, n) == R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)) : List<&2, U32>}:
  +e1 = Equal.cong(Words.Sink, List<&2, U32>, s => R.inflate_sink(s, n), BL.pack(Con{x, t}), Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x, t}), Lk.rev_onto(Con{x, t}, []))), 8388608, Lk.posn(Con{x, t}, 0)}, pack.eq(Con{x, t}, hl))
  Equal.trans(List<&2, U32>, R.inflate_bytes(Con{x, t}, n), R.inflate_sink(BL.pack(Con{x, t}), n), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)), ib(Con{x, t}, n),
    Equal.trans(List<&2, U32>, R.inflate_sink(BL.pack(Con{x, t}), n), R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x, t}), Lk.rev_onto(Con{x, t}, []))), 8388608, Lk.posn(Con{x, t}, 0)}, n), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)), e1,
      Equal.trans(List<&2, U32>, R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x, t}), Lk.rev_onto(Con{x, t}, []))), 8388608, Lk.posn(Con{x, t}, 0)}, n), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x, t}), Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)), isk(Pk.packr(BL.pack_depth(Con{x, t}), Lk.rev_onto(Con{x, t}, [])), 8388608, Lk.posn(Con{x, t}, 0), n), pdc(x, t, n))))

# The decoder's top, for a nonempty z: DEC instantiated
def DT.d(+x: U32, +t: List<&2, U32>, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(Con{x, t}) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(Con{x, t}, [])), 16n), Lk.Bd(23n)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  +rs = Lk.rev_onto(Con{x, t}, [])
  +L = Pk.lenn(rs)
  +N = Pk.lenn(St.sem(fs, []))
  +Tz = S.bbits(Rd.seg(16n, rs, Nat.add(L, 0n)))
  +Q = St.enc(fs, 0n)
  +hl = Arr.V.Lt.mono(L, 16n, Lk.Bd(23n), hb)
  +hnin = Lk.posn.ok(23n, {==}, Con{x, t}, [], 0, {==}, hl)
  +hv = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(L, 16n), rs, 0n)), S.app(S.bbits(Rd.seg(L, rs, 0n)), Tz), S.app(Q, S.app(P, Tz)), Ta.sg.split(L, 16n, rs, 0n),
    Equal.trans(List<&2, Bool>, S.app(S.bbits(Rd.seg(L, rs, 0n)), Tz), S.app(S.bbits(BL.bytes(Con{x, t})), Tz), S.app(Q, S.app(P, Tz)),
      Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.app(S.bbits(l), Tz), Rd.seg(L, rs, 0n), BL.bytes(Con{x, t}), Ta.seg.bytes(Con{x, t})),
      Equal.trans(List<&2, Bool>, S.app(S.bbits(BL.bytes(Con{x, t})), Tz), S.app(S.bbits(Con{x, t}), Tz), S.app(Q, S.app(P, Tz)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Tz), S.bbits(BL.bytes(Con{x, t})), S.bbits(Con{x, t}), Ta.bb.bytes(Con{x, t})),
        Equal.trans(List<&2, Bool>, S.app(S.bbits(Con{x, t}), Tz), S.app(S.app(Q, P), Tz), S.app(Q, S.app(P, Tz)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Tz), S.bbits(Con{x, t}), S.app(Q, P), hz),
          RB.app.assoc(Q, P, Tz)))))
  +hT = Equal.trans(Bool, Nat.is_lt(S.blen(S.app(P, Tz)), 128n), Nat.is_lt(Nat.add(S.blen(P), S.blen(Tz)), 128n), False{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(w, 128n), S.blen(S.app(P, Tz)), Nat.add(S.blen(P), S.blen(Tz)), Ta.blen.app(P, Tz)),
    Lk.ge.addl(S.blen(P), S.blen(Tz), 128n, {==}))
  +g1 = Nt.ge.lt(Pk.lenn(Con{x, t}), Dc.lenF(fs), hf.ok(Con{x, t}, fs, P, hz))
  +g2 = Arr.V.Lt.succ(Dc.lenF(fs), 1n+Pk.lenn(Con{x, t}), g1)
  +eZ = Equal.trans(Nat, U32.to_nat(Lk.posn(Con{x, t}, 0)), L, Pk.lenn(Con{x, t}), hnin, Lk.ro.len0(Con{x, t}))
  +hf = Equal.trans(Bool, Nat.is_lt(Dc.lenF(fs), 2n+U32.to_nat(Lk.posn(Con{x, t}, 0))), Nat.is_lt(Dc.lenF(fs), 2n+Pk.lenn(Con{x, t})), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(Dc.lenF(fs), 2n+w), U32.to_nat(Lk.posn(Con{x, t}, 0)), Pk.lenn(Con{x, t}), eZ), g2)
  Dc.DEC(23n, {==}, {==}, rs, hl, Lk.posn(Con{x, t}, 0), hnin, n, Words.depth_for(((n >> 2n) + 3 : U32)), {==}, Ta.OUT.e(n, N, hn, K, hK, hN), Ta.OUT.e2(n, N, hn, K, hK, hN), Nat.add(L, 16n), hb, fs, S.app(P, Tz), hT, hv, hw, hne, Ta.OUT.O(n, N, hn, K, hK, hN), Ta.OUT.c(n, N, hn, K, hK, hN), hf)

# The decoder's top: z's bits are the stream fs then anything (P); z and its
# 16 bytes of slack fit the packed input (2^25 bytes); n is the output
# length, with 1024 to spare below 2^K, K < 30.
def DT(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(23n)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {R.inflate_bytes(z, n) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  match z:
    case Nil{}:
      Dc.nc({R.inflate_bytes([], n) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}, S.app(St.enc(fs, 0n), P), hz, enc.nn(fs, 0n, P, hne))
    case Con{+x, +t}:
      Equal.trans(List<&2, U32>, R.inflate_bytes(Con{x, t}, n), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)), Lk.RM(St.sem(fs, []), []), DT.b(x, t, n, Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(Con{x, t}, [])), 16n, Lk.Bd(23n), hb)), DT.d(x, t, fs, P, hz, hne, hw, hb, n, hn, K, hK, hN))
