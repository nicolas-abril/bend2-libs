# The decoder reads SPEC.bend's streams (PROOF-PLAN.md, "SPEC.bend and the
# model"): top.bend's DT with any stored padding (encp, Dc.DEC.p), then
# the law `complete`: an Inflate derivation's blocks are a model stream
# (cs11) whose bytes are the derivation's output, which is bytes (cs12).
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./top.bend as Tp
import ./top0.bend as T0
import ./cs1.bend as C1
import ./cs11.bend as C11
import ./cs12.bend as C12
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# encp is as long as enc, for paddings as long as enc's
def encp.len(+fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +o: Nat, +hps: {St.padsok(fs, ps, o) == True{} : Bool}) -> {S.blen(St.encp(fs, ps, o)) == S.blen(St.enc(fs, o)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +p = St.hdP(ps)
          +E = St.encb(fin, o, b)
          +o2 = Nat.add(o, S.blen(E))
          +Ep = St.encbp(fin, o, b, p)
          +R1 = St.encp(r, St.tlP(ps), o2)
          +R2 = St.enc(r, o2)
          +h1 = Arr.BP.and.l(St.pok(b, o, p), St.padsok(r, St.tlP(ps), o2), hps)
          +h2 = Arr.BP.and.r(St.pok(b, o, p), St.padsok(r, St.tlP(ps), o2), hps)
          Equal.trans(Nat, S.blen(S.app(Ep, R1)), Nat.add(S.blen(Ep), S.blen(R1)), S.blen(S.app(E, R2)), Ta.blen.app(Ep, R1),
            Equal.trans(Nat, Nat.add(S.blen(Ep), S.blen(R1)), Nat.add(S.blen(E), S.blen(R1)), S.blen(S.app(E, R2)), Equal.cong(Nat, Nat, w => Nat.add(w, S.blen(R1)), S.blen(Ep), S.blen(E), C11.encbp.len(fin, o, b, p, h1)),
              Equal.trans(Nat, Nat.add(S.blen(E), S.blen(R1)), Nat.add(S.blen(E), S.blen(R2)), S.blen(S.app(E, R2)), Equal.cong(Nat, Nat, w => Nat.add(S.blen(E), w), S.blen(R1), S.blen(R2), encp.len(r, St.tlP(ps), o2, h2)),
                Equal.sym(Nat, S.blen(S.app(E, R2)), Nat.add(S.blen(E), S.blen(R2)), Ta.blen.app(E, R2)))))

# bytes holding a stream number at least its blocks
def hf.okp(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.encp(fs, ps, 0n), P) : List<&2, Bool>}) -> {Nat.is_lt(Pk.lenn(z), Dc.lenF(fs)) == False{} : Bool}:
  +A = S.blen(St.encp(fs, ps, 0n))
  +X = S.blen(P)
  +F = Ta.d8(Dc.lenF(fs))
  +e = Equal.trans(Nat, Ta.d8(Pk.lenn(z)), S.blen(S.bbits(z)), Nat.add(A, X), Equal.sym(Nat, S.blen(S.bbits(z)), Ta.d8(Pk.lenn(z)), Ta.blen.bb(z)),
    Equal.trans(Nat, S.blen(S.bbits(z)), S.blen(S.app(St.encp(fs, ps, 0n), P)), Nat.add(A, X), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(z), S.app(St.encp(fs, ps, 0n), P), hz), Ta.blen.app(St.encp(fs, ps, 0n), P)))
  +e2 = Equal.trans(Nat, Ta.d8(Pk.lenn(z)), Nat.add(A, X), Nat.add(X, A), e, Arr.C4.Nat.add_comm(A, X))
  +gA = Equal.trans(Bool, Nat.is_lt(A, F), Nat.is_lt(S.blen(St.enc(fs, 0n)), F), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, F), A, S.blen(St.enc(fs, 0n)), encp.len(fs, ps, 0n, hps)), Tp.encF.ge(fs, 0n))
  +g = Lk.ge.addl(X, A, F, gA)
  Ta.d8.ge(Pk.lenn(z), Dc.lenF(fs), Equal.trans(Bool, Nat.is_lt(Ta.d8(Pk.lenn(z)), F), Nat.is_lt(Nat.add(X, A), F), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, F), Ta.d8(Pk.lenn(z)), Nat.add(X, A), e2), g))

# a nonempty stream's bits are not empty
def encp.nn(+fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +o: Nat, +P: List<&2, Bool>, +hne: {Dc.isnilF(fs) == False{} : Bool}) -> {Dc.isnil(S.app(St.encp(fs, ps, o), P)) == False{} : Bool}:
  match fs:
    case Nil{}:
      Arr.C1.Bool.clash.tf({Dc.isnil(S.app(St.encp([], ps, o), P)) == False{} : Bool}, hne)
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

# The decoder's top with any stored padding, for a nonempty z
def DTp.d(+x: U32, +t: List<&2, U32>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +P: List<&2, Bool>, +hz: {S.bbits(Con{x, t}) == S.app(St.encp(fs, ps, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(Con{x, t}, [])), 16n), Lk.Bd(23n)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  +rs = Lk.rev_onto(Con{x, t}, [])
  +L = Pk.lenn(rs)
  +N = Pk.lenn(St.sem(fs, []))
  +Tz = S.bbits(Rd.seg(16n, rs, Nat.add(L, 0n)))
  +Q = St.encp(fs, ps, 0n)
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
  +g1 = Nt.ge.lt(Pk.lenn(Con{x, t}), Dc.lenF(fs), hf.okp(Con{x, t}, fs, ps, hps, P, hz))
  +g2 = Arr.V.Lt.succ(Dc.lenF(fs), 1n+Pk.lenn(Con{x, t}), g1)
  +eZ = Equal.trans(Nat, U32.to_nat(Lk.posn(Con{x, t}, 0)), L, Pk.lenn(Con{x, t}), hnin, Lk.ro.len0(Con{x, t}))
  +hf = Equal.trans(Bool, Nat.is_lt(Dc.lenF(fs), 2n+U32.to_nat(Lk.posn(Con{x, t}, 0))), Nat.is_lt(Dc.lenF(fs), 2n+Pk.lenn(Con{x, t})), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(Dc.lenF(fs), 2n+w), U32.to_nat(Lk.posn(Con{x, t}, 0)), Pk.lenn(Con{x, t}), eZ), g2)
  Dc.DEC.p(23n, {==}, {==}, rs, hl, Lk.posn(Con{x, t}, 0), hnin, n, Words.depth_for(((n >> 2n) + 3 : U32)), {==}, Ta.OUT.e(n, N, hn, K, hK, hN), Ta.OUT.e2(n, N, hn, K, hK, hN), Nat.add(L, 16n), hb, fs, S.app(P, Tz), hT, ps, hps, hv, hw, hne, Ta.OUT.O(n, N, hn, K, hK, hN), Ta.OUT.c(n, N, hn, K, hK, hN), hf)

# The decoder's top with any stored padding (top.bend's DT for encp)
def DTp(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.encp(fs, ps, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(23n)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Arr.AR.P2(K)) == True{} : Bool}) -> {R.inflate_bytes(z, n) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  match z:
    case Nil{}:
      Dc.nc({R.inflate_bytes([], n) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}, S.app(St.encp(fs, ps, 0n), P), hz, encp.nn(fs, ps, 0n, P, hne))
    case Con{+x, +t}:
      Equal.trans(List<&2, U32>, R.inflate_bytes(Con{x, t}, n), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x, t}, []))), 0, Lk.posn(Con{x, t}, 0), n)), Lk.RM(St.sem(fs, []), []), Tp.DT.b(x, t, n, Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(Con{x, t}, [])), 16n, Lk.Bd(23n), hb)), DTp.d(x, t, fs, ps, hps, P, hz, hne, hw, hb, n, hn, K, hK, hN))

# Bytes and bits
# --------------

# a list's bits are its first n bytes' then the rest's
def bb.td(+z: List<&2, U32>, n: Nat) -> {S.bbits(z) == S.app(S.bbits(List.take(&2, U32, z, n)), S.bbits(List.drop(&2, U32, z, n))) : List<&2, Bool>}:
  match z n:
    case Nil{} _:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      +B = S.bitsn(8n, x)
      +A1 = S.bbits(List.take(&2, U32, t, p))
      +A2 = S.bbits(List.drop(&2, U32, t, p))
      Equal.trans(List<&2, Bool>, S.app(B, S.bbits(t)), S.app(B, S.app(A1, A2)), S.app(S.app(B, A1), A2), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(B, l), S.bbits(t), S.app(A1, A2), bb.td(t, p)),
        Equal.sym(List<&2, Bool>, S.app(S.app(B, A1), A2), S.app(B, S.app(A1, A2)), RB.app.assoc(B, A1, A2)))

def r8.d8(+m: Nat) -> {Dc.r8(Ta.d8(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      r8.d8(q)

# 6 + x is not below x
def lt6(+x: Nat) -> {Nat.is_lt(6n+x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      lt6(p)

# a small list and 16 more bytes fit the packed input
def small.hb(+z: List<&2, U32>, +okz: {BL.small(z) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(23n)) == True{} : Bool}:
  +L = Pk.lenn(Lk.rev_onto(z, []))
  Ta.GBd(23n, L, 0n, L, lt6(L), Lk.SM(23n, {==}, {==}, {==}, z, [], 0, {==}, okz, {==}), {==})

# The law `complete`
# ------------------

def CP.go(+z: List<&2, U32>, +n: Nat, +out: List<&2, U32>, +okz: {BL.small(z) == True{} : Bool}, +ok: {BL.small(out) == True{} : Bool}, +hob: {Sp.is_bytes(out) == True{} : Bool}, +pad: List<&2, Bool>, +r: C11.BsTy(0n, S.p2(15n), [], Sp.bits_of(List.take(&2, U32, z, n)), out, pad)) -> {R.inflate_bytes(z, BL.len(out)) == out : List<&2, U32>}:
  match r:
    case (+fs, r1):
      match r1:
        case (+ps, r2):
          match r2:
            case (+hz0, r3):
              match r3:
                case (+hps, r4):
                  match r4:
                    case (+hw, r5):
                      match r5:
                        case (+hne, +hs):
                          +T = List.take(&2, U32, z, n)
                          +D2 = List.drop(&2, U32, z, n)
                          +E = St.encp(fs, ps, 0n)
                          +B2 = S.bbits(D2)
                          +Q = S.app(pad, B2)
                          +hz = Equal.trans(List<&2, Bool>, S.bbits(z), S.app(S.bbits(T), B2), S.app(E, Q), bb.td(z, n),
                            Equal.trans(List<&2, Bool>, S.app(S.bbits(T), B2), S.app(Sp.bits_of(T), B2), S.app(E, Q), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, B2), S.bbits(T), Sp.bits_of(T), Equal.sym(List<&2, Bool>, Sp.bits_of(T), S.bbits(T), C1.bo.eq(T))),
                              Equal.trans(List<&2, Bool>, S.app(Sp.bits_of(T), B2), S.app(S.app(E, pad), B2), S.app(E, Q), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, B2), Sp.bits_of(T), S.app(E, pad), hz0), RB.app.assoc(E, pad, B2))))
                          +RS = Lk.rev_onto(out, [])
                          +M = Pk.lenn(RS)
                          +hM = Lk.SM(23n, {==}, {==}, {==}, out, [], 0, {==}, ok, {==})
                          +eS = Equal.trans(Nat, Pk.lenn(St.sem(fs, [])), Pk.lenn(St.onto(out, [])), M, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), St.sem(fs, []), St.onto(out, []), hs),
                            Equal.trans(Nat, Pk.lenn(St.onto(out, [])), Nat.add(St.lenb(out), 0n), M, Ta.onto.len(out, []),
                              Equal.trans(Nat, Nat.add(St.lenb(out), 0n), St.lenb(out), M, Arr.C4.Nat.add_zero(St.lenb(out)),
                                Equal.trans(Nat, St.lenb(out), Pk.lenn(out), M, Ta.lenb.lenn(out), Equal.sym(Nat, M, Pk.lenn(out), Lk.ro.len0(out))))))
                          +hn = Equal.trans(Nat, U32.to_nat(BL.len(out)), M, Pk.lenn(St.sem(fs, [])),
                            Equal.trans(Nat, U32.to_nat(BL.len(out)), U32.to_nat(Lk.posn(out, 0)), M, Equal.cong(U32, Nat, w => U32.to_nat(w), BL.len(out), Lk.posn(out, 0), T0.lg.posn(out, 0)), Lk.posn.ok(23n, {==}, out, [], 0, {==}, Lk.small.bd(out, ok))),
                            Equal.sym(Nat, Pk.lenn(St.sem(fs, [])), M, eS))
                          +hN0 = Lk.M1024(23n, M, hM, {==})
                          +hN = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Arr.AR.P2(1n+1n+23n)), Nat.is_lt(Nat.add(M, 1024n), 1n+Arr.AR.P2(1n+1n+23n)), True{},
                            Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(w, 1024n), 1n+Arr.AR.P2(1n+1n+23n)), Pk.lenn(St.sem(fs, [])), M, eS), hN0)
                          +hw2 = Equal.trans(Bool, Dc.wfg(fs, [], S.p2(15n)), Dc.wfg(fs, St.onto([], []), S.p2(15n)), True{}, Equal.cong(List<&2, U32>, Bool, h => Dc.wfg(fs, h, S.p2(15n)), [], St.onto([], []), {==}), hw)
                          +dt = DTp(z, fs, ps, hps, Q, hz, hne, hw2, small.hb(z, okz), BL.len(out), hn, 1n+1n+23n, {==}, hN)
                          +B = St.onto(out, [])
                          Equal.trans(List<&2, U32>, R.inflate_bytes(z, BL.len(out)), Lk.RM(St.sem(fs, []), []), out, dt,
                            Equal.trans(List<&2, U32>, Lk.RM(St.sem(fs, []), []), Lk.RM(B, []), out, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), St.sem(fs, []), B, hs),
                              Equal.trans(List<&2, U32>, Lk.RM(B, []), Lk.RM(Lk.rev_onto(out, []), []), out, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), B, Lk.rev_onto(out, []), T0.onto.ro(out, [])),
                                Equal.trans(List<&2, U32>, Lk.RM(Lk.rev_onto(out, []), []), Lk.bytes_onto(out, []), out, Lk.RO(out, [], []),
                                  Equal.trans(List<&2, U32>, Lk.bytes_onto(out, []), BL.bytes(out), out, Lk.bo(out), C12.bytes.id(out, hob))))))

def complete(+z: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +v: Sp.Inflate<z, out, tail>, +okz: {BL.small(z) == True{} : Bool}, +ok: {BL.small(out) == True{} : Bool}) -> {R.inflate_bytes(z, BL.len(out)) == out : List<&2, U32>}:
  match v:
    case Sp.Inflate{+n, +hb, +pad, +bl, +hp, +ht}:
      +T = List.take(&2, U32, z, n)
      +bits = Sp.bits_of(T)
      +hal = Equal.trans(Nat, Dc.r8(S.blen(bits)), Dc.r8(S.blen(S.bbits(T))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(S.blen(l)), bits, S.bbits(T), C1.bo.eq(T)),
        Equal.trans(Nat, Dc.r8(S.blen(S.bbits(T))), Dc.r8(Ta.d8(Pk.lenn(T))), 0n, Equal.cong(Nat, Nat, w => Dc.r8(w), S.blen(S.bbits(T)), Ta.d8(Pk.lenn(T)), Ta.blen.bb(T)), r8.d8(Pk.lenn(T))))
      +r = C11.blocks.ct(1n+C11.bsz([], bits, out, pad, bl), 0n, S.p2(15n), {==}, [], bits, out, pad, hal, bl, Nt.lt.self(C11.bsz([], bits, out, pad, bl)))
      +hob = C12.blocks.ib(1n+C11.bsz([], bits, out, pad, bl), [], bits, out, pad, bl, Nt.lt.self(C11.bsz([], bits, out, pad, bl)), {==})
      CP.go(z, n, out, okz, ok, hob, pad, r)
