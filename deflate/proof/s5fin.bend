# Soundness S5, the end with the drive's own numbers: the drive ended in
# dw_end with a reader r over a window starting at input byte I (inb), and
# said done: U64.le(end_at(..), zn). TOPF: when the whole input's view is
# a well-formed non-empty model stream then the view of r from byte I +
# rpos (abs), z inflates (s5end's TOP). The end byte's value comes from the
# view's lengths: the model's bits and r's buffer fill the bytes before I
# + rpos, so its whole buffered bytes q = rcnt / 8 lie past the stream and
# I + rpos - q (wend's ENDC: end_at with no wrap) is at most |z|.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./hblock.bend as Hb
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./dsz.bend as Z
import ./cs2.bend as C2
import ./wu64.bend as Wu
import ./wend.bend as We
import ./s5end.bend as S5e
import ../SPEC.bend as Sp
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# a buffer's whole bytes: 8 (C / 8) <= C < 8 (C / 8) + 8
type Q8T<-C: Nat> is Type:
  Q8T{+h1: {Nat.is_lt(Ta.d8(C2.halfk(3n, C)), 1n+C) == True{} : Bool}, +h2: {Nat.is_lt(C, Nat.add(Ta.d8(C2.halfk(3n, C)), 8n)) == True{} : Bool}}

def Q8.s(+c: Nat, q: Q8T<c>) -> Q8T<8n+c>:
  match q:
    case Q8T{+h1, +h2}:
      Q8T{h1, h2}

def Q8(+C: Nat) -> Q8T<C>:
  match C:
    case 0n:
      Q8T{{==}, {==}}
    case 1n:
      Q8T{{==}, {==}}
    case 2n:
      Q8T{{==}, {==}}
    case 3n:
      Q8T{{==}, {==}}
    case 4n:
      Q8T{{==}, {==}}
    case 5n:
      Q8T{{==}, {==}}
    case 6n:
      Q8T{{==}, {==}}
    case 7n:
      Q8T{{==}, {==}}
    case 8n+(+c):
      Q8.s(c, Q8(c))

# a <= b: not b < a
def LET(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Nt.clash.ft({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      LET(p, q, h)

# the view's lengths: |X| + C = 8 Pe (Pe <= Ez)
def VWL(+z: List<&2, U32>, +k: Nat, +X: List<&2, Bool>, +Pe: Nat, +Ce: Nat, +bufe: U32, +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pe) == False{} : Bool},
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), 0n, 0n, 0) == S.app(X, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pe, Ce, bufe)) : List<&2, Bool>}) -> {Nat.add(S.blen(X), Ce) == Ta.d8(Pe) : Nat}:
  +zr = Lk.rev_onto(z, [])
  +Ez = Nat.add(Pk.lenn(zr), k)
  +M = Nat.sub(Ez, Pe)
  +R = S.bbits(Rd.seg(M, zr, Pe))
  +l0 = Equal.trans(Nat, S.blen(Rd.VW(zr, Ez, 0n, 0n, 0)), Ta.d8(Nat.sub(Ez, 0n)), Ta.d8(Ez), S5e.SGL(Nat.sub(Ez, 0n), zr, 0n), Equal.cong(Nat, Nat, t => Ta.d8(t), Nat.sub(Ez, 0n), Ez, S5e.SZ0(Ez)))
  +l1 = Equal.trans(Nat, S.blen(S.app(X, Rd.VW(zr, Ez, Pe, Ce, bufe))), Nat.add(S.blen(X), S.blen(S.app(S.bitsn(Ce, bufe), R))), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(M))), RB.app.len(X, Rd.VW(zr, Ez, Pe, Ce, bufe)),
    Equal.cong(Nat, Nat, t => Nat.add(S.blen(X), t), S.blen(S.app(S.bitsn(Ce, bufe), R)), Nat.add(Ce, Ta.d8(M)), Equal.trans(Nat, S.blen(S.app(S.bitsn(Ce, bufe), R)), Nat.add(S.blen(S.bitsn(Ce, bufe)), S.blen(R)), Nat.add(Ce, Ta.d8(M)), RB.app.len(S.bitsn(Ce, bufe), R),
      Equal.trans(Nat, Nat.add(S.blen(S.bitsn(Ce, bufe)), S.blen(R)), Nat.add(Ce, S.blen(R)), Nat.add(Ce, Ta.d8(M)), Equal.cong(Nat, Nat, t => Nat.add(t, S.blen(R)), S.blen(S.bitsn(Ce, bufe)), Ce, RB.bits.len(Ce, bufe)), Equal.cong(Nat, Nat, t => Nat.add(Ce, t), S.blen(R), Ta.d8(M), S5e.SGL(M, zr, Pe))))))
  +eE = Equal.trans(Nat, Ta.d8(Ez), Ta.d8(Nat.add(Pe, M)), Nat.add(Ta.d8(Pe), Ta.d8(M)), Equal.cong(Nat, Nat, t => Ta.d8(t), Ez, Nat.add(Pe, M), Equal.sym(Nat, Nat.add(Pe, M), Ez, Z.add.sub(Pe, Ez, hPE))), Ta.d8.add(Pe, M))
  +eT = Equal.trans(Nat, Nat.add(Nat.add(S.blen(X), Ce), Ta.d8(M)), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(M))), Nat.add(Ta.d8(Pe), Ta.d8(M)), Arr.C4.Nat.add_assoc(S.blen(X), Ce, Ta.d8(M)),
    Equal.trans(Nat, Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(M))), S.blen(Rd.VW(zr, Ez, 0n, 0n, 0)), Nat.add(Ta.d8(Pe), Ta.d8(M)), Equal.sym(Nat, S.blen(Rd.VW(zr, Ez, 0n, 0n, 0)), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(M))), Equal.trans(Nat, S.blen(Rd.VW(zr, Ez, 0n, 0n, 0)), S.blen(S.app(X, Rd.VW(zr, Ez, Pe, Ce, bufe))), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(M))), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Rd.VW(zr, Ez, 0n, 0n, 0), S.app(X, Rd.VW(zr, Ez, Pe, Ce, bufe)), hv), l1)),
      Equal.trans(Nat, S.blen(Rd.VW(zr, Ez, 0n, 0n, 0)), Ta.d8(Ez), Nat.add(Ta.d8(Pe), Ta.d8(M)), l0, eE)))
  +eC = Equal.trans(Nat, Nat.add(Ta.d8(M), Nat.add(S.blen(X), Ce)), Nat.add(Nat.add(S.blen(X), Ce), Ta.d8(M)), Nat.add(Ta.d8(M), Ta.d8(Pe)), Arr.C4.Nat.add_comm(Ta.d8(M), Nat.add(S.blen(X), Ce)),
    Equal.trans(Nat, Nat.add(Nat.add(S.blen(X), Ce), Ta.d8(M)), Nat.add(Ta.d8(Pe), Ta.d8(M)), Nat.add(Ta.d8(M), Ta.d8(Pe)), eT, Arr.C4.Nat.add_comm(Ta.d8(Pe), Ta.d8(M))))
  S5e.LCAN(Ta.d8(M), Nat.add(S.blen(X), Ce), Ta.d8(Pe), eC)

# the law's conclusion from TOP's
def RP(+z: List<&2, U32>, +A: Nat, s: Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<z, out, List.drop(&2, U32, z, A)>>) -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => Sp.Inflate<z, out, tail>>>:
  match s:
    case (+out, v):
      (out, (List.drop(&2, U32, z, A), v))

def TOPF.k(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool},
    +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +zn: U64.U64, +hz: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(r)), W) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(r), U32.shrn(Hb.rcnt(r), 3n)), inb, Hb.rpos(r), U32.shrn(Hb.rcnt(r), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(r))) == False{} : Bool},
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), 0n, 0n, 0) == S.app(St.encp(fs, ps, 0n), Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))) : List<&2, Bool>},
    +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hpk: {St.padsok(fs, ps, 0n) == True{} : Bool}, +hw: {Dc.wfg(fs, [], P) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +lx: {Nat.add(S.blen(St.encp(fs, ps, 0n)), Hb.rC(r)) == Ta.d8(Nat.add(I, Hb.rP(r))) : Nat}, qq: Q8T<Hb.rC(r)>)
    -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => Sp.Inflate<z, out, tail>>>:
  match qq:
    case Q8T{+h1, +h2}:
      +X = St.encp(fs, ps, 0n)
      +p = Hb.rP(r)
      +Pe = Nat.add(I, p)
      +Ce = Hb.rC(r)
      +q = C2.halfk(3n, Ce)
      +qu = U32.shrn(Hb.rcnt(r), 3n)
      +hCX = Nt.le.rwb(Ce, Nat.add(S.blen(X), Ce), Ta.d8(Pe), lx, Nt.le.addl(S.blen(X), Ce))
      +hqP = Ta.d8.ge(Pe, q, Nt.le.flip(Ta.d8(q), Ta.d8(Pe), Nt.le.trans(Ta.d8(q), Ce, Ta.d8(Pe), h1, hCX)))
      +B = Nat.sub(Pe, q)
      +eB = Equal.trans(Nat, Nat.add(B, q), Nat.add(q, B), Pe, Arr.C4.Nat.add_comm(B, q), Rd.add.sub(q, Pe, Nt.nlt.le(q, Pe, hqP)))
      +hBW = Nt.lelt(B, Pe, W, Rd.sub.lt(Pe, q, 1n+Pe, Nt.lt.self(Pe)), hwr)
      +hP = Hb.ri.P(r, hr)
      +e8 = Equal.trans(Nat, U32.to_nat(qu), C2.halfk(3n, U32.to_nat(Hb.rcnt(r))), q, C2.shrn.nat(Hb.rcnt(r), 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(Hb.rcnt(r)), Ce, Hb.ri.C(r, hr)))
      +hc = Equal.trans(Bool, Nat.is_lt(p, q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), U32.is_lt(Hb.rpos(r), qu),
        Equal.trans(Bool, Nat.is_lt(p, q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, q), p, U32.to_nat(Hb.rpos(r)), Equal.sym(Nat, U32.to_nat(Hb.rpos(r)), p, hP)),
          Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(Hb.rpos(r)), x), q, U32.to_nat(qu), Equal.sym(Nat, U32.to_nat(qu), q, e8))),
        Equal.sym(Bool, U32.is_lt(Hb.rpos(r), qu), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), Arr.AR.u32.lt(Hb.rpos(r), qu)))
      +at = Wd.end_at(U32.is_lt(Hb.rpos(r), qu), inb, Hb.rpos(r), qu)
      +eA = We.ENDC(inb, I, hI, W, hW, Hb.rpos(r), qu, p, q, hP, e8, B, eB, hBW, U32.is_lt(Hb.rpos(r), qu), hc)
      +hle = Equal.trans(Bool, Nat.is_le(B, Pk.lenn(z)), U64.le(at, zn), True{}, Equal.sym(Bool, U64.le(at, zn), Nat.is_le(B, Pk.lenn(z)), Wu.LE(at, zn, B, Pk.lenn(z), eA, hz)), hdone)
      RP(z, B, S5e.TOP(z, isb, k, fs, ps, Pe, Ce, Hb.rbuf(r), B, q, eB, h1, h2, LET(B, Pk.lenn(z), hle), hPE, hv, P, eP, hpk, hw, hne))

# Exported: the end with the drive's numbers (see the head of the file).
# Ez = |z| + k; the end reader within the view (I + rpos <= Ez) and below
# 2^64 (I + rpos < W)
def TOPF(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool},
    +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +zn: U64.U64, +hz: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(r)), W) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(r), U32.shrn(Hb.rcnt(r), 3n)), inb, Hb.rpos(r), U32.shrn(Hb.rcnt(r), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(r))) == False{} : Bool},
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), 0n, 0n, 0) == S.app(St.encp(fs, ps, 0n), Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))) : List<&2, Bool>},
    +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hpk: {St.padsok(fs, ps, 0n) == True{} : Bool}, +hw: {Dc.wfg(fs, [], P) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool})
    -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => Sp.Inflate<z, out, tail>>>:
  +X = St.encp(fs, ps, 0n)
  +Pe = Nat.add(I, Hb.rP(r))
  +Ce = Hb.rC(r)
  +q = C2.halfk(3n, Ce)
  +qu = U32.shrn(Hb.rcnt(r), 3n)
  +lx = VWL(z, k, X, Pe, Ce, Hb.rbuf(r), hPE, hv)
  TOPF.k(z, isb, k, fs, ps, inb, I, hI, r, hr, W, hW, zn, hz, hwr, hdone, hPE, hv, P, eP, hpk, hw, hne, lx, Q8(Ce))
