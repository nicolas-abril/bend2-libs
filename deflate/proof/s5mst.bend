# Soundness S5 at a member, the start (PROOF-PLAN xgs 2): s5rm's RT at a
# member's first state (its reader at byte A of z with an empty buffer, no
# output, before the first header, last False), the stream ending exactly
# at byte ze <= |z|, gives the member's data: drop(A, z) inflates to some
# out, the tail the bytes of z from ze on (where gzip's trailer starts).
# As s5rest's START with the view from A: the model's offset is 8 A
# (byte-aligned, so its bits and paddings are those from 0: ENCP8 /
# PSK8), the view from A splits at the end byte (END.m, SGTM) and the
# stream's bytes are those of drop(A, z).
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
import ./cs13.bend as C13
import ./wmodel.bend as Wm
import ./wstep.bend as Ws
import ./wend.bend as We
import ./wput.bend as Wp
import ./wview.bend as Wv
import ./writer.bend as Wr
import ./ensb.bend as Ens
import ./s5end.bend as S5e
import ./s5fin.bend as S5f
import ./s5rm.bend as S5m
import ../SPEC.bend as Sp
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# Byte-aligned offsets
# --------------------

# a block's bits with its padding p do not depend on the offset
def EBP8(+fin: Bool, +m: Nat, +o: Nat, +p: List<&2, Bool>, b: St.Blk) -> {St.encbp(fin, Nat.add(Wr.d8(m), o), b, p) == St.encbp(fin, o, b, p) : List<&2, Bool>}:
  match b:
    case St.BS{+bs}:
      {==}
    case St.BF{+ts}:
      {==}
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# a stream's bits with paddings ps from 8 m + o are those from o
def ENCP8(fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +m: Nat, +o: Nat) -> {St.encp(fs, ps, Nat.add(Wr.d8(m), o)) == St.encp(fs, ps, o) : List<&2, Bool>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +O1 = Nat.add(Wr.d8(m), o)
          +P0 = St.hdP(ps)
          +T = St.tlP(ps)
          +E = St.encb(fin, o, b)
          +L = S.blen(E)
          +Y1 = St.encp(r, T, Nat.add(O1, S.blen(St.encb(fin, O1, b))))
          +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Y1), St.encbp(fin, O1, b, P0), St.encbp(fin, o, b, P0), EBP8(fin, m, o, P0, b))
          +e2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(St.encbp(fin, o, b, P0), St.encp(r, T, Nat.add(O1, S.blen(x)))), St.encb(fin, O1, b), E, Ens.EB8(fin, m, o, b))
          +e3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(St.encbp(fin, o, b, P0), l), St.encp(r, T, Nat.add(O1, L)), St.encp(r, T, Nat.add(o, L)),
            Equal.trans(List<&2, Bool>, St.encp(r, T, Nat.add(O1, L)), St.encp(r, T, Nat.add(Wr.d8(m), Nat.add(o, L))), St.encp(r, T, Nat.add(o, L)),
              Equal.cong(Nat, List<&2, Bool>, k => St.encp(r, T, k), Nat.add(O1, L), Nat.add(Wr.d8(m), Nat.add(o, L)), Arr.C4.Nat.add_assoc(Wr.d8(m), o, L)),
              ENCP8(r, T, m, Nat.add(o, L))))
          Equal.trans(List<&2, Bool>, S.app(St.encbp(fin, O1, b, P0), Y1), S.app(St.encbp(fin, o, b, P0), Y1), S.app(St.encbp(fin, o, b, P0), St.encp(r, T, Nat.add(o, L))), e1,
            Equal.trans(List<&2, Bool>, S.app(St.encbp(fin, o, b, P0), Y1), S.app(St.encbp(fin, o, b, P0), St.encp(r, T, Nat.add(O1, L))), S.app(St.encbp(fin, o, b, P0), St.encp(r, T, Nat.add(o, L))), e2, e3))

# a block's padding check from 8 m + o is the one from o
def POK8(+m: Nat, +o: Nat, +p: List<&2, Bool>, b: St.Blk) -> {St.pok(b, Nat.add(Wr.d8(m), o), p) == St.pok(b, o, p) : Bool}:
  match b:
    case St.BS{+bs}:
      Equal.cong(Nat, Bool, x => Nat.is_eq(S.blen(p), x), St.pad(Nat.add(Nat.add(Wr.d8(m), o), 3n)), St.pad(Nat.add(o, 3n)), Ens.PE(m, o))
    case St.BF{+ts}:
      {==}
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# the paddings fit from 8 m + o as from o
def PSK8(fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +m: Nat, +o: Nat) -> {St.padsok(fs, ps, Nat.add(Wr.d8(m), o)) == St.padsok(fs, ps, o) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +O1 = Nat.add(Wr.d8(m), o)
          +P0 = St.hdP(ps)
          +T = St.tlP(ps)
          +E = St.encb(fin, o, b)
          +L = S.blen(E)
          +Y1 = St.padsok(r, T, Nat.add(O1, S.blen(St.encb(fin, O1, b))))
          +e1 = Equal.cong(Bool, Bool, x => Bool.and(x, Y1), St.pok(b, O1, P0), St.pok(b, o, P0), POK8(m, o, P0, b))
          +e2 = Equal.cong(List<&2, Bool>, Bool, x => Bool.and(St.pok(b, o, P0), St.padsok(r, T, Nat.add(O1, S.blen(x)))), St.encb(fin, O1, b), E, Ens.EB8(fin, m, o, b))
          +e3 = Equal.cong(Bool, Bool, x => Bool.and(St.pok(b, o, P0), x), St.padsok(r, T, Nat.add(O1, L)), St.padsok(r, T, Nat.add(o, L)),
            Equal.trans(Bool, St.padsok(r, T, Nat.add(O1, L)), St.padsok(r, T, Nat.add(Wr.d8(m), Nat.add(o, L))), St.padsok(r, T, Nat.add(o, L)),
              Equal.cong(Nat, Bool, k => St.padsok(r, T, k), Nat.add(O1, L), Nat.add(Wr.d8(m), Nat.add(o, L)), Arr.C4.Nat.add_assoc(Wr.d8(m), o, L)),
              PSK8(r, T, m, Nat.add(o, L))))
          Equal.trans(Bool, Bool.and(St.pok(b, O1, P0), Y1), Bool.and(St.pok(b, o, P0), Y1), Bool.and(St.pok(b, o, P0), St.padsok(r, T, Nat.add(o, L))), e1,
            Equal.trans(Bool, Bool.and(St.pok(b, o, P0), Y1), Bool.and(St.pok(b, o, P0), St.padsok(r, T, Nat.add(O1, L))), Bool.and(St.pok(b, o, P0), St.padsok(r, T, Nat.add(o, L))), e2, e3))

# Arithmetic
# ----------

# (a + y) - a = y
def SUBL(a: Nat, +y: Nat) -> {Nat.sub(Nat.add(a, y), a) == y : Nat}:
  match a:
    case 0n:
      S5e.SZ0(y)
    case 1n+(+p):
      SUBL(p, y)

# c + a <= c + b gives a <= b
def LECL(c: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(c, a), 1n+Nat.add(c, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+cp):
      LECL(cp, a, b, h)

# a + c == b + c gives a == b
def RCN(+a: Nat, +b: Nat, +c: Nat, +e: {Nat.add(a, c) == Nat.add(b, c) : Nat}) -> {a == b : Nat}:
  S5e.LCAN(c, a, b, Equal.trans(Nat, Nat.add(c, a), Nat.add(a, c), Nat.add(c, b), Arr.C4.Nat.add_comm(c, a), Equal.trans(Nat, Nat.add(a, c), Nat.add(b, c), Nat.add(c, b), e, Arr.C4.Nat.add_comm(b, c))))

# bytes, then any suffix of them is bytes
def ISBD(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, n: Nat) -> {Sp.is_bytes(List.drop(&2, U32, z, n)) == True{} : Bool}:
  match z:
    case Nil{}:
      match n:
        case 0n:
          {==}
        case 1n+(+p):
          {==}
    case Con{+b, +t}:
      match n:
        case 0n:
          isb
        case 1n+(+p):
          ISBD(t, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(t), isb), p)

# The view from A
# ---------------

# n bytes of the whole input's view from byte A are those of drop(A, z)
def SGTM(+z: List<&2, U32>, +A: Nat, +n: Nat, +h: {Nat.is_lt(Pk.lenn(z), Nat.add(A, n)) == False{} : Bool}) -> {S.bbits(Rd.seg(n, Lk.rev_onto(z, []), A)) == S.bbits(List.take(&2, U32, List.drop(&2, U32, z, A), n)) : List<&2, Bool>}:
  +zr = Lk.rev_onto(z, [])
  +SA = S.bbits(Rd.seg(A, zr, 0n))
  +SN = S.bbits(Rd.seg(n, zr, Nat.add(A, 0n)))
  +TA = S.bbits(List.take(&2, U32, z, A))
  +TN = S.bbits(List.take(&2, U32, List.drop(&2, U32, z, A), n))
  +hA = Nt.le.nlt(A, Pk.lenn(z), Nt.le.trans(A, Nat.add(A, n), Pk.lenn(z), Nt.le.addr(A, n), Nt.nlt.le(Nat.add(A, n), Pk.lenn(z), h)))
  +eA = S5e.SGT(z, A, hA)
  +h1 = Equal.trans(List<&2, Bool>, S.app(SA, SN), S.bbits(Rd.seg(Nat.add(A, n), zr, 0n)), S.app(TA, TN), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(A, n), zr, 0n)), S.app(SA, SN), Ta.sg.split(A, n, zr, 0n)),
    Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(A, n), zr, 0n)), S.bbits(List.take(&2, U32, z, Nat.add(A, n))), S.app(TA, TN), S5e.SGT(z, Nat.add(A, n), h),
      Equal.trans(List<&2, Bool>, S.bbits(List.take(&2, U32, z, Nat.add(A, n))), S.bbits(Lk.lapp(List.take(&2, U32, z, A), List.take(&2, U32, List.drop(&2, U32, z, A), n))), S.app(TA, TN),
        Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.bbits(l), List.take(&2, U32, z, Nat.add(A, n)), Lk.lapp(List.take(&2, U32, z, A), List.take(&2, U32, List.drop(&2, U32, z, A), n)), Wp.tksplit(z, A, n)),
        Wv.bb.lapp(List.take(&2, U32, z, A), List.take(&2, U32, List.drop(&2, U32, z, A), n)))))
  +eN = RB.cancel.r(SA, SN, TA, TN, Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), SA, TA, eA), h1)
  Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(n, zr, A)), SN, TN, Equal.cong(Nat, List<&2, Bool>, t => S.bbits(Rd.seg(n, zr, t)), A, Nat.add(A, 0n), Equal.sym(Nat, Nat.add(A, 0n), A, Arr.C4.Nat.add_zero(A))), eN)

# Exported: s5end's END from byte A: the view from A is X, then the view
# of the end reader at byte Pe = B + q (8q <= Ce < 8q + 8), A <= B <= |z|:
# drop(A, z)'s first B - A bytes are X and fewer than 8 bits
def END.m(+z: List<&2, U32>, +k: Nat, +X: List<&2, Bool>, +Pe: Nat, +Ce: Nat, +bufe: U32, +A: Nat, +B: Nat, +q: Nat, +eB: {Nat.add(B, q) == Pe : Nat}, +hq: {Nat.is_lt(Ta.d8(q), 1n+Ce) == True{} : Bool}, +hq8: {Nat.is_lt(Ce, Nat.add(Ta.d8(q), 8n)) == True{} : Bool},
    +hAB: {Nat.is_lt(A, 1n+B) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pe) == False{} : Bool},
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), A, 0n, 0) == S.app(X, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pe, Ce, bufe)) : List<&2, Bool>}) -> S5e.PD<List.drop(&2, U32, z, A), Nat.sub(B, A), X>:
  +zr = Lk.rev_onto(z, [])
  +Ez = Nat.add(Pk.lenn(zr), k)
  +D = Nat.sub(B, A)
  +eD = Rd.add.sub(A, B, hAB)
  +Dq = Nat.add(D, q)
  +ePA = Equal.trans(Nat, Nat.add(Dq, A), Nat.add(A, Dq), Pe, Arr.C4.Nat.add_comm(Dq, A),
    Equal.trans(Nat, Nat.add(A, Dq), Nat.add(Nat.add(A, D), q), Pe, Equal.sym(Nat, Nat.add(Nat.add(A, D), q), Nat.add(A, Dq), Arr.C4.Nat.add_assoc(A, D, q)),
      Equal.trans(Nat, Nat.add(Nat.add(A, D), q), Nat.add(B, q), Pe, Equal.cong(Nat, Nat, t => Nat.add(t, q), Nat.add(A, D), B, eD), eB)))
  +ePe = Z.add.sub(Pe, Ez, hPE)
  +R = S.bbits(Rd.seg(Nat.sub(Ez, Pe), zr, Pe))
  +Bc = S.bitsn(Ce, bufe)
  +SP = S.bbits(Rd.seg(Dq, zr, A))
  +eM = Equal.trans(Nat, Nat.sub(Ez, A), Nat.sub(Nat.add(A, Nat.add(Dq, Nat.sub(Ez, Pe))), A), Nat.add(Dq, Nat.sub(Ez, Pe)),
    Equal.cong(Nat, Nat, t => Nat.sub(t, A), Ez, Nat.add(A, Nat.add(Dq, Nat.sub(Ez, Pe))),
      Equal.trans(Nat, Ez, Nat.add(Pe, Nat.sub(Ez, Pe)), Nat.add(A, Nat.add(Dq, Nat.sub(Ez, Pe))), Equal.sym(Nat, Nat.add(Pe, Nat.sub(Ez, Pe)), Ez, ePe),
        Equal.trans(Nat, Nat.add(Pe, Nat.sub(Ez, Pe)), Nat.add(Nat.add(A, Dq), Nat.sub(Ez, Pe)), Nat.add(A, Nat.add(Dq, Nat.sub(Ez, Pe))),
          Equal.cong(Nat, Nat, t => Nat.add(t, Nat.sub(Ez, Pe)), Pe, Nat.add(A, Dq), Equal.trans(Nat, Pe, Nat.add(Dq, A), Nat.add(A, Dq), Equal.sym(Nat, Nat.add(Dq, A), Pe, ePA), Arr.C4.Nat.add_comm(Dq, A))),
          Arr.C4.Nat.add_assoc(A, Dq, Nat.sub(Ez, Pe))))),
    SUBL(A, Nat.add(Dq, Nat.sub(Ez, Pe))))
  +e1 = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(Ez, A), zr, A)), S.bbits(Rd.seg(Nat.add(Dq, Nat.sub(Ez, Pe)), zr, A)), S.app(SP, R),
    Equal.cong(Nat, List<&2, Bool>, t => S.bbits(Rd.seg(t, zr, A)), Nat.sub(Ez, A), Nat.add(Dq, Nat.sub(Ez, Pe)), eM),
    Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(Dq, Nat.sub(Ez, Pe)), zr, A)), S.app(SP, S.bbits(Rd.seg(Nat.sub(Ez, Pe), zr, Nat.add(Dq, A)))), S.app(SP, R), Ta.sg.split(Dq, Nat.sub(Ez, Pe), zr, A),
      Equal.cong(Nat, List<&2, Bool>, t => S.app(SP, S.bbits(Rd.seg(Nat.sub(Ez, Pe), zr, t))), Nat.add(Dq, A), Pe, ePA)))
  +h3 = Equal.trans(List<&2, Bool>, S.app(SP, R), Rd.VW(zr, Ez, A, 0n, 0), S.app(S.app(X, Bc), R), Equal.sym(List<&2, Bool>, Rd.VW(zr, Ez, A, 0n, 0), S.app(SP, R), e1),
    Equal.trans(List<&2, Bool>, Rd.VW(zr, Ez, A, 0n, 0), S.app(X, S.app(Bc, R)), S.app(S.app(X, Bc), R), hv, Equal.sym(List<&2, Bool>, S.app(S.app(X, Bc), R), S.app(X, S.app(Bc, R)), RB.app.assoc(X, Bc, R))))
  +eS = S5e.RCAN(SP, S.app(X, Bc), R, h3)
  +SA = S.bbits(Rd.seg(D, zr, A))
  +SB = S.bbits(Rd.seg(q, zr, Nat.add(D, A)))
  +e2 = Equal.trans(List<&2, Bool>, S.app(X, Bc), SP, S.app(SA, SB), Equal.sym(List<&2, Bool>, SP, S.app(X, Bc), eS), Ta.sg.split(D, q, zr, A))
  +lB = RB.bits.len(Ce, bufe)
  +lSB = S5e.SGL(q, zr, Nat.add(D, A))
  +eL = Equal.trans(Nat, Nat.add(S.blen(X), S.blen(Bc)), S.blen(S.app(X, Bc)), Nat.add(S.blen(SA), S.blen(SB)), Equal.sym(Nat, S.blen(S.app(X, Bc)), Nat.add(S.blen(X), S.blen(Bc)), RB.app.len(X, Bc)),
    Equal.trans(Nat, S.blen(S.app(X, Bc)), S.blen(S.app(SA, SB)), Nat.add(S.blen(SA), S.blen(SB)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.app(X, Bc), S.app(SA, SB), e2), RB.app.len(SA, SB)))
  +hBle = Nt.le.rwb(S.blen(SB), Ce, S.blen(Bc), Equal.sym(Nat, S.blen(Bc), Ce, lB), Nt.le.rw(S.blen(SB), Ta.d8(q), Ce, lSB, hq))
  +hAD = Equal.trans(Bool, Nat.is_lt(Pk.lenn(z), Nat.add(A, D)), Nat.is_lt(Pk.lenn(z), B), False{}, Equal.cong(Nat, Bool, t => Nat.is_lt(Pk.lenn(z), t), Nat.add(A, D), B, eD), hB)
  S5e.END.k(List.drop(&2, U32, z, A), D, X, Ce, bufe, q, SA, SB, SGTM(z, A, D, hAD), lSB, hq8, S5e.LSPL(X, Bc, SA, SB, e2, S5e.ALE(S.blen(X), S.blen(Bc), S.blen(SA), S.blen(SB), eL, hBle)))

# The start
# ---------

def TRI(+x: List<&2, U32>, +out: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +e: {a == b : List<&2, U32>}, v: Sp.Inflate<x, out, a>) -> Sp.Inflate<x, out, b>:
  %e : Sp.Inflate<x, out, _>
  v

# the tail moved along an equation
def RPM(+x: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +e: {a == b : List<&2, U32>}, s: Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<x, out, a>>) -> Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<x, out, b>>:
  match s:
    case (+out, v):
      (out, TRI(x, out, a, b, e, v))

# MSTART's numbers: the end byte B = Pe - Ce / 8 is ze, A <= B
def MSTART.q(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +ze: U64.U64, +hze: {Nat.is_lt(Pk.lenn(z), U64.to_nat(ze)) == False{} : Bool}, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +A: Nat,
    +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), W) == True{} : Bool},
    +hdone: {U64.eq(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), ze) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hv2: {S5m.zv(z, k, A, 0n, 0) == S.app(St.encp(fs, ps, 0n), S5m.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>},
    +hw2: {Dc.wfg(fs, [], Q) == True{} : Bool}, +hpk2: {St.padsok(fs, ps, 0n) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +eL: {Nat.add(Ta.d8(A), Nat.add(S.blen(St.encp(fs, ps, 0n)), Hb.rC(re))) == Ta.d8(Nat.add(I, Hb.rP(re))) : Nat}, qq: S5f.Q8T<Hb.rC(re)>)
    -> Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<List.drop(&2, U32, z, A), out, List.drop(&2, U32, z, U64.to_nat(ze))>>:
  match qq:
    case S5f.Q8T{+h1, +h2}:
      +Pe = Nat.add(I, Hb.rP(re))
      +Ce = Hb.rC(re)
      +bufe = Hb.rbuf(re)
      +X = St.encp(fs, ps, 0n)
      +XC = Nat.add(S.blen(X), Ce)
      +q = C2.halfk(3n, Ce)
      +qu = U32.shrn(Hb.rcnt(re), 3n)
      +p = Hb.rP(re)
      # A + q <= Pe: 8 (A + q) = 8 A + 8 q <= 8 A + Ce <= 8 Pe
      +hd8 = Nt.le.rwb(Ta.d8(Nat.add(A, q)), Nat.add(Ta.d8(A), XC), Ta.d8(Pe), eL,
        Nt.le.rw(Ta.d8(Nat.add(A, q)), Nat.add(Ta.d8(A), Ta.d8(q)), Nat.add(Ta.d8(A), XC), Ta.d8.add(A, q),
          Nt.add.le.r(Ta.d8(A), Ta.d8(q), XC, Nt.le.trans(Ta.d8(q), Ce, XC, h1, Nt.le.addl(S.blen(X), Ce)))))
      +hAq = Nt.nlt.le(Nat.add(A, q), Pe, Ta.d8.ge(Pe, Nat.add(A, q), Nt.le.nlt(Ta.d8(Nat.add(A, q)), Ta.d8(Pe), hd8)))
      +hqP = Nt.le.nlt(q, Pe, Nt.le.trans(q, Nat.add(A, q), Pe, Nt.le.addl(A, q), hAq))
      +B = Nat.sub(Pe, q)
      +eB = Equal.trans(Nat, Nat.add(B, q), Nat.add(q, B), Pe, Arr.C4.Nat.add_comm(B, q), Rd.add.sub(q, Pe, Nt.nlt.le(q, Pe, hqP)))
      +hAB = LECL(q, A, B, Nt.le.rw(Nat.add(q, A), Nat.add(A, q), Nat.add(q, B), Arr.C4.Nat.add_comm(q, A), Nt.le.rwb(Nat.add(A, q), Pe, Nat.add(q, B), Equal.trans(Nat, Pe, Nat.add(B, q), Nat.add(q, B), Equal.sym(Nat, Nat.add(B, q), Pe, eB), Arr.C4.Nat.add_comm(B, q)), hAq)))
      # the end byte: end_at's value is B, and it is ze
      +hBW = Nt.lelt(B, Pe, W, Rd.sub.lt(Pe, q, 1n+Pe, Nt.lt.self(Pe)), hwr)
      +hP = Hb.ri.P(re, hr)
      +e8 = Equal.trans(Nat, U32.to_nat(qu), C2.halfk(3n, U32.to_nat(Hb.rcnt(re))), q, C2.shrn.nat(Hb.rcnt(re), 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(Hb.rcnt(re)), Ce, Hb.ri.C(re, hr)))
      +hc = Equal.trans(Bool, Nat.is_lt(p, q), Nat.is_lt(U32.to_nat(Hb.rpos(re)), U32.to_nat(qu)), U32.is_lt(Hb.rpos(re), qu),
        Equal.trans(Bool, Nat.is_lt(p, q), Nat.is_lt(U32.to_nat(Hb.rpos(re)), q), Nat.is_lt(U32.to_nat(Hb.rpos(re)), U32.to_nat(qu)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, q), p, U32.to_nat(Hb.rpos(re)), Equal.sym(Nat, U32.to_nat(Hb.rpos(re)), p, hP)),
          Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(Hb.rpos(re)), x), q, U32.to_nat(qu), Equal.sym(Nat, U32.to_nat(qu), q, e8))),
        Equal.sym(Bool, U32.is_lt(Hb.rpos(re), qu), Nat.is_lt(U32.to_nat(Hb.rpos(re)), U32.to_nat(qu)), Arr.AR.u32.lt(Hb.rpos(re), qu)))
      +at = Wd.end_at(U32.is_lt(Hb.rpos(re), qu), inb, Hb.rpos(re), qu)
      +eA = We.ENDC(inb, I, hI, W, hW, Hb.rpos(re), qu, p, q, hP, e8, B, eB, hBW, U32.is_lt(Hb.rpos(re), qu), hc)
      +eZ = Pk.eq.true(U64.to_nat(at), U64.to_nat(ze), Equal.trans(Bool, Nat.is_eq(U64.to_nat(at), U64.to_nat(ze)), U64.eq(at, ze), True{}, Equal.sym(Bool, U64.eq(at, ze), Nat.is_eq(U64.to_nat(at), U64.to_nat(ze)), UP.EQ(at, ze)), hdone))
      +eBZ = Equal.trans(Nat, B, U64.to_nat(at), U64.to_nat(ze), Equal.sym(Nat, U64.to_nat(at), B, eA), eZ)
      +hBz = Equal.trans(Bool, Nat.is_lt(Pk.lenn(z), B), Nat.is_lt(Pk.lenn(z), U64.to_nat(ze)), False{}, Equal.cong(Nat, Bool, t => Nat.is_lt(Pk.lenn(z), t), B, U64.to_nat(ze), eBZ), hze)
      pd = END.m(z, k, X, Pe, Ce, bufe, A, B, q, eB, h1, h2, hAB, hBz, hPE, hv2)
      +zA = List.drop(&2, U32, z, A)
      +D = Nat.sub(B, A)
      +eT2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, zA, D), List.drop(&2, U32, z, Nat.add(A, D)), List.drop(&2, U32, z, U64.to_nat(ze)), Wp.ddrop(z, A, D),
        Equal.cong(Nat, List<&2, U32>, t => List.drop(&2, U32, z, t), Nat.add(A, D), U64.to_nat(ze), Equal.trans(Nat, Nat.add(A, D), B, U64.to_nat(ze), Rd.add.sub(A, B, hAB), eBZ)))
      RPM(zA, List.drop(&2, U32, zA, D), List.drop(&2, U32, z, U64.to_nat(ze)), eT2, S5e.TOP.k(zA, ISBD(z, isb, A), D, fs, ps, Q, eQ, hpk2, hw2, hne, pd))

def MSTART.k(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +ze: U64.U64, +hze: {Nat.is_lt(Pk.lenn(z), U64.to_nat(ze)) == False{} : Bool}, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +A: Nat, +hA: {Nat.is_lt(Pk.lenn(z), A) == False{} : Bool},
    +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.eq(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), ze) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool},
    +m: Wm.Mp, +hv: {S5m.zv(z, k, A, 0n, 0) == S.app(Wm.menc(m), S5m.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>},
    +hw: {Wm.mwf(m, S5m.Hc(0n), Q) == True{} : Bool}, +hpk: {Ws.mpk(m) == True{} : Bool}, +ho: {Nat.add(S5m.mof(m), S.blen(S5m.zv(z, k, A, 0n, 0))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5m.mcur(m)) : Nat}, sh: S5m.SHP<S5m.DH{False{}}, m>)
    -> Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<List.drop(&2, U32, z, A), out, List.drop(&2, U32, z, U64.to_nat(ze))>>:
  match sh:
    case S5m.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
      +M : Wm.Mp = Wm.MH{o, fs, ps}
      +zr = Lk.rev_onto(z, [])
      +Ez = Nat.add(Pk.lenn(zr), k)
      +Pe = Nat.add(I, Hb.rP(re))
      +Ce = Hb.rC(re)
      +bufe = Hb.rbuf(re)
      +Ze = S5m.zv(z, k, Pe, Ce, bufe)
      +X = St.encp(fs, ps, 0n)
      +hAz = Equal.trans(Bool, Nat.is_lt(Pk.lenn(zr), A), Nat.is_lt(Pk.lenn(z), A), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, A), Pk.lenn(zr), Pk.lenn(z), Lk.ro.len0(z)), hA)
      +hAE = Nt.le.nlt(A, Ez, Nt.le.trans(A, Pk.lenn(zr), Ez, Nt.nlt.le(A, Pk.lenn(zr), hAz), Nt.le.addr(Pk.lenn(zr), k)))
      +eAE = Z.add.sub(A, Ez, hAE)
      +dE = Equal.trans(Nat, Ta.d8(Ez), Ta.d8(Nat.add(A, Nat.sub(Ez, A))), Nat.add(Ta.d8(A), Ta.d8(Nat.sub(Ez, A))), Equal.cong(Nat, Nat, t => Ta.d8(t), Ez, Nat.add(A, Nat.sub(Ez, A)), Equal.sym(Nat, Nat.add(A, Nat.sub(Ez, A)), Ez, eAE)), Ta.d8.add(A, Nat.sub(Ez, A)))
      +l0 = S5m.ZVL(z, k, A, 0n, 0)
      +ho2 = Equal.trans(Nat, Nat.add(o, Ta.d8(Nat.sub(Ez, A))), Nat.add(S5m.mof(m), S.blen(S5m.zv(z, k, A, 0n, 0))), Nat.add(Ta.d8(Ez), 0n),
        Equal.trans(Nat, Nat.add(o, Ta.d8(Nat.sub(Ez, A))), Nat.add(o, S.blen(S5m.zv(z, k, A, 0n, 0))), Nat.add(S5m.mof(m), S.blen(S5m.zv(z, k, A, 0n, 0))),
          Equal.cong(Nat, Nat, t => Nat.add(o, t), Ta.d8(Nat.sub(Ez, A)), S.blen(S5m.zv(z, k, A, 0n, 0)), Equal.sym(Nat, S.blen(S5m.zv(z, k, A, 0n, 0)), Ta.d8(Nat.sub(Ez, A)), l0)),
          Equal.cong(Wm.Mp, Nat, x => Nat.add(S5m.mof(x), S.blen(S5m.zv(z, k, A, 0n, 0))), M, m, Equal.sym(Wm.Mp, m, M, hm))),
        Equal.trans(Nat, Nat.add(S5m.mof(m), S.blen(S5m.zv(z, k, A, 0n, 0))), Nat.add(Ta.d8(Ez), S5m.mcur(m)), Nat.add(Ta.d8(Ez), 0n), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(Ta.d8(Ez), S5m.mcur(x)), m, M, hm)))
      +eo = RCN(o, Ta.d8(A), Ta.d8(Nat.sub(Ez, A)), Equal.trans(Nat, Nat.add(o, Ta.d8(Nat.sub(Ez, A))), Nat.add(Ta.d8(Ez), 0n), Nat.add(Ta.d8(A), Ta.d8(Nat.sub(Ez, A))), ho2, Equal.trans(Nat, Nat.add(Ta.d8(Ez), 0n), Ta.d8(Ez), Nat.add(Ta.d8(A), Ta.d8(Nat.sub(Ez, A))), Arr.C4.Nat.add_zero(Ta.d8(Ez)), dE)))
      +eo8 = Equal.trans(Nat, o, Ta.d8(A), Nat.add(Wr.d8(A), 0n), eo, Equal.sym(Nat, Nat.add(Wr.d8(A), 0n), Wr.d8(A), Arr.C4.Nat.add_zero(Wr.d8(A))))
      +eX = Equal.trans(List<&2, Bool>, St.encp(fs, ps, o), St.encp(fs, ps, Nat.add(Wr.d8(A), 0n)), X, Equal.cong(Nat, List<&2, Bool>, t => St.encp(fs, ps, t), o, Nat.add(Wr.d8(A), 0n), eo8), ENCP8(fs, ps, A, 0n))
      +hv2 = Equal.trans(List<&2, Bool>, S5m.zv(z, k, A, 0n, 0), S.app(Wm.menc(m), Ze), S.app(X, Ze), hv,
        Equal.trans(List<&2, Bool>, S.app(Wm.menc(m), Ze), S.app(St.encp(fs, ps, o), Ze), S.app(X, Ze), Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(Wm.menc(x), Ze), m, M, hm), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Ze), St.encp(fs, ps, o), X, eX)))
      +hw2 = Equal.trans(Bool, Dc.wfg(fs, [], Q), Wm.mwf(m, S5m.Hc(0n), Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, S5m.Hc(0n), Q), M, m, Equal.sym(Wm.Mp, m, M, hm)), hw)
      +hpk2 = Equal.trans(Bool, St.padsok(fs, ps, 0n), Ws.mpk(m), True{},
        Equal.trans(Bool, St.padsok(fs, ps, 0n), St.padsok(fs, ps, o), Ws.mpk(m),
          Equal.trans(Bool, St.padsok(fs, ps, 0n), St.padsok(fs, ps, Nat.add(Wr.d8(A), 0n)), St.padsok(fs, ps, o), Equal.sym(Bool, St.padsok(fs, ps, Nat.add(Wr.d8(A), 0n)), St.padsok(fs, ps, 0n), PSK8(fs, ps, A, 0n)),
            Equal.cong(Nat, Bool, t => St.padsok(fs, ps, t), Nat.add(Wr.d8(A), 0n), o, Equal.sym(Nat, o, Nat.add(Wr.d8(A), 0n), eo8))),
          Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), M, m, Equal.sym(Wm.Mp, m, M, hm))), hpk)
      +el = Equal.cong(S5m.SD, Bool, x => S5m.sdl(x), S5m.DH{False{}}, S5m.DH{last}, he)
      +hne = Equal.trans(Bool, Dc.isnilF(fs), last, False{}, hl, Equal.sym(Bool, False{}, last, el))
      # the lengths: 8 A + |X| + Ce = 8 Pe
      +lPe = S5m.ZVL(z, k, Pe, Ce, bufe)
      +ePE = Z.add.sub(Pe, Ez, hPE)
      +dP = Equal.trans(Nat, Ta.d8(Ez), Ta.d8(Nat.add(Pe, Nat.sub(Ez, Pe))), Nat.add(Ta.d8(Pe), Ta.d8(Nat.sub(Ez, Pe))), Equal.cong(Nat, Nat, t => Ta.d8(t), Ez, Nat.add(Pe, Nat.sub(Ez, Pe)), Equal.sym(Nat, Nat.add(Pe, Nat.sub(Ez, Pe)), Ez, ePE)), Ta.d8.add(Pe, Nat.sub(Ez, Pe)))
      +lv = Equal.trans(Nat, Ta.d8(Nat.sub(Ez, A)), S.blen(S5m.zv(z, k, A, 0n, 0)), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(Nat.sub(Ez, Pe)))), Equal.sym(Nat, S.blen(S5m.zv(z, k, A, 0n, 0)), Ta.d8(Nat.sub(Ez, A)), l0),
        Equal.trans(Nat, S.blen(S5m.zv(z, k, A, 0n, 0)), S.blen(S.app(X, Ze)), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(Nat.sub(Ez, Pe)))), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S5m.zv(z, k, A, 0n, 0), S.app(X, Ze), hv2),
          Equal.trans(Nat, S.blen(S.app(X, Ze)), Nat.add(S.blen(X), S.blen(Ze)), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(Nat.sub(Ez, Pe)))), RB.app.len(X, Ze), Equal.cong(Nat, Nat, t => Nat.add(S.blen(X), t), S.blen(Ze), Nat.add(Ce, Ta.d8(Nat.sub(Ez, Pe))), lPe))))
      +XC = Nat.add(S.blen(X), Ce)
      +eT = Equal.trans(Nat, Nat.add(Nat.add(Ta.d8(A), XC), Ta.d8(Nat.sub(Ez, Pe))), Nat.add(Ta.d8(A), Nat.add(XC, Ta.d8(Nat.sub(Ez, Pe)))), Nat.add(Ta.d8(Pe), Ta.d8(Nat.sub(Ez, Pe))), Arr.C4.Nat.add_assoc(Ta.d8(A), XC, Ta.d8(Nat.sub(Ez, Pe))),
        Equal.trans(Nat, Nat.add(Ta.d8(A), Nat.add(XC, Ta.d8(Nat.sub(Ez, Pe)))), Nat.add(Ta.d8(A), Ta.d8(Nat.sub(Ez, A))), Nat.add(Ta.d8(Pe), Ta.d8(Nat.sub(Ez, Pe))),
          Equal.cong(Nat, Nat, t => Nat.add(Ta.d8(A), t), Nat.add(XC, Ta.d8(Nat.sub(Ez, Pe))), Ta.d8(Nat.sub(Ez, A)), Equal.trans(Nat, Nat.add(XC, Ta.d8(Nat.sub(Ez, Pe))), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(Nat.sub(Ez, Pe)))), Ta.d8(Nat.sub(Ez, A)), Arr.C4.Nat.add_assoc(S.blen(X), Ce, Ta.d8(Nat.sub(Ez, Pe))), Equal.sym(Nat, Ta.d8(Nat.sub(Ez, A)), Nat.add(S.blen(X), Nat.add(Ce, Ta.d8(Nat.sub(Ez, Pe)))), lv))),
          Equal.trans(Nat, Nat.add(Ta.d8(A), Ta.d8(Nat.sub(Ez, A))), Ta.d8(Ez), Nat.add(Ta.d8(Pe), Ta.d8(Nat.sub(Ez, Pe))), Equal.sym(Nat, Ta.d8(Ez), Nat.add(Ta.d8(A), Ta.d8(Nat.sub(Ez, A))), dE), dP)))
      +eL = RCN(Nat.add(Ta.d8(A), XC), Ta.d8(Pe), Ta.d8(Nat.sub(Ez, Pe)), eT)
      MSTART.q(z, isb, k, ze, hze, Q, eQ, A, inb, I, hI, re, hr, U64.up(64n, 1n), {==}, hwr, hdone, hPE, fs, ps, hv2, hw2, hpk2, hne, eL, S5f.Q8(Ce))
    case S5m.PU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +ts, +fin, +o, +fs, +ps, +hx, +he, +hm}:
      S5m.NDH(Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<List.drop(&2, U32, z, A), out, List.drop(&2, U32, z, U64.to_nat(ze))>>, S5m.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}, False{}, he, {==})
    case S5m.PS{+left, +bs, +fin, +o, +fs, +ps, +hb, +hz2, +he, +hm}:
      S5m.NDH(Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<List.drop(&2, U32, z, A), out, List.drop(&2, U32, z, U64.to_nat(ze))>>, S5m.DS{left, fin}, False{}, he, {==})
    case S5m.PE{+o, +ps, +he, +hm}:
      S5m.NDH(Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<List.drop(&2, U32, z, A), out, List.drop(&2, U32, z, U64.to_nat(ze))>>, S5m.DE{}, False{}, he, {==})


# Exported: the start at a member. s5rm's RT at the member's first state
# (reader at byte A <= |z|, empty buffer, no output, before the first
# header, last False), its stream ending exactly at ze <= |z|: drop(A, z)
# inflates to some out with the tail drop(ze, z)
def MSTART(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +ze: U64.U64, +hze: {Nat.is_lt(Pk.lenn(z), U64.to_nat(ze)) == False{} : Bool}, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +A: Nat, +hA: {Nat.is_lt(Pk.lenn(z), A) == False{} : Bool}, t: S5m.RT<z, k, ze, Q, A, 0n, 0, 0n, S5m.DH{False{}}>)
    -> Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<List.drop(&2, U32, z, A), out, List.drop(&2, U32, z, U64.to_nat(ze))>>:
  match t:
    case S5m.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      MSTART.k(z, isb, k, ze, hze, Q, eQ, A, hA, inb, I, hI, re, hr, hwr, hdone, hPE, m, hv, hw, hpk, ho, sh)
