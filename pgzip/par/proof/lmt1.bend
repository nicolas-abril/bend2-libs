# A region's key from the chain (PAR-PLAN.md 10, for lft's SPGK): the
# chain's reader invariant in a member's data (gs4's RM: wstep's INV at the
# floor mem_floor(pos, seen), the view's eof) at a block head whose buffer
# check passed (lchk's okb) gives lgr's MT at the restart snapshot of the
# key (lchk's RESTB): the floor 0 (gmf's INV.z), eof False (the key's byte
# is in the view, so nothing past it was read), and the window filled to
# 32 KiB: by junk bytes J below it when it is short (linvx's MTJ: then
# nothing older is in G), by nothing when it is full.
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../chk.bend as CK
import ../../proof/aseg.bend as As
import ./lgr.bend as Lg1
import ./linvx.bend as Lix
import ./lchk.bend as Lck
import ./lkey.bend as Lky
import ./lmk.bend as Lmk

# Small facts
# -----------

def LLEN(X: List<&2, U32>, +Y: List<&2, U32>) -> {Pk.lenn(Lk.lapp(X, Y)) == Nat.add(Pk.lenn(X), Pk.lenn(Y)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(Lk.lapp(t, Y)), Nat.add(Pk.lenn(t), Pk.lenn(Y)), LLEN(t, Y))

# a + b = Q, a not below Q: b is 0
def J0(a: Nat, +b: Nat, Q: Nat, +e: {Nat.add(a, b) == Q : Nat}, +h: {Nat.is_lt(a, Q) == False{} : Bool}) -> {b == 0n : Nat}:
  match a Q:
    case 0n 0n:
      e
    case 0n 1n+q:
      Arr.C1.Bool.clash.tf({b == 0n : Nat}, h)
    case 1n+p 0n:
      Nt.clash0({b == 0n : Nat}, Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, e))
    case 1n+p 1n+q:
      J0(p, b, q, Equal.cong(Nat, Nat, k => Nt.prd(k), 1n+Nat.add(p, b), 1n+q, e), h)

def JN(J: List<&2, U32>, +h: {Pk.lenn(J) == 0n : Nat}) -> {J == [] : List<&2, U32>}:
  match J:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Nt.clash0({Con{x, t} == [] : List<&2, U32>}, Pk.lenn(t), Equal.sym(Nat, 1n+Pk.lenn(t), 0n, h))

# a window short of Q bytes has nothing older
def GNIL(G: List<&2, U32>, +os: List<&2, U32>, +Q: Nat, +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +hc: {Nat.is_lt(Pk.lenn(os), Q) == True{} : Bool}) -> {G == [] : List<&2, U32>}:
  match G:
    case Nil{}:
      {==}
    case Con{+g, +q}:
      Arr.C1.Bool.clash.tf({Con{g, q} == [] : List<&2, U32>}, Equal.trans(Bool, True{}, Nat.is_lt(Pk.lenn(os), Q), False{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(os), Q), True{}, hc), hg))

# INV's parts
# -----------

# the window's size is pos
def INV.gok(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> {Wh.gok(os, G, Q) == False{} : Bool}:
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  match g3:
                    case (+hp, +g4):
                      match g4:
                        case (+hg, +g5):
                          hg

# Exported: the same invariant at another pos of the window's size
def INVP(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +pos2: U32, +s: Ws.Sp,
    +hp2: {U32.to_nat(pos2) == Pk.lenn(os) : Nat}, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos2, s):
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  match g3:
                    case (+hp, +g4):
                      ((hi, (hP, (hV, (hp2, g4)))), q)

# Exported: eof weakened to False at a header snapshot whose reader is
# not past the view (no byte after it was read)
def INVF(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool,
    +hN: {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool}, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{r, o, fs, ps, last})) -> Ws.INV(mfl, xb, z, I, N, False{}, T, Q, F, G, os, pos, Ws.SH{r, o, fs, ps, last}):
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              ((hi, (hN, g2)), q)

# MT's parts
# ----------

def MT.gok(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>,
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> {Wh.gok(os, G, Q) == False{} : Bool}:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      INV.gok(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI)

# Exported: MT at another pos of the window's size
def MTP(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +pos2: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>,
    +hp2: {U32.to_nat(pos2) == Pk.lenn(os) : Nat}, +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> Lg1.MT<K, out, z, I, N, Q, G, os, pos2, s, done, D>:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      Lg1.MT{o, tl, o2, pad, B, INVP(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, pos2, s, hp2, hI), hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hxm}

# The window filled to Q bytes
# ----------------------------

def MTW.t(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool, +done: List<&2, U32>, +D: List<&2, U32>, +J: List<&2, U32>,
    +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +hp2: {U32.to_nat(pos2) == Q : Nat}, +hG: {G == [] : List<&2, U32>}, +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, last}, done, D>)
    -> Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, G, Lk.lapp(os, J), pos2, Ws.SH{r, oN, fs, ps, last}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>:
  +hq = Equal.trans(Nat, U32.to_nat(pos2), Q, Pk.lenn(Lk.lapp(os, J)), hp2, Equal.sym(Nat, Pk.lenn(Lk.lapp(os, J)), Q, Equal.trans(Nat, Pk.lenn(Lk.lapp(os, J)), Nat.add(Pk.lenn(os), Pk.lenn(J)), Q, LLEN(os, J), hl)))
  %Equal.sym(List<&2, U32>, G, [], hG) : Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, _, Lk.lapp(os, J), pos2, Ws.SH{r, oN, fs, ps, last}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>
  Lix.MTJ(K, out, z, I, N, Q, os, J, pos, pos2, r, oN, fs, ps, last, done, D, hq, (%hG : Lg1.MT<K, out, z, I, N, Q, _, os, pos, Ws.SH{r, oN, fs, ps, last}, done, D>; mt))

def MTW.f(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool, +done: List<&2, U32>, +D: List<&2, U32>, +J: List<&2, U32>,
    +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +hp2: {U32.to_nat(pos2) == Q : Nat}, +hc: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, last}, done, D>)
    -> Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, G, Lk.lapp(os, J), pos2, Ws.SH{r, oN, fs, ps, last}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>:
  +h0 = J0(Pk.lenn(os), Pk.lenn(J), Q, hl, hc)
  +hJ = JN(J, h0)
  +hO = Equal.trans(Nat, Pk.lenn(os), Nat.add(Pk.lenn(os), 0n), Q, Equal.sym(Nat, Nat.add(Pk.lenn(os), 0n), Pk.lenn(os), Arr.C4.Nat.add_zero(Pk.lenn(os))),
    Equal.trans(Nat, Nat.add(Pk.lenn(os), 0n), Nat.add(Pk.lenn(os), Pk.lenn(J)), Q, Equal.cong(Nat, Nat, k => Nat.add(Pk.lenn(os), k), 0n, Pk.lenn(J), Equal.sym(Nat, Pk.lenn(J), 0n, h0)), hl))
  %Equal.sym(List<&2, U32>, J, [], hJ) : Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(_, []), out), z, I, N, Q, G, Lk.lapp(os, _), pos2, Ws.SH{r, oN, fs, ps, last}, List.append(&2, U32, Lk.rev_onto(_, []), done), D>
  %Equal.sym(List<&2, U32>, Lk.lapp(os, []), os, Lk.lapp.nil(os)) : Lg1.MT<K, out, z, I, N, Q, G, _, pos2, Ws.SH{r, oN, fs, ps, last}, done, D>
  MTP(K, out, z, I, N, Q, G, os, pos, pos2, Ws.SH{r, oN, fs, ps, last}, done, D, Equal.trans(Nat, U32.to_nat(pos2), Q, Pk.lenn(os), hp2, Equal.sym(Nat, Pk.lenn(os), Q, hO)), mt)

def MTW.c(c: Bool, +K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool, +done: List<&2, U32>, +D: List<&2, U32>, +J: List<&2, U32>,
    +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +hp2: {U32.to_nat(pos2) == Q : Nat}, +hc: {Nat.is_lt(Pk.lenn(os), Q) == c : Bool}, +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, last}, done, D>)
    -> Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, G, Lk.lapp(os, J), pos2, Ws.SH{r, oN, fs, ps, last}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>:
  match c:
    case True{}:
      MTW.t(K, out, z, I, N, Q, G, os, pos, pos2, r, oN, fs, ps, last, done, D, J, hl, hp2, GNIL(G, os, Q, MT.gok(K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, last}, done, D, mt), hc), mt)
    case False{}:
      MTW.f(K, out, z, I, N, Q, G, os, pos, pos2, r, oN, fs, ps, last, done, D, J, hl, hp2, hc, mt)

# Exported: MT over the window os then J, Q bytes in all (J's bytes stand
# before the output when it is short; J is empty when it is full)
def MTW(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool, +done: List<&2, U32>, +D: List<&2, U32>, +J: List<&2, U32>,
    +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +hp2: {U32.to_nat(pos2) == Q : Nat}, +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, last}, done, D>)
    -> Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, G, Lk.lapp(os, J), pos2, Ws.SH{r, oN, fs, ps, last}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>:
  MTW.c(Nat.is_lt(Pk.lenn(os), Q), K, out, z, I, N, Q, G, os, pos, pos2, r, oN, fs, ps, last, done, D, J, hl, hp2, {==}, mt)

# The key
# -------

# the restart snapshot's reader at the key of the reader r
def rk(+z: List<&2, U32>, +I: Nat, +N: Nat, +r: Hb.RS) -> Hb.RS:
  As.r0(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)))))

def H32(+Q: Nat, +hQ: {S.p2(15n) == Q : Nat}) -> {U32.to_nat(32768) == Q : Nat}:
  Equal.trans(Nat, U32.to_nat(32768), S.p2(15n), Q, Mf.U15(), hQ)

# Exported: the chain's member state (RM's parts) at a block head, not the
# last block, its buffer check passed and the key's byte in the view: MT at
# the key's restart snapshot over the window os then J (Q bytes)
def MTK(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +mfl: U32, +eof: Bool, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat},
    +hI: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}),
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2),
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +J: List<&2, U32>, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat})
    -> Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, G, Lk.lapp(os, J), 32768, Ws.SH{rk(z, I, N, r), oN, fs, ps, False{}}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>:
  +T = Gb.TM(pad, List.drop(&2, U32, z, B), z)
  +F = St.onto(o, St.onto(done, []))
  +i1 = Lck.RESTB(mfl, 8n, {==}, z, I, N, d, eof, Q, T, F, G, os, pos, r, oN, fs, ps, hd, h2, h6, hzI, hE, hEd, n, hn, hT, hI, hbn, hck)
  +i2 = Mf.INV.z(mfl, 8n, z, I, N, eof, T, Q, hQ, F, G, os, pos, Ws.SH{rk(z, I, N, r), oN, fs, ps, False{}}, i1)
  +i3 = INVF(0, 8n, z, I, N, eof, T, Q, F, G, os, pos, rk(z, I, N, r), oN, fs, ps, False{}, Nt.lt.nsucc(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N, hbn), i2)
  MTW(K, out, z, I, N, Q, G, os, pos, 32768, rk(z, I, N, r), oN, fs, ps, False{}, done, D, J, hl, H32(Q, hQ), Lg1.MT{o, tl, o2, pad, B, i3, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, Lmk.RKM(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)))), Lky.DEC8L(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))))})
