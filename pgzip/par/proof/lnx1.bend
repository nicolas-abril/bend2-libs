# MT at a region's end, in its own view (PAR-PLAN.md 10, item 1): the
# region's reader (lgr's RL: MT over the chunk's bytes os, at a block head,
# not the last) has its window cut to the last Q bytes (MTNP: lgr's MTN
# with the window's size p a parameter), then, the end reader's buffer
# check passed (chain.bend's en_ck, lfin's xok), lmt4's MTKP gives MT at
# the restart snapshot r0 where the next region is taken. MTV moves an MT
# to a later view that starts at or before the reader's first byte.
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wout.bend as Wo
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gd6.bend as Gd6
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../chk.bend as CK
import ./lgr.bend as Lg1
import ./lchk.bend as Lck
import ./lmk.bend as Lmk
import ./lmt1.bend as Lm1
import ./lmt4.bend as Lm4
import ./lview.bend as Lv
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/wfill.bend as Wf

def ADD0(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+b:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(b, 0n), b, ADD0(b))

# Exported: lgr's MTN at the window's size p (U32.to_nat(p) == Q, 2^15 as
# p2(e15)): the window cut to its last Q bytes, the rest moved to G
def MTNP(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat},
    +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> Lg1.MT<K, out, z, I, N, Q, Lk.lapp(Wo.dp(Q, os), G), Wo.tk(Q, os), p, s, done, D>:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      +a = Wo.tk(Q, os)
      +b = Wo.dp(Q, os)
      +eL = Wo.tk.len(Q, os, hB)
      +hB2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(a), Q), Nat.is_lt(Q, Q), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Q), Pk.lenn(a), Q, eL), Pk.lt.irrefl(Q))
      Lg1.MT{o, tl, o2, pad, B, Gd6.OSLX(0, 0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI, Q, p, Equal.trans(Nat, U32.to_nat(p), Q, Pk.lenn(a), hp, Equal.sym(Nat, Pk.lenn(a), Q, eL)), hB2, Mf.MWZ.dn(Ws.smod(s), os, a, Q, Lm4.Q15(Q, e15, h15, hQ), hB2, Mf.INV.m(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI))),
        hpd, hT, hBz, hIB, htl, hob,
        Equal.trans(List<&2, U32>, Lk.lapp(a, Lk.lapp(b, G)), Lk.lapp(Lk.lapp(a, b), G), St.onto(D, St.onto(done, [])), Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(a, b), G), Lk.lapp(a, Lk.lapp(b, G)), Lk.lapp.assoc(a, b, G)),
          Equal.trans(List<&2, U32>, Lk.lapp(Lk.lapp(a, b), G), Lk.lapp(os, G), St.onto(D, St.onto(done, [])), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G), Lk.lapp(a, b), os, Wo.tk.dp(Q, os)), hD)), hout, gz, hxm}

# MTKP on a record's fields, the window full (J = [])
def MTE.k(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +hl: {Pk.lenn(os) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat},
    mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>)
    -> Lg1.MT<K, out, z, I, N, Q, G, Lk.lapp(os, []), p, Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, done, D>:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      Lm4.MTKP(K, out, z, I, N, n, d, Q, 0, False{}, G, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, hd, h2, h6, hn, hzI, {==}, hEd, e15, h15, hQ, hI, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck,
        [], Equal.trans(Nat, Nat.add(Pk.lenn(os), 0n), Pk.lenn(os), Q, ADD0(Pk.lenn(os)), hl), p, hp)

# Exported: a region's end reader at a block head, not the last, over the
# chunk's bytes os (at least Q of them), its buffer check passed and the
# snapshot's byte in the view: MT at the restart snapshot rk(z, I, N, r)
# (lmt1), over the window's last Q bytes, at pos p
def MTE(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat},
    mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>)
    -> Lg1.MT<K, out, z, I, N, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, done, D>:
  MTE.k(K, out, z, I, N, n, d, Q, Lk.lapp(Wo.dp(Q, os), G), Wo.tk(Q, os), p, r, oN, fs, ps, done, D, hd, h2, h6, hn, hzI, hEd, e15, h15, hQ, hbn, hck, Wo.tk.len(Q, os, hB), p, hp,
    MTNP(K, out, z, I, N, Q, e15, h15, hQ, p, hp, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D, hB, mt))

# Exported: MT moved to the view Sx bytes on (N2 bytes, not shorter than
# what is left of this one), the reader's first byte in it (lview's INVV
# and HBS)
def MTV(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>,
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +hq: {Nat.is_lt(Hb.rP(Ws.srd(s)), Nat.add(C2.halfk(3n, Hb.rC(Ws.srd(s))), Sx)) == False{} : Bool},
    +hk2: {Lmk.mid(Ws.srd(Wf.ssh(s, sw, Sx))) == False{} : Bool}, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> Lg1.MT<K, out, z, Nat.add(I, Sx), N2, Q, G, os, pos, Wf.ssh(s, sw, Sx), done, D>:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      Lg1.MT{o, tl, o2, pad, B,
        Lv.INVV(0, 8n, z, I, N, False{}, Sx, N2, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, sw, hs, s, hI, {==}, hN, Lv.GES(Hb.rP(Ws.srd(s)), C2.halfk(3n, Hb.rC(Ws.srd(s))), Sx, hq)),
        hpd, hT, hBz, Lv.HBS(0, z, I, N, False{}, pad, B, Q, St.onto(o, St.onto(done, [])), G, os, pos, s, Sx, hI, hT, hBz, hq), htl, hob, hD, hout, gz, hk2}
