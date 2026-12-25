# Soundness (S6, xgs 4): gq3.bend with gwp's PT (gen_gw.py; do not edit).
# JW: the window step; d < 29.
import Base
import ../reader.bend as Rr
import ../sched.bend as Sc
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../../deflate/wdrive.bend as Wd
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/hb1.bend as Hb1
import ../../deflate/proof/hfix.bend as Hx
import ../../deflate/proof/outbuf.bend as Ob
import ../../deflate/proof/outcopy.bend as Oc
import ../../deflate/proof/hufflens.bend as Hl
import ../../deflate/proof/wdrv.bend as Wdr
import ../../deflate/proof/wout.bend as Wo
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/wdi.bend as Wi
import ../../deflate/proof/wdv.bend as Wv
import ../../deflate/proof/wtop.bend as Wt
import ../../u64/u64.bend as U64
import ../../crc32/crc32.bend as Crc32
import ./gmf.bend as Mf
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsb.bend as Gb
import ./gsc.bend as Gc
import ./gsg.bend as Gg
import ./gso.bend as Go
import ./gs4.bend as R4
import ./gsr.bend as Gr
import ../../deflate/proof/wend.bend as Wz
import ./gwp.bend as Gp
import ./gs0.bend as G0
import ./gd1.bend as Gq
import ./gd2.bend as G2d
import ./gd5.bend as Gm
import ./gd6.bend as Gw
import ./gd7.bend as G7
import ./gd9.bend as G9
import ./gds.bend as Gs
import ./gdt.bend as Gt
import ./gw1.bend as Gq1
import ./gq2.bend as Gq2
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Exported: a drop request s drops at most the window's bytes past Q
# (wacc's DB's upper half: wdrive's drop_for keeps the history whatever s)
def DBH(+p: U32, +Pn: Nat, +hp: {U32.to_nat(p) == Pn : Nat}, +s: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hbig: {Nat.is_lt(Nat.add(Q, Nat.add(Q, 3n)), Pn) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U32.to_nat(Wd.drop_for(p, s)), Q), 1n+Pn) == True{} : Bool}:
  +eq = Hl.e32768(Q, hQ)
  +hQP = Nt.lelt(Q, Nat.add(Q, Nat.add(Q, 3n)), Pn, Nt.le.addr(Q, Nat.add(Q, 3n)), hbig)
  +h = Wd.pick(U32.is_lt(32768, p), (p - 32768 : U32), 0)
  +H = U32.to_nat(h)
  +eH = Wc.HQ(U32.is_lt(32768, p), p, Pn, hp, Q, eq, {==}, hQP)
  +x = Wdr.dx(p, s)
  +X = U32.to_nat(x)
  +xhi = Wdr.PK1.go(U32.is_lt(s, h), s, h, {==})
  +eD = Equal.trans(Nat, U32.to_nat(U32.and(x, 4294967292)), Ob.dd(U32.to_nat(U32.shrn(x, 2n))), Ob.dd(Pk.q4(X)), Oc.andm3(x), Equal.cong(Nat, Nat, y => Ob.dd(y), U32.to_nat(U32.shrn(x, 2n)), Pk.q4(X), Pk.idx.q(x)))
  +dX = Nt.le.rw(U32.to_nat(U32.and(x, 4294967292)), Ob.dd(Pk.q4(X)), X, eD, Wdr.QLE(X))
  +dH = Nt.le.trans(U32.to_nat(U32.and(x, 4294967292)), X, H, dX, xhi)
  Nt.le.rwb(Nat.add(U32.to_nat(U32.and(x, 4294967292)), Q), Nat.add(H, Q), Pn, Equal.trans(Nat, Nat.add(H, Q), Nat.add(Q, H), Pn, Arr.C4.Nat.add_comm(H, Q), eH), Nt.add.le.l(U32.to_nat(U32.and(x, 4294967292)), H, Q, dH))

# Exported: Sched's win on a full window: shown, its first drop_for(pos, s)
# bytes dropped (wout's SHIFT), the reader on (gsg's GW without the drive)
def SW(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hl3: {Nat.is_lt(Nat.add(Pk.lenn(os), 3n), Lk.Bd(e)) == True{} : Bool},
    -br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof: Bool, -g: Rr.Gi, +s: U32, +lim: U32)
    -> {Sc.win(Sc.Sv{Rr.Rd{Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}, s, lim) == Sc.Sv{Rr.more(Rr.Rd{Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, s))), os))), (pos - Rr.drop_for(pos, s) : U32), ph, last}, crc, cnt, total, (from - Rr.drop_for(pos, s) : U32), at, eof, Rr.RFull{}}, lim), g} : Sc.Sv}:
  +Dw = Rr.drop_for(pos, s)
  +x = Rr.pick(U32.is_lt(s, Rr.pick(U32.is_lt(32768, pos), (pos - 32768 : U32), 0)), s, Rr.pick(U32.is_lt(32768, pos), (pos - 32768 : U32), 0))
  +Qx = U32.to_nat(U32.shrn(x, 2n))
  +hs = Oc.andm3(x)
  +hq0 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Qx)), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+U32.to_nat(pos)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Qx)), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+U32.to_nat(pos)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+Pk.lenn(os)), Nat.double(Nat.double(Qx)), U32.to_nat(Dw), Equal.sym(Nat, U32.to_nat(Dw), Nat.double(Nat.double(Qx)), hs)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(Dw), 1n+y), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp))),
    Gg.DLE(pos, s))
  +sh = Equal.trans(Array<U32>, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), Nat.double(Nat.double(Qx))), os))), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))),
    Wo.SHIFT(e, h2, os, pos, Dw, Qx, hp, hs, Nt.le.nlt(Nat.double(Nat.double(Qx)), Pk.lenn(os), hq0), hl3),
    Equal.cong(Nat, Array<U32>, k => Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), k), os))), Nat.double(Nat.double(Qx)), U32.to_nat(Dw), Equal.sym(Nat, U32.to_nat(Dw), Nat.double(Nat.double(Qx)), hs)))
  +t4 = Equal.cong(U32, Sc.Sv, y => Sc.Sv{Rr.more(Rr.Rd{Wn.Wz{br, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), y, pos), (pos - y : U32), ph, last}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{}}, lim), g}, U32.and(Dw, 4294967292), Dw, Wdr.M3(x))
  +t5 = Equal.cong(Array<U32>, Sc.Sv, a => Sc.Sv{Rr.more(Rr.Rd{Wn.Wz{br, a, (pos - Dw : U32), ph, last}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{}}, lim), g}, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))), sh)
  Equal.trans(Sc.Sv, Sc.Sv{Rr.more(Rr.Rd{Wn.Wz{br, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), U32.and(Dw, 4294967292), pos), (pos - U32.and(Dw, 4294967292) : U32), ph, last}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{}}, lim), g}, Sc.Sv{Rr.more(Rr.Rd{Wn.Wz{br, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), (pos - Dw : U32), ph, last}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{}}, lim), g}, Sc.Sv{Rr.more(Rr.Rd{Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))), (pos - Dw : U32), ph, last}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{}}, lim), g}, t4, t5)

# a window step's JS moved along an equation of the states it steps from
def JSE.w(+K: R4.Km, -u1: Sc.Sv, -u2: Sc.Sv, +e: {u1 == u2 : Sc.Sv}, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +sd: U32, +b: U64.U64, +c: Nat, h: Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(u1, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(u1), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(u1), sd), 0))) : Nat}>>>>) -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(u2, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(u2), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(u2), sd), 0))) : Nat}>>>>:
  %e : Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(_, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(_), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(_), sd), 0))) : Nat}>>>>
  h

# The window step in a member's data (KF), the RM facts taken apart
def JW.c(+seen: U32, +K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hl: {Rr.out_lim() == lim : U32}, +sd: U32, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: List<&2, U32>, -g: Rr.Gi, +hg: {g == Rr.Gi{inb, size, cin} : Rr.Gi}, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, +b: U64.U64, +c: Nat, +hP: Gp.PT(cin, d, b, c, out, I, N, G, eof), +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +crc: U32, +cnt: U32, +total: U32, +from: U32, +hfrom: {from == pos : U32}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +inv: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s), +hpad: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htr: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hc: {crc == Crc32.list(0, D) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2), +hkf: {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)) == True{} : Bool})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>:
  +hlim3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)), Nat.is_lt(Nat.add(U32.to_nat(Rr.out_lim()), 15n), Lk.Bd(18n)), True{}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(U32.to_nat(l), 15n), Lk.Bd(18n)), lim, Rr.out_lim(), Equal.sym(U32, Rr.out_lim(), lim, hl)), Gt.LIM3R())
  +hlimP = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(lim)), Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(Rr.out_lim())), True{}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(l)), lim, Rr.out_lim(), Equal.sym(U32, Rr.out_lim(), lim, hl)), Gt.LIMQR())
  +hlimQ = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)), Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(lim)), True{}, Equal.cong(Nat, Bool, q => Nat.is_lt(Nat.add(Nat.add(q, Nat.add(q, 3n)), 258n), U32.to_nat(lim)), Q, S.p2(15n), Equal.sym(Nat, S.p2(15n), Q, hQ)), hlimP)
  +hl3 = Nt.lelt(Nat.add(Pk.lenn(os), 3n), Nat.add(U32.to_nat(lim), 3n), Lk.Bd(18n), Nt.add.le.l(Pk.lenn(os), U32.to_nat(lim), 3n, hO), Nt.lt.add3(U32.to_nat(lim), Lk.Bd(18n), hlim3))
  +hb1 = Wv.C258(Nat.add(Q, Nat.add(Q, 3n)), U32.to_nat(pos), Nt.lelt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n), Nt.lt.succ(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim), hlimQ), hkf))
  +hbig = Wf.RWR(Nat.add(Q, Nat.add(Q, 3n)), Pk.lenn(os), U32.to_nat(pos), True{}, Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat), hb1)
  +hi0 = DBH(pos, Pk.lenn(os), hat, sd, Q, hQ, hbig)
  +eDF = Equal.cong(U32, Nat, x => U32.to_nat(x), Rr.drop_for(pos, sd), Wd.drop_for(pos, sd), Gg.DFE(pos, sd))
  +hi2 = Wf.RWL(Nat.add(U32.to_nat(Rr.drop_for(pos, sd)), Q), Nat.add(U32.to_nat(Wd.drop_for(pos, sd)), Q), 1n+Pk.lenn(os), True{}, Equal.cong(Nat, Nat, x => Nat.add(x, Q), U32.to_nat(Rr.drop_for(pos, sd)), U32.to_nat(Wd.drop_for(pos, sd)), eDF), hi0)
  +hDle = Nt.le.trans(U32.to_nat(Rr.drop_for(pos, sd)), Nat.add(U32.to_nat(Rr.drop_for(pos, sd)), Q), Pk.lenn(os), Nt.le.addr(U32.to_nat(Rr.drop_for(pos, sd)), Q), hi2)
  +hDP = Nt.le.nlt(U32.to_nat(Rr.drop_for(pos, sd)), Pk.lenn(os), hDle)
  +hkl = Wo.tk.len(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os, Nt.le.nlt(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), Pk.lenn(os), Hb1.sub.le(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd)))))
  +hp2 = Equal.trans(Nat, U32.to_nat((pos - Rr.drop_for(pos, sd) : U32)), Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Wf.USUB(pos, Rr.drop_for(pos, sd), Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd)), hat, {==}, hDP), Equal.sym(Nat, Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), hkl))
  +hkQ = Wf.RWL(Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), Q, False{}, hkl, Wf.SUBLE(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd)), Q, Nt.le.nlt(Nat.add(U32.to_nat(Rr.drop_for(pos, sd)), Q), Pk.lenn(os), hi2)))
  +inv3 = Gw.OSLX(Rr.mem_floor(pos, seen), Rr.mem_floor((pos - Rr.drop_for(pos, sd) : U32), seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, inv, Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), (pos - Rr.drop_for(pos, sd) : U32), hp2, hkQ, Mf.DROPM(Ws.smod(s), os, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), pos, (pos - Rr.drop_for(pos, sd) : U32), seen, Q, hQ, hat, hp2, hkQ, Mf.INV.m(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, inv)))
  +hO3 = Nt.le.rw(Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), U32.to_nat(lim), hkl, Nt.le.trans(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), Pk.lenn(os), U32.to_nat(lim), Hb1.sub.le(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), hO))
  +hgk3 = Wi.GOKF(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Lk.lapp(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), G), Q, hkQ)
  +eH = Equal.trans(List<&2, U32>, Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Lk.lapp(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), G)), Lk.lapp(Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), G), Lk.lapp(os, G),
    Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), G), Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Lk.lapp(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), G)), Lk.lapp.assoc(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), G)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G), Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), os, Wo.tk.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)))
  +hD3 = Equal.trans(List<&2, U32>, Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Lk.lapp(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), G)), Lk.lapp(os, G), St.onto(D, St.onto(done, [])), eH, hD)
  +hfrom3 = Equal.cong(U32, U32, x => (x - Rr.drop_for(pos, sd) : U32), from, pos, hfrom)
  +hm2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), Nat.add(U32.to_nat(n), 8n)), Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), Nat.add(N, 8n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), Nat.add(v, 8n)), U32.to_nat(n), N, hn), Gm.S1L8(N, Nat.sub(B, I)))
  +E1 = SW(18n, {==}, os, pos, hat, hl3, Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Wn.PFull{Ws.sph(s)}, Ws.slast(s), crc, cnt, total, from, Rr.AMem{seen}, eof, g, sd, lim)
  +hr2 = Go.MR.f(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(Ws.srd(s)), n, Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s)), Arr.AR.toArr(Pk.packr(18n, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), (pos - Rr.drop_for(pos, sd) : U32), Ws.sph(s), Ws.slast(s), crc, cnt, total, (from - Rr.drop_for(pos, sd) : U32), Rr.AMem{seen}, eof, lim)
  +hsem = Gr.INV.S(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, inv)
  +sf = Wi.FSFX(St.onto(o, St.onto(done, [])), Ws.smod(s), Lk.lapp(os, G), hsem)
  +yb = G7.YB(out, os, G, G7.OUTS(out, done, o, o2, hout, os, G, sf))
  +hGo = G7.YBG(out, os, G, yb)
  +hDYl = Nt.le.trans(U32.to_nat(Rr.drop_for(pos, sd)), Pk.lenn(os), Nat.sub(Pk.lenn(out), Pk.lenn(G)), hDle, G7.YBO(out, os, G, yb))
  +hDY = Nt.le.rwb(Nat.add(Pk.lenn(G), U32.to_nat(Rr.drop_for(pos, sd))), Nat.add(Pk.lenn(G), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Pk.lenn(out), DM.add_sub(Pk.lenn(G), Pk.lenn(out), hGo), Nt.add.le.r(Pk.lenn(G), U32.to_nat(Rr.drop_for(pos, sd)), Nat.sub(Pk.lenn(out), Pk.lenn(G)), hDYl))
  +eKD = Equal.trans(Nat, Nat.add(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), U32.to_nat(Rr.drop_for(pos, sd))), Nat.add(U32.to_nat(Rr.drop_for(pos, sd)), Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd)))), Pk.lenn(os), Arr.C4.Nat.add_comm(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), U32.to_nat(Rr.drop_for(pos, sd))), DM.add_sub(U32.to_nat(Rr.drop_for(pos, sd)), Pk.lenn(os), hDP))
  +eKP = Equal.trans(Nat, Nat.add(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), Pk.lenn(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Nat.add(Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Pk.lenn(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Pk.lenn(os), Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Equal.sym(Nat, Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), hkl)),
    Equal.trans(Nat, Nat.add(Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Pk.lenn(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Pk.lenn(Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Pk.lenn(os), Equal.sym(Nat, Pk.lenn(Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Nat.add(Pk.lenn(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), Pk.lenn(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Wv.LL(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.lapp(Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), os, Wo.tk.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))))
  +ldp = Wz.CANL(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), Pk.lenn(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os)), U32.to_nat(Rr.drop_for(pos, sd)), Equal.trans(Nat, Nat.add(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), Pk.lenn(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), Pk.lenn(os), Nat.add(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), U32.to_nat(Rr.drop_for(pos, sd))), eKP, Equal.sym(Nat, Nat.add(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), U32.to_nat(Rr.drop_for(pos, sd))), Pk.lenn(os), eKD)))
  +hP3 = Gp.PW(cin, d, b, c, out, I, N, G, eof, hP, Rr.drop_for(pos, sd), Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), ldp, hDY)
  %Equal.sym(U32, Sc.wpos(Sc.Sv{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), pos, {==}) : Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(_, sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(_, sd), 0))) : Nat}>>>>
  (U64.add_u32(b, Rr.drop_for(pos, sd)), (Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(pos, sd), 0))), (Gq1.JSE(K, Sc.Sv{Rr.more(Rr.Rd{Wn.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(18n, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), (pos - Rr.drop_for(pos, sd) : U32), Wn.PFull{Ws.sph(s)}, Ws.slast(s)}, crc, cnt, total, (from - Rr.drop_for(pos, sd) : U32), Rr.AMem{seen}, eof, Rr.RFull{}}, lim), g}, Sc.win(Sc.Sv{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), Equal.sym(Sc.Sv, Sc.win(Sc.Sv{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), Sc.Sv{Rr.more(Rr.Rd{Wn.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(18n, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os))), (pos - Rr.drop_for(pos, sd) : U32), Wn.PFull{Ws.sph(s)}, Ws.slast(s)}, crc, cnt, total, (from - Rr.drop_for(pos, sd) : U32), Rr.AMem{seen}, eof, Rr.RFull{}}, lim), g}, E1), z, out, d, cin, lim, Q, U64.add_u32(b, Rr.drop_for(pos, sd)), Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(pos, sd), 0))),
    (Nat.add(U32.to_nat(n), 8n), (Gq.XM{Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), (pos - Rr.drop_for(pos, sd) : U32), s, crc, cnt, total, (from - Rr.drop_for(pos, sd) : U32), eof, seen}, (Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), (I, (N, (n, (eof, (inb, (size, (Lk.lapp(Wo.dp(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), G), (hr2, (hg, (({==}, ({==}, (Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, sd))), os), ((pos - Rr.drop_for(pos, sd) : U32), (s, (done, (D, (o, (tl, (o2, (pad, (B, (Ws.KL{}, ({==}, ({==}, (hfrom3, ((hp2, (hO3, hgk3)), (inv3, (hpad, (hT, (hBz, (hIB, (htr, (hob, (hD3, (hc, (hk, (hout, (gz, {==}))))))))))))))))))))))))))))), (hm2, (hn, (hi, (hzI, (hE, (hsz, (hN, (hB, hP3)))))))))))))))))))))), ({==}, {==}))))


# the window step by the snapshot's stop (KF: ks gives RFull)
def JW.k(+seen: U32, +K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hl: {Rr.out_lim() == lim : U32}, +sd: U32, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: List<&2, U32>, -g: Rr.Gi, +hg: {g == Rr.Gi{inb, size, cin} : Rr.Gi}, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, +b: U64.U64, +c: Nat, +hP: Gp.PT(cin, d, b, c, out, I, N, G, eof), -zz: Wn.Wz, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +crc: U32, +cnt: U32, +total: U32, +from: U32, +hfrom: {from == pos : U32}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +inv: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s), +hpad: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htr: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hc: {crc == Crc32.list(0, D) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2), +k: Ws.Sk, +hzz: {zz == Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, k) : Wn.Wz}, +hks: {R4.ks(k) == Rr.RFull{} : Rr.Rs}, +hs: {R4.sok(K, Rr.RFull{}, eof, N, lim, zz) == True{} : Bool})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>:
  match k:
    case Ws.KL{}:
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RGo{}, Rr.RFull{}, hks))
    case Ws.KF{}:
      +hkf = G2d.SOKR(K, Rr.RFull{}, eof, N, lim, zz, Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), hzz, hs)
      %Equal.sym(Wn.Wz, zz, Ws.wz(d, Wp.win(z, I, N), n, 18n, os, pos, s, Ws.KF{}), hzz) : Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{_, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{_, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{_, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>
      JW.c(seen, K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, os, pos, s, done, D, o, tl, o2, pad, B, crc, cnt, total, from, hfrom, hat, hO, hgk, inv, hpad, hT, hBz, hIB, htr, hob, hD, hc, hk, hout, gz, hkf)
    case Ws.KI{}:
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RIn{}, Rr.RFull{}, hks))

# the window step in a member's data: RM taken apart
def JW.m(+seen: U32, +K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hl: {Rr.out_lim() == lim : U32}, +sd: U32, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: List<&2, U32>, -g: Rr.Gi, +hg: {g == Rr.Gi{inb, size, cin} : Rr.Gi}, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, +b: U64.U64, +c: Nat, +hP: Gp.PT(cin, d, b, c, out, I, N, G, eof), -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, +h: R4.RM(K, zz, crc, cnt, from, eof, Rr.RFull{}, seen, d, z, I, N, n, 18n, lim, Q, G, out, m), +hs: {R4.sok(K, Rr.RFull{}, eof, N, lim, zz) == True{} : Bool})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>:
  match h:
    case (+os, q0):
      match q0:
        case (+pos, q1):
          match q1:
            case (+s, q2):
              match q2:
                case (+done, q3):
                  match q3:
                    case (+D, q4):
                      match q4:
                        case (+o, q5):
                          match q5:
                            case (+tl, q6):
                              match q6:
                                case (+o2, q7):
                                  match q7:
                                    case (+pad, q8):
                                      match q8:
                                        case (+B, q9):
                                          match q9:
                                            case (+k, q10):
                                              match q10:
                                                case (+hzz, q11):
                                                  match q11:
                                                    case (+hks, q12):
                                                      match q12:
                                                        case (+hfrom, q13):
                                                          match q13:
                                                            case (ow, q14):
                                                              match ow:
                                                                case (+hat, q0):
                                                                  match q0:
                                                                    case (+hO, +hgk):
                                                                      match q14:
                                                                        case (+inv, q15):
                                                                          match q15:
                                                                            case (+hpad, q16):
                                                                              match q16:
                                                                                case (+hT, q17):
                                                                                  match q17:
                                                                                    case (+hBz, q18):
                                                                                      match q18:
                                                                                        case (+hIB, q19):
                                                                                          match q19:
                                                                                            case (+htr, q20):
                                                                                              match q20:
                                                                                                case (+hob, q21):
                                                                                                  match q21:
                                                                                                    case (+hD, q22):
                                                                                                      match q22:
                                                                                                        case (+hc, q23):
                                                                                                          match q23:
                                                                                                            case (+hk, q24):
                                                                                                              match q24:
                                                                                                                case (+hout, q25):
                                                                                                                  match q25:
                                                                                                                    case (+gz, +hm):
                                                                                                                      JW.k(seen, K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, zz, os, pos, s, done, D, o, tl, o2, pad, B, crc, cnt, total, from, hfrom, hat, hO, hgk, inv, hpad, hT, hBz, hIB, htr, hob, hD, hc, hk, hout, gz, k, hzz, hks, hs)

# RFull at a trailer: the window's phase is PEnd (absurd)
def JW.t(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hl: {Rr.out_lim() == lim : U32}, +sd: U32, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: List<&2, U32>, -g: Rr.Gi, +hg: {g == Rr.Gi{inb, size, cin} : Rr.Gi}, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, +b: U64.U64, +c: Nat, +hP: Gp.PT(cin, d, b, c, out, I, N, G, eof), -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +m: Nat, +h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, 18n, lim, Q, G, out, m), +hs: {R4.sok(K, Rr.RFull{}, eof, N, lim, zz) == True{} : Bool})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>:
  match h:
    case (+P, q0):
      match q0:
        case (+p, q1):
          match q1:
            case (+os, q2):
              match q2:
                case (+pos, q3):
                  match q3:
                    case (+done, q4):
                      match q4:
                        case (+o, q5):
                          match q5:
                            case (+tl, q6):
                              match q6:
                                case (+o2, q7):
                                  match q7:
                                    case (+hzz, rest):
                                      Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>, G2d.SOKR(K, Rr.RFull{}, eof, N, lim, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(18n, os)), pos), hzz, hs))

# RFull at a member boundary: the window's phase is PEnd (absurd)
def JW.h(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hl: {Rr.out_lim() == lim : U32}, +sd: U32, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: List<&2, U32>, -g: Rr.Gi, +hg: {g == Rr.Gi{inb, size, cin} : Rr.Gi}, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, +b: U64.U64, +c: Nat, +hP: Gp.PT(cin, d, b, c, out, I, N, G, eof), -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +fst: Bool, +m: Nat, +h: R4.RH(K, zz, from, fst, d, z, I, N, n, 18n, lim, Q, G, out, m), +hs: {R4.sok(K, Rr.RFull{}, eof, N, lim, zz) == True{} : Bool})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>:
  match h:
    case (+P, q0):
      match q0:
        case (+p, q1):
          match q1:
            case (+os, q2):
              match q2:
                case (+pos, q3):
                  match q3:
                    case (+done, q4):
                      match q4:
                        case (+Y, q5):
                          match q5:
                            case (+orest, q6):
                              match q6:
                                case (+hzz, rest):
                                  Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>, G2d.SOKR(K, Rr.RFull{}, eof, N, lim, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(18n, os)), pos), hzz, hs))

# RFull at the header scan: the window's phase is PEnd (absurd)
def JW.s(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hl: {Rr.out_lim() == lim : U32}, +sd: U32, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: List<&2, U32>, -g: Rr.Gi, +hg: {g == Rr.Gi{inb, size, cin} : Rr.Gi}, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, +b: U64.U64, +c: Nat, +hP: Gp.PT(cin, d, b, c, out, I, N, G, eof), -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +fl: U32, -hq: Rr.Hp, +m: Nat, +h: R4.RS(K, zz, from, fl, hq, crc, cnt, d, z, I, N, n, 18n, lim, Q, G, out, m), +hs: {R4.sok(K, Rr.RFull{}, eof, N, lim, zz) == True{} : Bool})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>:
  match h:
    case (+P, q0):
      match q0:
        case (+p, q1):
          match q1:
            case (+os, q2):
              match q2:
                case (+pos, q3):
                  match q3:
                    case (+done, q4):
                      match q4:
                        case (+X, q5):
                          match q5:
                            case (+R, q6):
                              match q6:
                                case (+o, q7):
                                  match q7:
                                    case (+tl, q8):
                                      match q8:
                                        case (+o2, q9):
                                          match q9:
                                            case (+hzz, rest):
                                              Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>, G2d.SOKR(K, Rr.RFull{}, eof, N, lim, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(18n, os)), pos), hzz, hs))

# the window step by the place
def JW.a(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hl: {Rr.out_lim() == lim : U32}, +sd: U32, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: List<&2, U32>, -g: Rr.Gi, +hg: {g == Rr.Gi{inb, size, cin} : Rr.Gi}, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, +b: U64.U64, +c: Nat, +hP: Gp.PT(cin, d, b, c, out, I, N, G, eof), -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +m: Nat, +ra: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RFull{}, d, z, I, N, n, 18n, lim, Q, G, out, m), +hs: {R4.sok(K, Rr.RFull{}, eof, N, lim, zz) == True{} : Bool})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>:
  match at:
    case Rr.AMem{+seen}:
      JW.m(seen, K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, zz, crc, cnt, total, from, m, ra, hs)
    case Rr.ATrl{}:
      JW.t(K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, zz, crc, cnt, total, from, Rr.ATrl{}, m, ra, hs)
    case Rr.AHdr{}:
      JW.h(K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, zz, crc, cnt, total, from, Rr.AHdr{}, False{}, m, ra, hs)
    case Rr.AFirst{}:
      JW.h(K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, zz, crc, cnt, total, from, Rr.AFirst{}, True{}, m, ra, hs)
    case Rr.AScan{+fl, +hq}:
      JW.s(K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, zz, crc, cnt, total, from, Rr.AScan{fl, hq}, fl, hq, m, ra, hs)

# the window step from go's stop (gs0's GR), by its status: only RFull
def JW.r(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hl: {Rr.out_lim() == lim : U32}, +sd: U32, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: List<&2, U32>, -g: Rr.Gi, +hg: {g == Rr.Gi{inb, size, cin} : Rr.Gi}, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, +b: U64.U64, +c: Nat, +hP: Gp.PT(cin, d, b, c, out, I, N, G, eof), r: Rr.Rd, gr: G0.GR(K, r, d, z, I, N, n, eof, 18n, lim, Q, G, out), +hf: {Sc.status(Sc.Sv{r, g}) == Rr.RFull{} : Rr.Rs})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{r, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{r, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{r, g}), sd), 0))) : Nat}>>>>:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match st:
          case Rr.RGo{}:
            Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, g}), sd), 0))) : Nat}>>>>, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RGo{}, Rr.RFull{}, hf))
          case Rr.RFull{}:
            match gr:
              case (+m2, q):
                match q:
                  case (ri, +hng):
                    match ri:
                      case (+he, q2):
                        match q2:
                          case (+hs, ra):
                            %Equal.sym(Bool, eof2, eof, he) : Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, _, Rr.RFull{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, _, Rr.RFull{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, _, Rr.RFull{}}, g}), sd), 0))) : Nat}>>>>
                            JW.a(K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, zz, crc, cnt, total, from, at, m2, ra, hs)
          case Rr.RIn{}:
            Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, g}), sd), 0))) : Nat}>>>>, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RIn{}, Rr.RFull{}, hf))
          case Rr.RDone{}:
            Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, g}), sd), 0))) : Nat}>>>>, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RDone{}, Rr.RFull{}, hf))
          case Rr.RBadCrc{}:
            Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, g}), sd), 0))) : Nat}>>>>, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RBadCrc{}, Rr.RFull{}, hf))
          case Rr.RBadSize{}:
            Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, g}), sd), 0))) : Nat}>>>>, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RBadSize{}, Rr.RFull{}, hf))
          case Rr.RBadData{}:
            Arr.C1.Bool.clash.ft(Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, g}, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, g}), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, g}), sd), 0))) : Nat}>>>>, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RBadData{}, Rr.RFull{}, hf))

# Exported: Reach's RWin step keeps JS: a state with JS whose status is
# RFull, after Sched's win with any drop request sd
def JW(+K: R4.Km, u: Sc.Sv, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +b: U64.U64, +c: Nat, js: Gq1.JS(K, u, z, out, d, cin, lim, Q, b, c), +sd: U32, +hf: {Sc.status(u) == Rr.RFull{} : Rr.Rs})
    -> Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, Sc.win(u, sd, lim), z, out, d, cin, lim, Q, bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(u), sd)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(u), sd), 0))) : Nat}>>>>:
  match u:
    case Sc.Sv{r, g}:
      match js:
        case (+k, q0):
          match q0:
            case (+x, q1):
              match q1:
                case (+m, q2):
                  match q2:
                    case (+I, q3):
                      match q3:
                        case (+N, q4):
                          match q4:
                            case (+n, q5):
                              match q5:
                                case (+eof, q6):
                                  match q6:
                                    case (+inb, q7):
                                      match q7:
                                        case (+size, q8):
                                          match q8:
                                            case (+G, q9):
                                              match q9:
                                                case (+hr, q10):
                                                  match q10:
                                                    case (+hg, q11):
                                                      match q11:
                                                        case (ri, q12):
                                                          match q12:
                                                            case (+hmk, q13):
                                                              match q13:
                                                                case (+hn, q14):
                                                                  match q14:
                                                                    case (+hi, q15):
                                                                      match q15:
                                                                        case (+hzI, q16):
                                                                          match q16:
                                                                            case (+hE, q17):
                                                                              match q17:
                                                                                case (+hsz, q18):
                                                                                  match q18:
                                                                                    case (+hN, q19):
                                                                                      match q19:
                                                                                        case (+hB, +hP):
                                                                                          +hd29 = h28
                                                                                          +hd = Wt.LT29(d, hd29)
                                                                                          +h2 = Wt.LT29b(d, hd29)
                                                                                          +hBK = Gs.BK(d, hd29)
                                                                                          +hlim3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)), Nat.is_lt(Nat.add(U32.to_nat(Rr.out_lim()), 15n), Lk.Bd(18n)), True{}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(U32.to_nat(l), 15n), Lk.Bd(18n)), lim, Rr.out_lim(), Equal.sym(U32, Rr.out_lim(), lim, hl)), Gt.LIM3R())
                                                                                          +hW15 = Equal.trans(Bool, Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)), Nat.is_lt(Nat.add(15n, N), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Lk.Bd(d)), Nat.add(N, 15n), Nat.add(15n, N), Arr.C4.Nat.add_comm(N, 15n)), hN)
                                                                                          +hEd = G9.EWB(eof, N, Lk.Bd(d), hN)
                                                                                          +hlim = hlim3
                                                                                          +hNB = Nt.le.trans(N, Nat.add(16n, N), Lk.Bd(d), Nt.le.addl(16n, N), hN)
                                                                                          +hK = Nt.le.lt(Nat.add(N, 131072n), Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(N, Lk.Bd(d), 131072n, hNB), hBK)
                                                                                          +hNU = Gc.ZKU(Nat.add(N, 1536n), N, 1536n, {==}, Nt.le.refl(Nat.add(N, 1536n)), hK)
                                                                                          +hN64 = Gc.ZKU(Nat.add(N, 64n), N, 64n, {==}, Nt.le.refl(Nat.add(N, 64n)), hK)
                                                                                          +gr = G0.GOI(K, k, d, hd, h2, z, I, N, n, hn, hzI, hW15, eof, hE, 18n, lim, Q, G, out, hEd, {==}, {==}, hlim, hQ, 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTR(), Hb.FT1(Q, hQ, St.fixlit(), {==}), Hb.FT2(Q, hQ, St.fixdst(), {==}), hN64, hNU, hK, Gq.mk(x, d, z, I, N, n, 18n), m, ri, hmk)
                                                                                          +hf2 = Equal.trans(Rr.Rs, Sc.status(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g}), Sc.status(Sc.Sv{r, g}), Rr.RFull{}, Equal.cong(Rr.Rd, Rr.Rs, y => Sc.status(Sc.Sv{y, g}), Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), r, Equal.sym(Rr.Rd, r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), hr)), hf)
                                                                                          +res = JW.r(K, z, out, d, cin, lim, Q, hQ, hl, sd, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), gr, hf2)
                                                                                          JSE.w(K, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g}, Sc.Sv{r, g}, Equal.cong(Rr.Rd, Sc.Sv, y => Sc.Sv{y, g}, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), r, Equal.sym(Rr.Rd, r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), hr)), z, out, d, cin, lim, Q, sd, b, c, res)
