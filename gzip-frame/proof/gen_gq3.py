#!/usr/bin/env python3
# Generates gq3.bend: law source_rejected_any's window step (Reach's RWin):
# from gq1's JS at a state whose status is RFull, JS after Sched's win with
# any drop request s (gd7's DRF without the drive's parts).
#   python3 gen_gq3.py gq3.bend   (run from gzip-frame/proof)
import sys
L="List<&2, U32>"
EQ="{==}"
def tup(xs):
    s=xs[-1]
    for x in reversed(xs[:-1]): s=f"({x}, {s})"
    return s
def destr(v, names, ind, tail):
    out=""; cur=v
    for i,nm in enumerate(names[:-2]):
        if isinstance(nm, tuple):
            out+=f"{ind}match {cur}:\n{ind}  case ({nm[0]}, q{i}):\n"; ind+="    "
            sub=destr(nm[0], nm[1], ind, lambda x: "")
            out+=sub; ind+="    "*(len(nm[1])-1); cur=f"q{i}"
            continue
        out+=f"{ind}match {cur}:\n{ind}  case ({nm}, q{i}):\n"; ind+="    "; cur=f"q{i}"
    out+=f"{ind}match {cur}:\n{ind}  case ({names[-2]}, {names[-1]}):\n"
    return out+tail(ind+"    ")
Q="Q"
r="Ws.srd(s)"
TMx="Gb.TM(pad, List.drop(&2, U32, z, B), z)"
Fx="St.onto(o, St.onto(done, []))"
e="18n"
ZWf=f"Ws.wz(d, Wp.win(z, I, N), n, {e}, os, pos, s, Ws.KF{{}})"
Df="Rr.drop_for(pos, sd)"
DW=f"U32.to_nat({Df})"; WDW="U32.to_nat(Wd.drop_for(pos, sd))"
OS="Pk.lenn(os)"; K=f"Nat.sub({OS}, {DW})"
TK=f"Wo.tk({K}, os)"; DP=f"Wo.dp({K}, os)"; G2=f"Lk.lapp({DP}, G)"
p2=f"(pos - {Df} : U32)"; f2=f"(from - {Df} : U32)"
BRa=f"Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N)))"
BR=f"Hb.BR(d, Wp.win(z, I, N), n, {r})"
OA2=f"Arr.AR.toArr(Pk.packr({e}, {TK}))"
MORf=f"Rr.more(Rr.Rd{{Wn.Wz{{{BR}, {OA2}, {p2}, Wn.PFull{{Ws.sph(s)}}, Ws.slast(s)}}, crc, cnt, total, {f2}, Rr.AMem{{}}, eof, Rr.RFull{{}}}}, lim)"
m2f="Nat.add(1n, Nat.sub(N, Nat.sub(B, I)))"
PREf=f"Sc.Sv{{Rr.Rd{{{ZWf}, crc, cnt, total, from, Rr.AMem{{}}, eof, Rr.RFull{{}}}}, g}}"
WINf=f"Sc.win(Sc.Sv{{Rr.Rd{{{ZWf}, crc, cnt, total, from, Rr.AMem{{}}, eof, Rr.RFull{{}}}}, g}}, sd, lim)"
def JSxw(v, pp):
    # a window step's JS, at the base and moves it gives (b2, c2: the
    # caller's base and moves, as data: the state is linear), with the drop
    # computed from the window's byte count pp
    dr=f"Rr.drop_for({pp}, sd)"
    return (f"Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq1.JS(K, {v}, z, out, d, cin, lim, {Q}, bW, cW), _ => "
            f"Sigma<&2, &2, {{bW == U64.add_u32(b, {dr}) : U64.U64}}, _ => {{cW == Nat.add(c, Sc.moved(U32.is_eq({dr}, 0))) : Nat}}>>>>")
def JSx(v):
    # (gz-complete) a window step's result: base b moved by the drop, a move if it drops some
    if v.startswith("Sc.win(") and v.endswith(", sd, lim)"):
        st=v[len("Sc.win("):-len(", sd, lim)")]
        return JSxw(v, f"Sc.wpos({st})")
    return f"Gq1.JS(K, {v}, z, out, d, cin, lim, {Q}, b, c)"
# the window's state facts carried through (JS's, after the reader)
SF=(f"+I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +size: U64.U64, +G: {L}, -g: Rr.Gi, +hg: {{g == Rr.Gi{{inb, size, cin}} : Rr.Gi}}, +hn: {{U32.to_nat(n) == N : Nat}}, +hi: {{U64.to_nat(inb) == I : Nat}}, "
    f"+hzI: {{Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{{}} : Bool}}, +hE: {{Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{{}} : Bool}}, +hsz: {{Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{{}} : Bool}}, +hN: {{Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{{}} : Bool}}, +hB: {{Bool.or(eof, Nat.is_lt(1056n, N)) == True{{}} : Bool}}, +b: U64.U64, +c: Nat, +hP: Gp.PT(b, c, out, I, N, G, eof)")
SFa="I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP"
CF=f"+K: R4.Km, +z: {L}, +out: {L}, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {{S.p2(15n) == Q : Nat}}, +hl: {{Rr.out_lim() == lim : U32}}, +sd: U32"
CFa="K, z, out, d, cin, lim, Q, hQ, hl, sd"
RMv=[("os",L),("pos","U32"),("s","Ws.Sp"),("done",L),("D",L),("o",L),("tl",L),("o2",L),("pad","List<&2, Bool>"),("B","Nat")]
RMf=[("hfrom","{from == pos : U32}"),("hat","{U32.to_nat(pos) == Pk.lenn(os) : Nat}"),("hO","{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}"),("hgk",f"{{Wh.gok(os, G, {Q}) == False{{}} : Bool}}"),
  ("inv",f"Ws.INV(8n, z, I, N, eof, {TMx}, {Q}, {Fx}, G, os, pos, s)"),("hpad","{Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}"),("hT",f"{{Nat.is_lt(S.blen({TMx}), 128n) == False{{}} : Bool}}"),
  ("hBz","{Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}"),("hIB","{Nat.is_lt(B, I) == False{} : Bool}"),("htr",f"{{List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : {L}}}"),
  ("hob","{Sp.is_bytes(o) == True{} : Bool}"),("hD",f"{{Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : {L}}}"),("hc","{crc == Crc32.list(0, D) : U32}"),("hk","{cnt == U32.from_nat(List.length(&2, U32, D)) : U32}"),
  ("hout",f"{{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}"),("gz","R4.NX(K, o, tl, o2)")]
RMd=", ".join(f"+{a}: {t}" for a,t in RMv)+", +crc: U32, +cnt: U32, +total: U32, +from: U32, "+", ".join(f"+{a}: {t}" for a,t in RMf)
RMn=", ".join(a for a,t in RMv)+", crc, cnt, total, from, "+", ".join(a for a,t in RMf)

out=f'''# Law source_rejected_any (gzsched): the window step (Reach's RWin).
# Generated by gen_gq3.py. From gq1's JS at a state whose status is RFull:
# gs0's GOI stops go with gs4's RI; RFull is only at a member's data (RM
# with wstep's KF stop: elsewhere the window's phase is PEnd, gd2's SOKR);
# Sched's win shows the window and drops drop_for(pos, s) of its bytes for
# any s (SW: gsg's GW without the drive), at most its bytes past the 32
# KiB history (DBH: wacc's DB's upper half, for any request), into the
# history (gd6's OSLX); gso's MR.f resumes the decoder. As gd7's DRF
# without the drive's requests, windows shown, base and fuel: JS again on
# the same input window, the measure 1 + (N - (B - I)) below n + 8.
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
import ./gp1.bend as Gp
import ./gs0.bend as G0
import ./gd1.bend as Gq
import ./gd2.bend as G2d
import ./gd5.bend as Gm
import ./gd6.bend as Gw
import ./gd7.bend as G7
import ./gd9.bend as G9
import ./gds.bend as Gs
import ./gdt.bend as Gt
import ./gq1.bend as Gq1
import ./gq2.bend as Gq2
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Exported: a drop request s drops at most the window's bytes past Q
# (wacc's DB's upper half: wdrive's drop_for keeps the history whatever s)
def DBH(+p: U32, +Pn: Nat, +hp: {{U32.to_nat(p) == Pn : Nat}}, +s: U32, +Q: Nat, +hQ: {{S.p2(15n) == Q : Nat}}, +hbig: {{Nat.is_lt(Nat.add(Q, Nat.add(Q, 3n)), Pn) == True{{}} : Bool}})
    -> {{Nat.is_lt(Nat.add(U32.to_nat(Wd.drop_for(p, s)), Q), 1n+Pn) == True{{}} : Bool}}:
  +eq = Hl.e32768(Q, hQ)
  +hQP = Nt.lelt(Q, Nat.add(Q, Nat.add(Q, 3n)), Pn, Nt.le.addr(Q, Nat.add(Q, 3n)), hbig)
  +h = Wd.pick(U32.is_lt(32768, p), (p - 32768 : U32), 0)
  +H = U32.to_nat(h)
  +eH = Wc.HQ(U32.is_lt(32768, p), p, Pn, hp, Q, eq, {{==}}, hQP)
  +x = Wdr.dx(p, s)
  +X = U32.to_nat(x)
  +xhi = Wdr.PK1.go(U32.is_lt(s, h), s, h, {{==}})
  +eD = Equal.trans(Nat, U32.to_nat(U32.and(x, 4294967292)), Ob.dd(U32.to_nat(U32.shrn(x, 2n))), Ob.dd(Pk.q4(X)), Oc.andm3(x), Equal.cong(Nat, Nat, y => Ob.dd(y), U32.to_nat(U32.shrn(x, 2n)), Pk.q4(X), Pk.idx.q(x)))
  +dX = Nt.le.rw(U32.to_nat(U32.and(x, 4294967292)), Ob.dd(Pk.q4(X)), X, eD, Wdr.QLE(X))
  +dH = Nt.le.trans(U32.to_nat(U32.and(x, 4294967292)), X, H, dX, xhi)
  Nt.le.rwb(Nat.add(U32.to_nat(U32.and(x, 4294967292)), Q), Nat.add(H, Q), Pn, Equal.trans(Nat, Nat.add(H, Q), Nat.add(Q, H), Pn, Arr.C4.Nat.add_comm(H, Q), eH), Nt.add.le.l(U32.to_nat(U32.and(x, 4294967292)), H, Q, dH))

# Exported: Sched's win on a full window: shown, its first drop_for(pos, s)
# bytes dropped (wout's SHIFT), the reader on (gsg's GW without the drive)
def SW(+e: Nat, +h2: {{Nat.is_lt(2n+e, 32n) == True{{}} : Bool}}, +os: {L}, +pos: U32, +hp: {{U32.to_nat(pos) == Pk.lenn(os) : Nat}}, +hl3: {{Nat.is_lt(Nat.add(Pk.lenn(os), 3n), Lk.Bd(e)) == True{{}} : Bool}},
    -br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof: Bool, -g: Rr.Gi, +s: U32, +lim: U32)
    -> {{Sc.win(Sc.Sv{{Rr.Rd{{Wn.Wz{{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}}, crc, cnt, total, from, at, eof, Rr.RFull{{}}}}, g}}, s, lim) == Sc.Sv{{Rr.more(Rr.Rd{{Wn.Wz{{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Rr.drop_for(pos, s))), os))), (pos - Rr.drop_for(pos, s) : U32), ph, last}}, crc, cnt, total, (from - Rr.drop_for(pos, s) : U32), at, eof, Rr.RFull{{}}}}, lim), g}} : Sc.Sv}}:
  +Dw = Rr.drop_for(pos, s)
  +x = Rr.pick(U32.is_lt(s, Rr.pick(U32.is_lt(32768, pos), (pos - 32768 : U32), 0)), s, Rr.pick(U32.is_lt(32768, pos), (pos - 32768 : U32), 0))
  +Qx = U32.to_nat(U32.shrn(x, 2n))
  +hs = Oc.andm3(x)
  +hq0 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Qx)), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+U32.to_nat(pos)), True{{}},
    Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Qx)), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+U32.to_nat(pos)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+Pk.lenn(os)), Nat.double(Nat.double(Qx)), U32.to_nat(Dw), Equal.sym(Nat, U32.to_nat(Dw), Nat.double(Nat.double(Qx)), hs)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(Dw), 1n+y), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp))),
    Gg.DLE(pos, s))
  +sh = Equal.trans(Array<U32>, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), Nat.double(Nat.double(Qx))), os))), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))),
    Wo.SHIFT(e, h2, os, pos, Dw, Qx, hp, hs, Nt.le.nlt(Nat.double(Nat.double(Qx)), Pk.lenn(os), hq0), hl3),
    Equal.cong(Nat, Array<U32>, k => Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), k), os))), Nat.double(Nat.double(Qx)), U32.to_nat(Dw), Equal.sym(Nat, U32.to_nat(Dw), Nat.double(Nat.double(Qx)), hs)))
  +t4 = Equal.cong(U32, Sc.Sv, y => Sc.Sv{{Rr.more(Rr.Rd{{Wn.Wz{{br, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), y, pos), (pos - y : U32), ph, last}}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{{}}}}, lim), g}}, U32.and(Dw, 4294967292), Dw, Wdr.M3(x))
  +t5 = Equal.cong(Array<U32>, Sc.Sv, a => Sc.Sv{{Rr.more(Rr.Rd{{Wn.Wz{{br, a, (pos - Dw : U32), ph, last}}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{{}}}}, lim), g}}, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))), sh)
  Equal.trans(Sc.Sv, Sc.Sv{{Rr.more(Rr.Rd{{Wn.Wz{{br, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), U32.and(Dw, 4294967292), pos), (pos - U32.and(Dw, 4294967292) : U32), ph, last}}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{{}}}}, lim), g}}, Sc.Sv{{Rr.more(Rr.Rd{{Wn.Wz{{br, Wn.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), (pos - Dw : U32), ph, last}}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{{}}}}, lim), g}}, Sc.Sv{{Rr.more(Rr.Rd{{Wn.Wz{{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))), (pos - Dw : U32), ph, last}}, crc, cnt, total, (from - Dw : U32), at, eof, Rr.RFull{{}}}}, lim), g}}, t4, t5)

# The window step in a member's data (KF), the RM facts taken apart
def JW.c({CF}, {SF}, {RMd}, +hkf: {{Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)) == True{{}} : Bool}})
    -> {JSx(WINf)}:
  +hlim3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)), Nat.is_lt(Nat.add(U32.to_nat(Rr.out_lim()), 15n), Lk.Bd(18n)), True{{}}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(U32.to_nat(l), 15n), Lk.Bd(18n)), lim, Rr.out_lim(), Equal.sym(U32, Rr.out_lim(), lim, hl)), Gt.LIM3R())
  +hlimP = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(lim)), Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(Rr.out_lim())), True{{}}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(l)), lim, Rr.out_lim(), Equal.sym(U32, Rr.out_lim(), lim, hl)), Gt.LIMQR())
  +hlimQ = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)), Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(lim)), True{{}}, Equal.cong(Nat, Bool, q => Nat.is_lt(Nat.add(Nat.add(q, Nat.add(q, 3n)), 258n), U32.to_nat(lim)), Q, S.p2(15n), Equal.sym(Nat, S.p2(15n), Q, hQ)), hlimP)
  +hl3 = Nt.lelt(Nat.add({OS}, 3n), Nat.add(U32.to_nat(lim), 3n), Lk.Bd({e}), Nt.add.le.l({OS}, U32.to_nat(lim), 3n, hO), Nt.lt.add3(U32.to_nat(lim), Lk.Bd({e}), hlim3))
  +hb1 = Wv.C258(Nat.add({Q}, Nat.add({Q}, 3n)), U32.to_nat(pos), Nt.lelt(Nat.add(Nat.add({Q}, Nat.add({Q}, 3n)), 258n), U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n), Nt.lt.succ(Nat.add(Nat.add({Q}, Nat.add({Q}, 3n)), 258n), U32.to_nat(lim), hlimQ), hkf))
  +hbig = Wf.RWR(Nat.add({Q}, Nat.add({Q}, 3n)), {OS}, U32.to_nat(pos), True{{}}, Equal.sym(Nat, U32.to_nat(pos), {OS}, hat), hb1)
  +hi0 = DBH(pos, {OS}, hat, sd, {Q}, hQ, hbig)
  +eDF = Equal.cong(U32, Nat, x => U32.to_nat(x), {Df}, Wd.drop_for(pos, sd), Gg.DFE(pos, sd))
  +hi2 = Wf.RWL(Nat.add({DW}, {Q}), Nat.add({WDW}, {Q}), 1n+{OS}, True{{}}, Equal.cong(Nat, Nat, x => Nat.add(x, {Q}), {DW}, {WDW}, eDF), hi0)
  +hDle = Nt.le.trans({DW}, Nat.add({DW}, {Q}), {OS}, Nt.le.addr({DW}, {Q}), hi2)
  +hDP = Nt.le.nlt({DW}, {OS}, hDle)
  +hkl = Wo.tk.len({K}, os, Nt.le.nlt({K}, {OS}, Hb1.sub.le({OS}, {DW})))
  +hp2 = Equal.trans(Nat, U32.to_nat({p2}), {K}, Pk.lenn({TK}), Wf.USUB(pos, {Df}, {OS}, {DW}, hat, {{==}}, hDP), Equal.sym(Nat, Pk.lenn({TK}), {K}, hkl))
  +hkQ = Wf.RWL(Pk.lenn({TK}), {K}, {Q}, False{{}}, hkl, Wf.SUBLE({OS}, {DW}, {Q}, Nt.le.nlt(Nat.add({DW}, {Q}), {OS}, hi2)))
  +inv3 = Gw.OSLX(mfl, Rr.mem_floor({p2}, seen), 8n, z, I, N, eof, {TMx}, {Q}, {Fx}, G, os, pos, s, inv, {K}, {p2}, hp2, hkQ, Mf.DROPM(Ws.smod(s), os, {TK}, pos, {p2}, seen, {Q}, hQ, hat, hp2, hkQ, Mf.INV.m(mfl, 8n, z, I, N, eof, {TMx}, {Q}, {Fx}, G, os, pos, s, inv)))
  +hO3 = Nt.le.rw(Pk.lenn({TK}), {K}, U32.to_nat(lim), hkl, Nt.le.trans({K}, {OS}, U32.to_nat(lim), Hb1.sub.le({OS}, {DW}), hO))
  +hgk3 = Wi.GOKF({TK}, {G2}, {Q}, hkQ)
  +eH = Equal.trans({L}, Lk.lapp({TK}, Lk.lapp({DP}, G)), Lk.lapp(Lk.lapp({TK}, {DP}), G), Lk.lapp(os, G),
    Equal.sym({L}, Lk.lapp(Lk.lapp({TK}, {DP}), G), Lk.lapp({TK}, Lk.lapp({DP}, G)), Lk.lapp.assoc({TK}, {DP}, G)),
    Equal.cong({L}, {L}, l => Lk.lapp(l, G), Lk.lapp({TK}, {DP}), os, Wo.tk.dp({K}, os)))
  +hD3 = Equal.trans({L}, Lk.lapp({TK}, Lk.lapp({DP}, G)), Lk.lapp(os, G), St.onto(D, St.onto(done, [])), eH, hD)
  +hfrom3 = Equal.cong(U32, U32, x => (x - {Df} : U32), from, pos, hfrom)
  +hm2 = Equal.trans(Bool, Nat.is_lt({m2f}, Nat.add(U32.to_nat(n), 8n)), Nat.is_lt({m2f}, Nat.add(N, 8n)), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_lt({m2f}, Nat.add(v, 8n)), U32.to_nat(n), N, hn), Gm.S1L8(N, Nat.sub(B, I)))
  +E1 = SW({e}, {{==}}, os, pos, hat, hl3, {BR}, Wn.PFull{{Ws.sph(s)}}, Ws.slast(s), crc, cnt, total, from, Rr.AMem{{}}, eof, g, sd, lim)
  +hr2 = Go.MR.f({BRa}, Hb.rpos({r}), n, Hb.rbuf({r}), Hb.rcnt({r}), {OA2}, {p2}, Ws.sph(s), Ws.slast(s), crc, cnt, total, {f2}, Rr.AMem{{}}, eof, lim)
  +hsem = Gr.INV.S(8n, z, I, N, eof, {TMx}, {Q}, {Fx}, G, os, pos, s, inv)
  +sf = Wi.FSFX({Fx}, Ws.smod(s), Lk.lapp(os, G), hsem)
  +yb = G7.YB(out, os, G, G7.OUTS(out, done, o, o2, hout, os, G, sf))
  +hGo = G7.YBG(out, os, G, yb)
  +hDYl = Nt.le.trans({DW}, {OS}, Nat.sub(Pk.lenn(out), Pk.lenn(G)), hDle, G7.YBO(out, os, G, yb))
  +hDY = Nt.le.rwb(Nat.add(Pk.lenn(G), {DW}), Nat.add(Pk.lenn(G), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Pk.lenn(out), DM.add_sub(Pk.lenn(G), Pk.lenn(out), hGo), Nt.add.le.r(Pk.lenn(G), {DW}, Nat.sub(Pk.lenn(out), Pk.lenn(G)), hDYl))
  +eKD = Equal.trans(Nat, Nat.add({K}, {DW}), Nat.add({DW}, {K}), {OS}, Arr.C4.Nat.add_comm({K}, {DW}), DM.add_sub({DW}, {OS}, hDP))
  +eKP = Equal.trans(Nat, Nat.add({K}, Pk.lenn({DP})), Nat.add(Pk.lenn({TK}), Pk.lenn({DP})), {OS}, Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn({DP})), {K}, Pk.lenn({TK}), Equal.sym(Nat, Pk.lenn({TK}), {K}, hkl)),
    Equal.trans(Nat, Nat.add(Pk.lenn({TK}), Pk.lenn({DP})), Pk.lenn(Lk.lapp({TK}, {DP})), {OS}, Equal.sym(Nat, Pk.lenn(Lk.lapp({TK}, {DP})), Nat.add(Pk.lenn({TK}), Pk.lenn({DP})), Wv.LL({TK}, {DP})), Equal.cong({L}, Nat, l => Pk.lenn(l), Lk.lapp({TK}, {DP}), os, Wo.tk.dp({K}, os))))
  +ldp = Wz.CANL({K}, Pk.lenn({DP}), {DW}, Equal.trans(Nat, Nat.add({K}, Pk.lenn({DP})), {OS}, Nat.add({K}, {DW}), eKP, Equal.sym(Nat, Nat.add({K}, {DW}), {OS}, eKD)))
  +hP3 = Gp.PW(b, c, out, I, N, G, eof, hP, {Df}, {DP}, ldp, hDY)
  %Equal.sym(U32, Sc.wpos({PREf}), pos, {{==}}) : {JSxw(WINf, "_")}
  (U64.add_u32(b, {Df}), (Nat.add(c, Sc.moved(U32.is_eq({Df}, 0))), (Gq2.JSE(K, Sc.Sv{{{MORf}, g}}, {WINf}, Equal.sym(Sc.Sv, {WINf}, Sc.Sv{{{MORf}, g}}, E1), z, out, d, cin, lim, Q, U64.add_u32(b, {Df}), Nat.add(c, Sc.moved(U32.is_eq({Df}, 0))),
    {tup(["Nat.add(U32.to_nat(n), 8n)", f"Gq.XM{{{TK}, {p2}, s, crc, cnt, total, {f2}, eof, seen}}", m2f, "I", "N", "n", "eof", "inb", "size", G2, "hr2", "hg",
      tup([EQ, EQ, tup([TK, p2, "s", "done", "D", "o", "tl", "o2", "pad", "B", "Ws.KL{}", EQ, EQ, "hfrom3", tup(["hp2", "hO3", "hgk3"]), "inv3", "hpad", "hT", "hBz", "hIB", "htr", "hob", "hD3", "hc", "hk", "hout", "gz", EQ])]),
      "hm2", "hn", "hi", "hzI", "hE", "hsz", "hN", "hB", "hP3"])}), ({{==}}, {{==}}))))

# a window step's JS moved along an equation of the states it steps from
def JSE.w(+K: R4.Km, -u1: Sc.Sv, -u2: Sc.Sv, +e: {{u1 == u2 : Sc.Sv}}, +z: {L}, +out: {L}, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +sd: U32, +b: U64.U64, +c: Nat, h: {JSx("Sc.win(u1, sd, lim)")}) -> {JSx("Sc.win(u2, sd, lim)")}:
  %e : {JSx("Sc.win(_, sd, lim)")}
  h
'''
# JSE.w must come before JW.c (no forward references): move it up
jse=out[out.index("# a window step's JS moved along"):]
out=out[:out.index("# a window step's JS moved along")]
out=out.replace("# The window step in a member's data (KF)", jse+"\n# The window step in a member's data (KF)")

# JW.k: by the snapshot's stop
ZWg=lambda k: f"Ws.wz(d, Wp.win(z, I, N), n, {e}, os, pos, s, {k})"
WINz=f"Sc.win(Sc.Sv{{Rr.Rd{{zz, crc, cnt, total, from, Rr.AMem{{}}, eof, Rr.RFull{{}}}}, g}}, sd, lim)"
out+=f'''
# the window step by the snapshot's stop (KF: ks gives RFull)
def JW.k({CF}, {SF}, -zz: Wn.Wz, {RMd}, +k: Ws.Sk, +hzz: {{zz == {ZWg("k")} : Wn.Wz}}, +hks: {{R4.ks(k) == Rr.RFull{{}} : Rr.Rs}}, +hs: {{R4.sok(K, Rr.RFull{{}}, eof, N, lim, zz) == True{{}} : Bool}})
    -> {JSx(WINz)}:
  match k:
    case Ws.KL{{}}:
      Arr.C1.Bool.clash.ft({JSx(WINz)}, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RGo{{}}, Rr.RFull{{}}, hks))
    case Ws.KF{{}}:
      +hkf = G2d.SOKR(K, Rr.RFull{{}}, eof, N, lim, zz, {ZWf}, hzz, hs)
      %Equal.sym(Wn.Wz, zz, {ZWf}, hzz) : {JSx(f"Sc.win(Sc.Sv{{Rr.Rd{{_, crc, cnt, total, from, Rr.AMem{{}}, eof, Rr.RFull{{}}}}, g}}, sd, lim)")}
      JW.c({CFa}, {SFa}, {RMn}, hkf)
    case Ws.KI{{}}:
      Arr.C1.Bool.clash.ft({JSx(WINz)}, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), Rr.RIn{{}}, Rr.RFull{{}}, hks))
'''
# JW.m: RM taken apart
flds=["+"+a for a,t in RMv]+["+k","+hzz","+hks"]+["+hfrom",("ow",["+hat","+hO","+hgk"]),"+inv","+hpad","+hT","+hBz","+hIB","+htr","+hob","+hD","+hc","+hk","+hout","+gz","+hm"]
def tailm(ind):
    return f"{ind}JW.k({CFa}, {SFa}, zz, {RMn}, k, hzz, hks, hs)\n"
out+=f'''
# the window step in a member's data: RM taken apart
def JW.m({CF}, {SF}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, +h: R4.RM(K, zz, crc, cnt, from, eof, Rr.RFull{{}}, d, z, I, N, n, {e}, lim, {Q}, G, out, m), +hs: {{R4.sok(K, Rr.RFull{{}}, eof, N, lim, zz) == True{{}} : Bool}})
    -> {JSx(WINz)}:
'''
out+=destr("h", flds, "  ", tailm)
# absurd places
WINa=lambda at: f"Sc.win(Sc.Sv{{Rr.Rd{{zz, crc, cnt, total, from, {at}, eof, Rr.RFull{{}}}}, g}}, sd, lim)"
def absurd(name, typ, nb, binders, at):
    t=f"\n# RFull at {at}: the window's phase is PEnd (absurd)\ndef {name}({CF}, {SF}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +m: Nat, +h: {typ}, +hs: {{R4.sok(K, Rr.RFull{{}}, eof, N, lim, zz) == True{{}} : Bool}})\n    -> {JSx(WINa('at'))}:\n"
    names=["+"+b for b in binders]+["+hzz","rest"]
    def tl(ind):
        return f"{ind}Arr.C1.Bool.clash.ft({JSx(WINa('at'))}, G2d.SOKR(K, Rr.RFull{{}}, eof, N, lim, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr({e}, os)), pos), hzz, hs))\n"
    return t+destr("h", names, "  ", tl)
out+=absurd("JW.t", f"R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, {e}, lim, {Q}, G, out, m)", 8, ["P","p","os","pos","done","o","tl","o2"], "a trailer")
out+=absurd("JW.h", f"R4.RH(K, zz, from, fst, d, z, I, N, n, {e}, lim, {Q}, G, out, m)", 7, ["P","p","os","pos","done","Y","orest"], "a member boundary").replace("+m: Nat, +h: R4.RH", "+fst: Bool, +m: Nat, +h: R4.RH")
out+=absurd("JW.s", f"R4.RS(K, zz, from, fl, hq, crc, cnt, d, z, I, N, n, {e}, lim, {Q}, G, out, m)", 10, ["P","p","os","pos","done","X","R","o","tl","o2"], "the header scan").replace("+m: Nat, +h: R4.RS", "+fl: U32, -hq: Rr.Hp, +m: Nat, +h: R4.RS")
# JW.a: by the place
out+=f'''
# the window step by the place
def JW.a({CF}, {SF}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +m: Nat, +ra: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RFull{{}}, d, z, I, N, n, {e}, lim, {Q}, G, out, m), +hs: {{R4.sok(K, Rr.RFull{{}}, eof, N, lim, zz) == True{{}} : Bool}})
    -> {JSx(WINa('at'))}:
  match at:
    case Rr.AMem{{}}:
      JW.m({CFa}, {SFa}, zz, crc, cnt, total, from, m, ra, hs)
    case Rr.ATrl{{}}:
      JW.t({CFa}, {SFa}, zz, crc, cnt, total, from, Rr.ATrl{{}}, m, ra, hs)
    case Rr.AHdr{{}}:
      JW.h({CFa}, {SFa}, zz, crc, cnt, total, from, Rr.AHdr{{}}, False{{}}, m, ra, hs)
    case Rr.AFirst{{}}:
      JW.h({CFa}, {SFa}, zz, crc, cnt, total, from, Rr.AFirst{{}}, True{{}}, m, ra, hs)
    case Rr.AScan{{+fl, +hq}}:
      JW.s({CFa}, {SFa}, zz, crc, cnt, total, from, Rr.AScan{{fl, hq}}, fl, hq, m, ra, hs)
'''
# JW.r: the stopped reader taken apart, by its status
WINr=lambda st: f"Sc.win(Sc.Sv{{Rr.Rd{{zz, crc, cnt, total, from, at, eof2, {st}}}, g}}, sd, lim)"
def stcase(st):
    if st=="Rr.RFull{}":
        b="          "
        return (f"    case Rr.RFull{{}}:\n      match gr:\n        case (+m2, q):\n          match q:\n            case (ri, +hng):\n              match ri:\n                case (+he, q2):\n                  match q2:\n                    case (+hs, ra):\n"
                f"                      %Equal.sym(Bool, eof2, eof, he) : {JSx(f'Sc.win(Sc.Sv{{Rr.Rd{{zz, crc, cnt, total, from, at, _, Rr.RFull{{}}}}, g}}, sd, lim)')}\n"
                f"                      JW.a({CFa}, {SFa}, zz, crc, cnt, total, from, at, m2, ra, hs)\n")
    return f"    case {st}:\n      Arr.C1.Bool.clash.ft({JSx(WINr(st))}, Equal.cong(Rr.Rs, Bool, x => G7.isfl(x), {st}, Rr.RFull{{}}, hf))\n"
sts=["Rr.RGo{}","Rr.RFull{}","Rr.RIn{}","Rr.RDone{}","Rr.RBadCrc{}","Rr.RBadSize{}","Rr.RBadData{}"]
out+=f'''
# the window step from go's stop (gs0's GR), by its status: only RFull
def JW.r({CF}, {SF}, r: Rr.Rd, gr: G0.GR(K, r, d, z, I, N, n, eof, {e}, lim, {Q}, G, out), +hf: {{Sc.status(Sc.Sv{{r, g}}) == Rr.RFull{{}} : Rr.Rs}})
    -> {JSx("Sc.win(Sc.Sv{r, g}, sd, lim)")}:
  match r:
    case Rr.Rd{{zz, +crc, +cnt, +total, +from, at, +eof2, st}}:
      match st:
'''+"".join("      "+l+"\n" for s in sts for l in stcase(s).rstrip("\n").split("\n"))
# JW: the step from JS
JSn=["+k","+x","+m","+I","+N","+n","+eof","+inb","+size","+G","+hr","+hg","ri","+hmk","+hn","+hi","+hzI","+hE","+hsz","+hN","+hB","+hP"]
gq1=open("gq1.bend").read()
pre=gq1[gq1.index("def JND("):]
pre=pre[pre.index("+hd29 = "):pre.index("+nd = ND(")]
import re
pre_lines=[l.strip() for l in pre.strip().split("\n")]
GO="Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim)"
def tailw(ind):
    s="".join(f"{ind}{l}\n" for l in pre_lines)
    s+=f"{ind}+hf2 = Equal.trans(Rr.Rs, Sc.status(Sc.Sv{{{GO}, g}}), Sc.status(Sc.Sv{{r, g}}), Rr.RFull{{}}, Equal.cong(Rr.Rd, Rr.Rs, y => Sc.status(Sc.Sv{{y, g}}), {GO}, r, Equal.sym(Rr.Rd, r, {GO}, hr)), hf)\n"
    s+=f"{ind}+res = JW.r({CFa}, I, N, n, eof, inb, size, G, g, hg, hn, hi, hzI, hE, hsz, hN, hB, b, c, hP, {GO}, gr, hf2)\n"
    s+=f"{ind}JSE.w(K, Sc.Sv{{{GO}, g}}, Sc.Sv{{r, g}}, Equal.cong(Rr.Rd, Sc.Sv, y => Sc.Sv{{y, g}}, {GO}, r, Equal.sym(Rr.Rd, r, {GO}, hr)), z, out, d, cin, lim, Q, sd, b, c, res)\n"
    return s
out+=f'''
# Exported: Reach's RWin step keeps JS: a state with JS whose status is
# RFull, after Sched's win with any drop request sd
def JW(+K: R4.Km, u: Sc.Sv, +z: {L}, +out: {L}, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {{S.p2(15n) == Q : Nat}}, +h28: {{Nat.is_lt(d, 28n) == True{{}} : Bool}}, +hl: {{Rr.out_lim() == lim : U32}}, +b: U64.U64, +c: Nat, js: {JSx("u")}, +sd: U32, +hf: {{Sc.status(u) == Rr.RFull{{}} : Rr.Rs}})
    -> {JSx("Sc.win(u, sd, lim)")}:
  match u:
    case Sc.Sv{{r, g}}:
'''
out+=destr("js", JSn, "      ", tailw)
# mbparam.py: a gzip member's reader (AMem{seen}) through the lemmas
import os as _o; _H = _o.path.dirname(_o.path.abspath(__file__)); sys.path.insert(0, _o.path.join(_H, '../../deflate/proof')); import mbparam
open(sys.argv[1],"w").write(mbparam.seen(out, _o.path.join(_H, 'gq3.bend'), ['JW.c', 'JW.k', 'JW.m']))
