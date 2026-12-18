# Generates lcw2.bend (swap and the rounds from CW): python3 gen_lcw2.py
import sys

KP = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>"
KV = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb"
QV = "Q, out, Wb"
# the new view
I2 = "Nat.add(I, Sx)"
A2 = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)))"
KV2 = f"K, d2, z, {I2}, N2, n2, eof2, e, lim, Q, out, Wb"
HY = "Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)"
HY2 = f"Lp.HY(d2, z, {I2}, N2, n2, eof2, e, lim, Q, P2, v2, inb, stop2)"
HYK = f"Lp.HY(d2, z, {I2}, N2, n2, eof2, e, lim, Q, P2, v2, inb, key)"
SW = "(inb - base : U32)"
# the view change, as lrnx's RNONE takes it
VP = ("+inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, "
      "+hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, "
      "+hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, "
      "+N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2)")
VV = "inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he"

def SWAP(c):
  return f"C.swap({c}, {A2}, n2, {SW}, eof2)"
VW = "d, z, I, N, n, e"
DP = "+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool"
DA = "x, p, l, y, crc, cnt, total, from, em, eofr"
BRX = f"D.Br{{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}}"
def C1(o, at, br=BRX):
  return f"C.Ch{{Rr.Rd{{W.Wz{{{br}, {o}, On.zps(x), On.zph(x), On.zla(x)}}, crc, cnt, total, from, {at}, eofr, Rr.RGo{{}}}}, em, Lp.ocd(l)}}"
E0 = C1("Arr.AR.toArr(y)", "Lr.pa(p)", f"On.zbr(x, {VW})")
def SWW(c):
  return f"SWW({c}, {KV2}, G)"
def DN(c, b="base", s="stop"):
  return f"{{Lp.dn(C.place({c}, {b}), {s}) == True{{}} : Bool}}"
def SK(c):
  return f"{{Lp.stk({c}) == False{{}} : Bool}}"
def ADV(c, s, b="inb"):
  return f"C.adv(1n, C.adv_go(C.place({c}, {b}), {s}), lim, e, {s}, {b})"
def AQW(p, c, kv, b, s, G="G", m="m"):
  return f"Lcw1.AQW({p}, {c}, {kv}, {b}, {s}, {G}, {m})"
def CJ(c, kv=KV, m="m"):
  return f"Lw.CJ({c}, {kv}, G, {m})"
def PP(c):
  return f"C.Pp{{{c}, Ladvn.pq({c}, base), Ladvn.pat({c}), Ladvn.pgo({c})}}"
def nest(names, body, ind, h="h"):
  s = ""
  for i, k in enumerate(names[:-1]):
    nxt = names[-1] if i == len(names) - 2 else f"{h}{i+1}"
    cur = h if i == 0 else f"{h}{i}"
    s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case (+{k}, +{nxt}):\n"
    ind += 4
  return s + " " * ind + body + "\n"
CJN = ["p1", "hat", "hgo", "os", "ey", "y1", "ho", "hp", "efp", "hO", "sv", "h2y", "hpf", "hOB", "hBA", "hem", "hou", "ri", "hh"]
# CJ's fields past hst, as parameters
JP = ("+os: List<&2, U32>, +ey: Nat, +y1: Arr.D.BT, +ho: {Arr.AR.toArr(y) == Arr.AR.toArr(y1) : Array<U32>}, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}, +efp: {from == On.zps(x) : U32}, "
      "+hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, "
      "+hpf: {Arr.AR.perf(ey, y1) == True{} : Bool}, +hOB: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hBA: {Rs.BA(ey, y1, os) == True{} : Bool}, "
      "+hh: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == True{} : Bool}")
JA = "os, ey, y1, ho, hp, efp, hO, sv, h2y, hpf, hOB, hBA, hh"
o = []
o.append(r"""# Swap and the rounds from CW (PAR-PLAN.md 10, step 6). Written by
# gen_lcw2.py.
# SWCW: the swap into the next view keeps CW (lswp's SWP for CI; for CJ the
# swap changes only the reader's input, so SWP on the packed twin gives the
# new reader's invariant). ENONE/EGOT/ESON: the round's equations for any
# chain. RNONEW, RSONW, RGOTW: lrnx's RNONE/RGOT and lrnd's RSON from CW
# (with lcw1's ONEW for the step).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/stream.bend as St
import ../../../proof-kit/lists.bend as Lk
import ../../../deflate/proof/hblock.bend as Hb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ./lons.bend as On
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./ladvn.bend as Ladvn
import ./lnfl.bend as Lnf
import ./lview.bend as Lv
import ./lswp.bend as Lsw
import ./lswp2.bend as Lsw2
import ./lhq.bend as Lhq
import ./lrnd.bend as Lrnd
import ./lres.bend as Rs
import ./lwin.bend as Lw
import ./lcw1.bend as Lcw1

# The swap
# --------

# Exported: after the swap: CW in the new view (some j, m2 < 4 + N2), not stk
""")
HK = "+hk: {R4.isok(K) == True{} : Bool}"
CWW = f"chw(w, {VW})"
o.append(f"""# CW as data
# ----------

type Cw is Data:
  WI{{cs: Lsw2.Cs}}
  WJ{{cj: Lcw1.Cj}}

# Exported: the chain of w (lswp2's chs or lcw1's chj)
def chw(+w: Cw, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> C.Ch:
  match w:
    case WI{{+cs}}:
      Lsw2.chs(cs, {VW})
    case WJ{{+cj}}:
      Lcw1.chj(cj, {VW})

def CWDI(-c: C.Ch, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, r: Sigma<&2, &2, Lsw2.Cs, cs => {{c == Lsw2.chs(cs, {VW}) : C.Ch}}>) -> Sigma<&2, &2, Cw, w => {{c == {CWW} : C.Ch}}>:
  match r:
    case (+cs, +ec):
      (WI{{cs}}, ec)

def CWDJ(-c: C.Ch, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, r: Sigma<&2, &2, Lcw1.Cj, cj => {{c == Lcw1.chj(cj, {VW}) : C.Ch}}>) -> Sigma<&2, &2, Cw, w => {{c == {CWW} : C.Ch}}>:
  match r:
    case (+cj, +ec):
      (WJ{{cj}}, ec)

# Exported: a live chain with CW is chw of data
def CWD(+j: Bool, c: C.Ch, {KP}, +G: List<&2, U32>, +m: Nat, {HK}, +hcw: Lw.CW(j, c, c, c, {KV}, G, m)) -> Sigma<&2, &2, Cw, w => {{c == {CWW} : C.Ch}}>:
  match j:
    case True{{}}:
      CWDJ(c, {VW}, Lcw1.CJD(c, {KV}, G, m, hcw))
    case False{{}}:
      CWDI(c, {VW}, Lsw2.DESCK(c, {KV}, G, m, hk, hcw))

""")
o.append(f"""def SWW(c: C.Ch, {KP}, +G: List<&2, U32>) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, j => Sigma<&2, &2, {{Nat.is_lt(m2, 4n+N) == True{{}} : Bool}}, _ => Sigma<&2, &2, Lw.CW(j, c, c, c, {KV}, G, m2), _ => {SK('c')}>>>>

# SWP's result as SWW (j = False)
def SWQW(-c: C.Ch, {KP}, +G: List<&2, U32>, +h: Lsw.SWQ(c, c, c, c, {KV}, G)) -> SWW(c, {KV}, G):
  match h:
    case (+m2, +h1):
      match h1:
        case (+hm, +h2):
          match h2:
            case (+ci, +hk):
              (m2, (False{{}}, (hm, (ci, hk))))

# The chain as data, its buffer written out (lful3's)
def ztv(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat) -> Arr.D.BT:
  match x:
    case Lp.ZM{{+os, +pos, +s, +k}}:
      Pk.packr(d, Wp.win(z, I, N))
    case Lp.ZB{{+p, +os, +pos}}:
      Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), []))

def zbq(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{{+os, +pos, +s, +k}}:
      Hb.rpos(Ws.srd(s))
    case Lp.ZB{{+p, +os, +pos}}:
      p

def zbf(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{{+os, +pos, +s, +k}}:
      Hb.rbuf(Ws.srd(s))
    case Lp.ZB{{+p, +os, +pos}}:
      0

def zbc(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{{+os, +pos, +s, +k}}:
      Hb.rcnt(Ws.srd(s))
    case Lp.ZB{{+p, +os, +pos}}:
      0

def ZBR(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {{On.zbr(x, {VW}) == {BRX} : D.Br}}:
  match x:
    case Lp.ZM{{+os, +pos, +s, +k}}:
      {{==}}
    case Lp.ZB{{+p, +os, +pos}}:
      {{==}}
""")
T = C1('Arr.AR.toArr(Pk.packr(e, os))', 'Lr.pa(p1)')
CJ1 = C1('Arr.AR.toArr(y)', 'Lr.pa(p1)')
CJ0 = C1('Arr.AR.toArr(y)', 'Lr.pa(p)')
o.append(f"""
# CJ's swap, from SWP on the packed twin (its CI)
def CJSW2({KP}, +G: List<&2, U32>, {DP}, +p1: Lr.Pl, {JP}, +base: U32, +stop: U32, {VP}, +sq: Lsw.SWQ({', '.join([SWAP(T)]*4)}, {KV2}, G)) -> {SWW(SWAP(CJ1))}:
  match sq:
    case (+m2, +h1):
      match h1:
        case (+hm, +h2):
          match h2:
            case (+ci, +hk):
              match ci:
                case (+ri, +c1):
                  match c1:
                    case (+hem, +hou):
                      (m2, (True{{}}, (hm, ((p1, ({{==}}, ({{==}}, (os, (ey, (y1, (ho, (hp, (efp, (hO, (sv, (h2y, (hpf, (hOB, (hBA, (hem, (hou, (ri, hh)))))))))))))))))), hk))))

def CJSW3({KP}, +G: List<&2, U32>, +m: Nat, {DP}, +p1: Lr.Pl, +hat: {{Lr.pa(p) == Lr.pa(p1) : Rr.At}}, {JP},
    +hem: {{Nat.is_lt(U32.to_nat(On.zps(x)), U32.to_nat(em)) == False{{}} : Bool}}, +hou: Lr.OUP(U32.to_nat(em), Lp.ocd(l), out, G, Wb), +ri: R4.RI(K, Rr.Rd{{W.Wz{{{BRX}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{{}}}}, d, z, I, N, n, eof, e, lim, Q, G, out, m),
    +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +hdn: {DN(CJ0)}, +hsk: {SK(CJ0)}) -> {SWW(SWAP(CJ0))}:
  %Equal.sym(Rr.At, Lr.pa(p), Lr.pa(p1), hat) : {SWW(SWAP(C1('Arr.AR.toArr(y)', '_')))}
  CJSW2({KV}, G, {DA}, p1, {JA}, base, stop, {VV}, Lsw.SWP({T}, {KV}, G, m, Sx, N2, d2, n2, {SW}, eof2, hs, hN, he, Lhq.HBK({T}, {KV}, G, m, hk, (ri, (hem, hou))), Lhq.HQ({T}, {KV}, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, (ri, (hem, hou)), (%Equal.sym(C.Pp, C.place({T}, base), {PP(T)}, Ladvn.PLG({T}, base)) : {{Lp.dn(_, stop) == True{{}} : Bool}}; (%Ladvn.PLG({CJ1}, base) : {{Lp.dn(_, stop) == True{{}} : Bool}}; (%hat : {DN(C1('Arr.AR.toArr(y)', '_'))}; hdn))), {{==}}, hsk), (ri, (hem, hou))))

# CJ taken apart
def CJSW1({KP}, +G: List<&2, U32>, +m: Nat, {DP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +h: {CJ(CJ0)}, +hdn: {DN(CJ0)}, +hsk: {SK(CJ0)}) -> {SWW(SWAP(CJ0))}:
""")
o.append(nest(CJN, f"CJSW3({KV}, G, m, {DA}, p1, hat, {JA}, hem, hou, ri, P, v, base, stop, hy, {VV}, hdn, hsk)", 2))
o.append(f"""
# the buffer written out
def SWCJ3({KP}, +G: List<&2, U32>, +m: Nat, {DP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +h: {CJ(E0)}, +hdn: {DN(E0)}, +hsk: {SK(E0)}) -> {SWW(SWAP(E0))}:
  %Equal.sym(D.Br, On.zbr(x, {VW}), {BRX}, ZBR(x, {VW})) : {SWW(SWAP(C1('Arr.AR.toArr(y)', 'Lr.pa(p)', '_')))}
  CJSW1({KV}, G, m, {DA}, P, v, base, stop, hy, {VV}, (%ZBR(x, {VW}) : {CJ(C1('Arr.AR.toArr(y)', 'Lr.pa(p)', '_'))}; h), (%ZBR(x, {VW}) : {DN(C1('Arr.AR.toArr(y)', 'Lr.pa(p)', '_'))}; hdn), (%ZBR(x, {VW}) : {SK(C1('Arr.AR.toArr(y)', 'Lr.pa(p)', '_'))}; hsk))

def SWCJ2(+cj: Lcw1.Cj, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +h: {CJ(f'Lcw1.chj(cj, {VW})')}, +hdn: {DN(f'Lcw1.chj(cj, {VW})')}, +hsk: {SK(f'Lcw1.chj(cj, {VW})')}) -> {SWW(SWAP(f'Lcw1.chj(cj, {VW})'))}:
  match cj:
    case Lcw1.Cj{{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}}:
      SWCJ3({KV}, G, m, {DA}, P, v, base, stop, hy, {VV}, h, hdn, hsk)

def SWCJ(-c: C.Ch, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +h: {CJ('c')}, +hdn: {DN('c')}, +hsk: {SK('c')}, r: Sigma<&2, &2, Lcw1.Cj, cj => {{c == Lcw1.chj(cj, {VW}) : C.Ch}}>) -> {SWW(SWAP('c'))}:
  match r:
    case (+cj, +ec):
      %Equal.sym(C.Ch, c, Lcw1.chj(cj, {VW}), ec) : {SWW(SWAP('_'))}
      SWCJ2(cj, {KV}, G, m, P, v, base, stop, hy, {VV}, (%ec : {CJ('_')}; h), (%ec : {DN('_')}; hdn), (%ec : {SK('_')}; hsk))

# Exported: the swap from CW
def SWCW(+w: Cw, +j: Bool, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP},
    +hcw: Lw.CW(j, {CWW}, {CWW}, {CWW}, {KV}, G, m), +hdn: {DN(CWW)}, +hnf: {{Lnf.nfc({CWW}) == True{{}} : Bool}}, +hsk: {SK(CWW)}) -> {SWW(SWAP(CWW))}:
  match j:
    case True{{}}:
      SWCJ({CWW}, {KV}, G, m, P, v, base, stop, hy, {VV}, hcw, hdn, hsk, Lcw1.CJD({CWW}, {KV}, G, m, hcw))
    case False{{}}:
      SWQW({SWAP(CWW)}, {KV2}, G, Lsw.SWP({CWW}, {KV}, G, m, Sx, N2, d2, n2, {SW}, eof2, hs, hN, he, Lhq.HBK({CWW}, {KV}, G, m, hk, hcw), Lhq.HQ({CWW}, {KV}, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, hcw, hdn, hnf, hsk), hcw))
""")
NV = "Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => "
HK = "+hk: {R4.isok(K) == True{} : Bool}"
def RES_NONE(c):
  pw = ADV(SWAP(c), 'stop2')
  return f"Sigma<&2, &2, {{C.ch_round(C.Cr{{{c}, base, Con{{C.SNone{{C.Vw{{{A2}, n2, inb, eof2, stop2}}}}, t}}, h}}, fuel, lim, e) == C.ch_if(Lp.dn({pw}, stop2), Lp.pc({pw}), inb, stop2, t) : C.Cr}}, _ => {NV}Sigma<&2, &2, {AQW(pw, SWAP(c), KV2, 'inb', 'stop2', 'G', 'm2')}, _ => {{Lnf.nfc(Lp.pc({pw})) == True{{}} : Bool}}>>>>"
def RES_GOT(c):
  pk = ADV(SWAP(c), 'key')
  return f"{NV}Sigma<&2, &2, {AQW(pk, SWAP(c), KV2, 'inb', 'key', 'G', 'm2')}, _ => {{Lnf.nfc(Lp.pc({pk})) == True{{}} : Bool}}>>>"
def RES_SON(c):
  pc = ADV(c, 'stop', 'base')
  return f"Sigma<&2, &2, {{C.ch_round(C.Cr{{{c}, base, Con{{C.SOn{{stop}}, t}}, h}}, fuel, lim, e) == C.ch_if(Lp.dn({pc}, stop), Lp.pc({pc}), base, stop, t) : C.Cr}}, _ => Sigma<&2, &2, {AQW(pc, c, KV, 'base', 'stop')}, _ => {{Lnf.nfc(Lp.pc({pc})) == True{{}} : Bool}}>>"
CWW = f"chw(w, {VW})"
o.append(f"""
# The rounds
# ----------

# Exported: the round at SNone{{view}} (n2 not 0) for any chain: ch_if after
# one step of the chain swapped into the view
def ENONE(c: C.Ch, A: Array<U32>, +n2: U32, +inb: U32, +eof2: Bool, +stop2: U32, +base: U32, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, +lim: U32, +e: Nat, +hne: {{U32.is_eq(n2, 0) == False{{}} : Bool}}) -> {{C.ch_round(C.Cr{{c, base, Con{{C.SNone{{C.Vw{{A, n2, inb, eof2, stop2}}}}, t}}, h}}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, {SW}, eof2), inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, {SW}, eof2), inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}}:
  %Equal.sym(Bool, U32.is_eq(n2, 0), False{{}}, hne) : {{C.ch_none(_, c, A, n2, inb, eof2, stop2, base, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, {SW}, eof2), inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, {SW}, eof2), inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}}
  Lrnd.CEND(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, {SW}, eof2), inb), stop2), lim, e, stop2, inb), inb, stop2, t)

# Exported: the round at an empty SNone{{view}} leaves the chain
def EZERO(-c: C.Ch, -A: Array<U32>, +n2: U32, +inb: U32, -eof2: Bool, +stop2: U32, +base: U32, -t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, +lim: U32, +e: Nat, +hz: {{U32.is_eq(n2, 0) == True{{}} : Bool}}) -> {{C.ch_round(C.Cr{{c, base, Con{{C.SNone{{C.Vw{{A, n2, inb, eof2, stop2}}}}, t}}, h}}, fuel, lim, e) == C.Cr{{c, base, t, False{{}}}} : C.Cr}}:
  %Equal.sym(Bool, U32.is_eq(n2, 0), True{{}}, hz) : {{C.ch_none(_, c, A, n2, inb, eof2, stop2, base, t, fuel, lim, e) == C.Cr{{c, base, t, False{{}}}} : C.Cr}}
  {{==}}

# Exported: the round at SGot{{view, x, key}} for any chain: ch_hit on the
# chain swapped into the view and stepped once towards the key
def EGOT(c: C.Ch, A: Array<U32>, +n2: U32, +inb: U32, +eof2: Bool, +stop2: U32, -x: C.Xs, +key: U32, +base: U32, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, +lim: U32, +e: Nat) -> {{C.ch_round(C.Cr{{c, base, Con{{C.SGot{{C.Vw{{A, n2, inb, eof2, stop2}}, x, key}}, t}}, h}}, fuel, lim, e) == C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, {SW}, eof2), inb), key), lim, e, key, inb), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, {SW}, eof2), inb), key), lim, e, key, inb)), x, n2, inb, eof2, stop2, key, t, fuel, lim, e) : C.Cr}}:
  Lsw2.CAT(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, {SW}, eof2), inb), key), lim, e, key, inb), x, n2, inb, eof2, stop2, key, t, fuel, lim, e)

# Exported: ch_hit with no hit: ch_if after one step to the view's stop
def EMISS(c: C.Ch, -x: C.Xs, +n2: U32, +inb: U32, +eof2: Bool, +stop2: U32, +key: U32, t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> {{C.ch_hit(False{{}}, c, x, n2, inb, eof2, stop2, key, t, fuel, lim, e) == C.ch_if(Lp.dn({ADV('c', 'stop2')}, stop2), Lp.pc({ADV('c', 'stop2')}), inb, stop2, t) : C.Cr}}:
  Lrnd.CEND({ADV('c', 'stop2')}, inb, stop2, t)

# the round at SOn from data
def RSONY(+w: Cw, +j: Bool, {KP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, +G: List<&2, U32>, +m: Nat, +hcw: Lw.CW(j, {CWW}, {CWW}, {CWW}, {KV}, G, m), +hsk: {SK(CWW)}, +hnf: {{Lnf.nfc({CWW}) == True{{}} : Bool}}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat) -> {RES_SON(CWW)}:
  (Lrnd.RSON({CWW}, base, stop, t, h, fuel, lim, e), (Lcw1.ONEW(j, {CWW}, {KV}, P, v, base, stop, hy, G, m, hcw, hsk), Lnf.NFA({CWW}, lim, e, stop, base, hnf)))

def RSONX(-c: C.Ch, +j: Bool, {KP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, +G: List<&2, U32>, +m: Nat, +hcw: Lw.CW(j, c, c, c, {KV}, G, m), +hsk: {SK('c')}, +hnf: {{Lnf.nfc(c) == True{{}} : Bool}}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, r: Sigma<&2, &2, Cw, w => {{c == {CWW} : C.Ch}}>) -> {RES_SON('c')}:
  match r:
    case (+w, +ec):
      %Equal.sym(C.Ch, c, {CWW}, ec) : {RES_SON('_')}
      RSONY(w, j, {KV}, P, v, base, stop, hy, G, m, (%ec : Lw.CW(j, _, _, _, {KV}, G, m); hcw), (%ec : {SK('_')}; hsk), (%ec : {{Lnf.nfc(_) == True{{}} : Bool}}; hnf), t, h, fuel)

# Exported: the round at SOn{{stop}} from CW: ch_if after one step (ONEW)
def RSONW(+j: Bool, c: C.Ch, {KP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, +G: List<&2, U32>, +m: Nat, {HK}, +hcw: Lw.CW(j, c, c, c, {KV}, G, m), +hsk: {SK('c')}, +hnf: {{Lnf.nfc(c) == True{{}} : Bool}}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat) -> {RES_SON('c')}:
  RSONX(c, j, {KV}, P, v, base, stop, hy, G, m, hcw, hsk, hnf, t, h, fuel, CWD(j, c, {KV}, G, m, hk, hcw))

# the step from the swapped chain
def RNONE3(+w: Cw, {KP}, +G: List<&2, U32>, +base: U32, +stop: U32, {VP}, +P2: Nat, +v2: Nat, +stop2: U32, +hy2: {HY2}, +hnf: {{Lnf.nfc({CWW}) == True{{}} : Bool}}, +sw: {SWW(SWAP(CWW))}) -> {NV}Sigma<&2, &2, {AQW(ADV(SWAP(CWW), 'stop2'), SWAP(CWW), KV2, 'inb', 'stop2', 'G', 'm2')}, _ => {{Lnf.nfc(Lp.pc({ADV(SWAP(CWW), 'stop2')})) == True{{}} : Bool}}>>>:
  match sw:
    case (+m2, +s1):
      match s1:
        case (+j2, +s2):
          match s2:
            case (+hm, +s3):
              match s3:
                case (+cw2, +hk2):
                  (m2, (hm, (Lcw1.ONEW(j2, {SWAP(CWW)}, {KV2}, P2, v2, inb, stop2, hy2, G, m2, cw2, hk2), Lnf.NFA({SWAP(CWW)}, lim, e, stop2, inb, Lnf.NFS({CWW}, {A2}, n2, {SW}, eof2, hnf)))))

def RNONEY(+w: Cw, +j: Bool, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +P2: Nat, +v2: Nat, +stop2: U32, +hy2: {HY2}, +hne: {{U32.is_eq(n2, 0) == False{{}} : Bool}},
    +hcw: Lw.CW(j, {CWW}, {CWW}, {CWW}, {KV}, G, m), +hdn: {DN(CWW)}, +hnf: {{Lnf.nfc({CWW}) == True{{}} : Bool}}, +hsk: {SK(CWW)}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat) -> {RES_NONE(CWW)}:
  (ENONE({CWW}, {A2}, n2, inb, eof2, stop2, base, t, h, fuel, lim, e, hne), RNONE3(w, {KV}, G, base, stop, {VV}, P2, v2, stop2, hy2, hnf, SWCW(w, j, {KV}, G, m, P, v, base, stop, hy, {VV}, hcw, hdn, hnf, hsk)))

def RNONEX(-c: C.Ch, +j: Bool, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +P2: Nat, +v2: Nat, +stop2: U32, +hy2: {HY2}, +hne: {{U32.is_eq(n2, 0) == False{{}} : Bool}},
    +hcw: Lw.CW(j, c, c, c, {KV}, G, m), +hdn: {DN('c')}, +hnf: {{Lnf.nfc(c) == True{{}} : Bool}}, +hsk: {SK('c')}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, r: Sigma<&2, &2, Cw, w => {{c == {CWW} : C.Ch}}>) -> {RES_NONE('c')}:
  match r:
    case (+w, +ec):
      %Equal.sym(C.Ch, c, {CWW}, ec) : {RES_NONE('_')}
      RNONEY(w, j, {KV}, G, m, P, v, base, stop, hy, {VV}, P2, v2, stop2, hy2, hne, (%ec : Lw.CW(j, _, _, _, {KV}, G, m); hcw), (%ec : {DN('_')}; hdn), (%ec : {{Lnf.nfc(_) == True{{}} : Bool}}; hnf), (%ec : {SK('_')}; hsk), t, h, fuel)

# Exported: the round at SNone{{view}} (not empty) from CW (lrnx's RNONE)
def RNONEW(+j: Bool, c: C.Ch, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +P2: Nat, +v2: Nat, +stop2: U32, +hy2: {HY2}, +hne: {{U32.is_eq(n2, 0) == False{{}} : Bool}},
    +hcw: Lw.CW(j, c, c, c, {KV}, G, m), +hdn: {DN('c')}, +hnf: {{Lnf.nfc(c) == True{{}} : Bool}}, +hsk: {SK('c')}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat) -> {RES_NONE('c')}:
  RNONEX(c, j, {KV}, G, m, P, v, base, stop, hy, {VV}, P2, v2, stop2, hy2, hne, hcw, hdn, hnf, hsk, t, h, fuel, CWD(j, c, {KV}, G, m, hk, hcw))

# the step towards the key from the swapped chain
def RGOT3(+w: Cw, {KP}, +G: List<&2, U32>, +base: U32, +stop: U32, {VP}, +P2: Nat, +v2: Nat, +key: U32, +hyk: {HYK}, +hnf: {{Lnf.nfc({CWW}) == True{{}} : Bool}}, +sw: {SWW(SWAP(CWW))}) -> {RES_GOT(CWW)}:
  match sw:
    case (+m2, +s1):
      match s1:
        case (+j2, +s2):
          match s2:
            case (+hm, +s3):
              match s3:
                case (+cw2, +hk2):
                  (m2, (hm, (Lcw1.ONEW(j2, {SWAP(CWW)}, {KV2}, P2, v2, inb, key, hyk, G, m2, cw2, hk2), Lnf.NFA({SWAP(CWW)}, lim, e, key, inb, Lnf.NFS({CWW}, {A2}, n2, {SW}, eof2, hnf)))))

def RGOTY(+w: Cw, +j: Bool, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +P2: Nat, +v2: Nat, +key: U32, +hyk: {HYK},
    +hcw: Lw.CW(j, {CWW}, {CWW}, {CWW}, {KV}, G, m), +hdn: {DN(CWW)}, +hnf: {{Lnf.nfc({CWW}) == True{{}} : Bool}}, +hsk: {SK(CWW)}) -> {RES_GOT(CWW)}:
  RGOT3(w, {KV}, G, base, stop, {VV}, P2, v2, key, hyk, hnf, SWCW(w, j, {KV}, G, m, P, v, base, stop, hy, {VV}, hcw, hdn, hnf, hsk))

def RGOTX(-c: C.Ch, +j: Bool, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +P2: Nat, +v2: Nat, +key: U32, +hyk: {HYK},
    +hcw: Lw.CW(j, c, c, c, {KV}, G, m), +hdn: {DN('c')}, +hnf: {{Lnf.nfc(c) == True{{}} : Bool}}, +hsk: {SK('c')}, r: Sigma<&2, &2, Cw, w => {{c == {CWW} : C.Ch}}>) -> {RES_GOT('c')}:
  match r:
    case (+w, +ec):
      %Equal.sym(C.Ch, c, {CWW}, ec) : {RES_GOT('_')}
      RGOTY(w, j, {KV}, G, m, P, v, base, stop, hy, {VV}, P2, v2, key, hyk, (%ec : Lw.CW(j, _, _, _, {KV}, G, m); hcw), (%ec : {DN('_')}; hdn), (%ec : {{Lnf.nfc(_) == True{{}} : Bool}}; hnf), (%ec : {SK('_')}; hsk))

# Exported: the round at SGot{{view, x, key}} from CW, its first step: the
# chain swapped in and stepped once towards the key (lrnx's RGOT before the
# hit test); EGOT gives the round, EMISS the miss
def RGOTW(+j: Bool, c: C.Ch, {KP}, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, {VP}, +P2: Nat, +v2: Nat, +key: U32, +hyk: {HYK},
    +hcw: Lw.CW(j, c, c, c, {KV}, G, m), +hdn: {DN('c')}, +hnf: {{Lnf.nfc(c) == True{{}} : Bool}}, +hsk: {SK('c')}) -> {RES_GOT('c')}:
  RGOTX(c, j, {KV}, G, m, P, v, base, stop, hy, {VV}, P2, v2, key, hyk, hcw, hdn, hnf, hsk, CWD(j, c, {KV}, G, m, hk, hcw))
""")
open(sys.argv[1] if len(sys.argv) > 1 else "lcw2.bend", "w").write("".join(o))
