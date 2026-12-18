# Generates lcw1.bend (CJ as data; one adv step from CW): python3 gen_lcw1.py
import sys

KP = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>"
KV = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb"
VW = "d, z, I, N, n, e"
HV = "d, z, I, N, n, eof, e, lim, Q, P, v, base, stop"
HY = f"Lp.HY({HV})"
SB = "(stop - (base << 3n) : U32)"
# a live chain taken apart
XP = "-br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>"
XPL = XP.replace("-oc: List<&1, C.Oc>", "oc: List<&1, C.Oc>")
XA = "br, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc"
CX = "C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}"
# the chain from data (Cj's fields)
DP = "+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool"
DA = "x, p, l, y, crc, cnt, total, from, em, eofr"
E0 = f"C.Ch{{Rr.Rd{{W.Wz{{On.zbr(x, {VW}), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{{}}}}, em, Lp.ocd(l)}}"
WP = "W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}"
WZ = f"W.Wz{{On.zbr(x, {VW}), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}}"
CJR = f"Sigma<&2, &2, Cj, cj => {{{CX} == chj(cj, {VW}) : C.Ch}}>"

def ON(c):
  return f"C.on(C.rebase({c}, e), lim, {SB})"
def ADV(k, c):
  return f"C.adv({k}, C.adv_go(C.place({c}, base), stop), lim, e, stop, base)"
def PP(c):
  return f"C.Pp{{{c}, Ladvn.pq({c}, base), Ladvn.pat({c}), Ladvn.pgo({c})}}"
def PPT(c):
  return f"C.Pp{{{c}, Ladvn.pq({c}, base), Ladvn.pat({c}), True{{}}}}"
def BB(c):
  return f"Bool.and(Ladvn.pat({c}), U32.is_le(stop, Ladvn.pq({c}, base)))"
def AQ1(p, c, G="G", m="m"):
  return f"Lrnd.AQ1({', '.join([p]*8)}, {c}, {KV}, base, stop, {G}, {m})"
def AQW(p, c, G="G", m="m"):
  return f"AQW({p}, {c}, {KV}, base, stop, {G}, {m})"
def CJ(c, G="G", m="m"):
  return f"Lw.CJ({c}, {KV}, {G}, {m})"
def CI(c, G="G", m="m"):
  return f"Lr.CI({c}, {c}, {c}, {KV}, {G}, {m})"
def LT(c, c2, G="G", m="m", G2="G2", m2="m2"):
  return f"Nat.is_lt(Nat.add({m2}, Nat.add(Lr.cps({c}), Pk.lenn({G}))), Nat.add({m}, Nat.add(Lr.cps({c2}), Pk.lenn({G2}))))"
def CXR(**k):
  f = dict(br="br", o="o", pos="pos", ph="ph", last="last", at="at", st="st", oc="oc", wz=None)
  f.update(k)
  wz = f["wz"] or f"W.Wz{{{f['br']}, {f['o']}, {f['pos']}, {f['ph']}, {f['last']}}}"
  return f"C.Ch{{Rr.Rd{{{wz}, crc, cnt, total, from, {f['at']}, eofr, {f['st']}}}, em, {f['oc']}}}"

def nest(names, body, ind, h="h"):
  # match a right-nested pair into names
  s = ""
  for i, k in enumerate(names[:-1]):
    nxt = names[-1] if i == len(names) - 2 else f"{h}{i+1}"
    cur = h if i == 0 else f"{h}{i}"
    s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case (+{k}, +{nxt}):\n"
    ind += 4
  return s + " " * ind + body + "\n"

CJN = ["p", "hat", "hst", "os", "ey", "y", "ho", "hp", "efp", "hO", "sv", "h2y", "hpf", "hOB", "hBA", "hem", "hou", "ri", "hh"]

o = []
o.append(r"""# CJ as data and one adv step from CW (PAR-PLAN.md 10, step 6). Written by
# gen_lcw1.py.
# A chain the round left after a run may hold the run's window (lwin's CJ)
# rather than its packed twin (CI); CW is either.
# CJD: a live chain with CJ is chj of data (Cj: lplace's Zf for the reader
# and its buffer, the window y, the output list as Od), so lemmas can use
# it more than once. ONEW: adv with fuel 1 (few()) from a chain with CW
# that is not stk gives place(c', base) for a chain c' with CW (some j2,
# G2, m2), not stk, done at stop or with progress (lrnd's AQ1 with CW for
# CI). From CJ: the step cuts the window (lwin's RB.JC) and is then lons's
# step; a CJ chain done at stop stays.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lons.bend as On
import ./ladv.bend as Ladv
import ./ladvn.bend as Ladvn
import ./lmstep.bend as Lm
import ./lrnd.bend as Lrnd
import ./lwin.bend as Lw

# CJ as data
# ----------

type Cj is Data:
  Cj{x: Lp.Zf, p: Lr.Pl, l: List<&2, Lp.Od>, y: Arr.D.BT, crc: U32, cnt: U32, total: U32, from: U32, em: U32, eofr: Bool}

# Exported: the chain of cj in the view z[I, I + N): ladvn's chd with the
# window y
def chj(+c: Cj, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> C.Ch:
  match c:
    case Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
""")
o.append(f"""      {E0}

# a window put in
def wrep(w: W.Wz, a: Array<U32>) -> W.Wz:
  match w:
    case W.Wz{{br, o, pos, ph, last}}:
      W.Wz{{br, a, pos, ph, last}}

# the equation
def CJEQ(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, {XP}, +os: List<&2, U32>, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +hat: {{at == Lr.pa(p) : Rr.At}}, +hst: {{st == Rr.RGo{{}} : Rr.Rs}}, +ho: {{o == Arr.AR.toArr(y) : Array<U32>}}, +eW: {{{WP} == {WZ} : W.Wz}}, +eo: {{oc == Lp.ocd(l) : List<&1, C.Oc>}}) -> {{{CX} == {E0} : C.Ch}}:
  %Equal.sym(Rr.Rs, st, Rr.RGo{{}}, hst) : {{{CXR(st='_')} == {E0} : C.Ch}}
  %Equal.sym(Rr.At, at, Lr.pa(p), hat) : {{{CXR(st='Rr.RGo{}', at='_')} == {E0} : C.Ch}}
  %Equal.sym(Array<U32>, o, Arr.AR.toArr(y), ho) : {{{CXR(st='Rr.RGo{}', at='Lr.pa(p)', o='_')} == {E0} : C.Ch}}
  %Equal.sym(List<&1, C.Oc>, oc, Lp.ocd(l), eo) : {{{CXR(st='Rr.RGo{}', at='Lr.pa(p)', o='Arr.AR.toArr(y)', oc='_')} == {E0} : C.Ch}}
  %Equal.sym(W.Wz, W.Wz{{br, Arr.AR.toArr(y), pos, ph, last}}, W.Wz{{On.zbr(x, {VW}), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}}, Equal.cong(W.Wz, W.Wz, w => wrep(w, Arr.AR.toArr(y)), {WP}, {WZ}, eW)) : {{{CXR(st='Rr.RGo{}', at='Lr.pa(p)', oc='Lp.ocd(l)', wz='_')} == {E0} : C.Ch}}
  {{==}}

def CJD2({KP}, +G: List<&2, U32>, +m: Nat, {XP}, +p: Lr.Pl, +hat: {{at == Lr.pa(p) : Rr.At}}, +hst: {{st == Rr.RGo{{}} : Rr.Rs}}, +os: List<&2, U32>, +y: Arr.D.BT, +ho: {{o == Arr.AR.toArr(y) : Array<U32>}}, zx: Sigma<&2, &2, Lp.Zf, x => {{{WP} == Lp.zd(x, {VW}) : W.Wz}}>, ol: Sigma<&2, &2, List<&2, Lp.Od>, l => {{oc == Lp.ocd(l) : List<&1, C.Oc>}}>) -> {CJR}:
  match zx:
    case (+x, +ez):
      match ol:
        case (+l, +eo):
          (Cj{{{DA}}}, CJEQ({VW}, {XA}, os, x, p, l, y, hat, hst, ho, Equal.trans(W.Wz, {WP}, Lp.zd(x, {VW}), {WZ}, ez, On.ZSPL(x, {VW})), eo))

def CJD3({KP}, +G: List<&2, U32>, +m: Nat, {XPL}, +p: Lr.Pl, +hat: {{at == Lr.pa(p) : Rr.At}}, +hst: {{st == Rr.RGo{{}} : Rr.Rs}}, +os: List<&2, U32>, +y: Arr.D.BT, +ho: {{o == Arr.AR.toArr(y) : Array<U32>}}, +hou: Lr.OUP(U32.to_nat(em), oc, out, G, Wb), +ri: R4.RI(K, Rr.Rd{{{WP}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{{}}}}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> {CJR}:
  match hou:
    case (+W0, +u1):
      match u1:
        case (+ou, +u2):
          match ri:
            case (+he2, +r1):
              match r1:
                case (+hs, +ra):
                  CJD2({KV}, G, m, {XA}, p, hat, hst, os, y, ho, Lp.ZE(K, Lr.pa(p), {WP}, from, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m, ra), Lp.OCE(oc, W0, Wb, ou))

def CJD1({KP}, +G: List<&2, U32>, +m: Nat, {XPL}, +h: {CJ(CX)}) -> {CJR}:
""")
o.append(nest(CJN, f"CJD3({KV}, G, m, {XA}, p, hat, hst, os, y, ho, hou, ri)", 2))
o.append(f"""
# Exported: a live chain with CJ is chj of data
def CJD(c: C.Ch, {KP}, +G: List<&2, U32>, +m: Nat, +h: {CJ('c')}) -> Sigma<&2, &2, Cj, cj => {{c == chj(cj, {VW}) : C.Ch}}>:
  match c:
    case C.Ch{{rd, +em, oc}}:
      match rd:
        case Rr.Rd{{zz, +crc, +cnt, +total, +from, at, +eofr, st}}:
          match zz:
            case W.Wz{{br, o, +pos, ph, +last}}:
              CJD1({KV}, G, m, {XA}, h)

# Statements
# ----------

# Exported: AQ1 (lrnd's) with CW
def AQW(p: C.Pp, c: C.Ch, {KP}, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, Lw.CW(j2, Lp.pc(p), Lp.pc(p), Lp.pc(p), {KV}, G2, m2), _ => Sigma<&2, &2, {{Lp.stk(Lp.pc(p)) == False{{}} : Bool}}, _ => Sigma<&2, &2, {{p == C.place(Lp.pc(p), base) : C.Pp}}, _ => {{Bool.or(Lp.dn(p, stop), {LT('c', 'Lp.pc(p)')}) == True{{}} : Bool}}>>>>>>

# Exported: AQ1 gives AQW (j2 = False)
def AQ1W(-p: C.Pp, -c: C.Ch, {KP}, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +h: {AQ1('p', 'c')}) -> {AQW('p', 'c')}:
  match h:
    case (+G2, +h1):
      match h1:
        case (+m2, +h2):
          match h2:
            case (+ci, +h3):
              match h3:
                case (+hk, +h4):
                  match h4:
                    case (+ep, +hor):
                      (G2, (m2, (False{{}}, (ci, (hk, (ep, hor))))))

# The step from any chain: adv with fuel 1+f2 not done is adv with f2 from
# the cut chain one step on (ladvn's STEPEQ, for any chain)
def STEPG(+f2: Nat, -c: C.Ch, +lim: U32, +e: Nat, +base: U32, +stop: U32, +e1: {{C.place(c, base) == {PPT('c')} : C.Pp}}, +eb: {{{BB('c')} == False{{}} : Bool}}) -> {{{ADV('1n+f2', 'c')} == {ADV('f2', ON('c'))} : C.Pp}}:
  %Equal.sym(C.Pp, C.place(c, base), {PPT('c')}, e1) : {{C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base) == {ADV('f2', ON('c'))} : C.Pp}}
  %Equal.sym(Bool, {BB('c')}, False{{}}, eb) : {{C.adv(1n+f2, C.Av{{c, Ladvn.pq(c, base), Ladvn.pat(c), True{{}}, _}}, lim, e, stop, base) == {ADV('f2', ON('c'))} : C.Pp}}
  {{==}}

# the step taken (lrnd's ONF1, for any chain; ep is ladvn's PLG)
def ONF1G(-c: C.Ch, {KP}, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +G2: List<&2, U32>, +m2: Nat, +ci2: {CI(ON('c'), 'G2', 'm2')}, +hk2: {{Lp.stk({ON('c')}) == False{{}} : Bool}}, +hor: {{Bool.or(Lp.dn(C.place({ON('c')}, base), stop), {LT('c', ON('c'))}) == True{{}} : Bool}}, +ep: {{C.place({ON('c')}, base) == {PP(ON('c'))} : C.Pp}}) -> {AQ1(ADV('0n', ON('c')), 'c')}:
  %Equal.sym(C.Pp, C.place({ON('c')}, base), {PP(ON('c'))}, ep) : {AQ1('C.adv(0n, C.adv_go(_, stop), lim, e, stop, base)', 'c')}
  (G2, (m2, (ci2, (hk2, (Equal.sym(C.Pp, C.place({ON('c')}, base), {PP(ON('c'))}, ep), (%ep : {{Bool.or(Lp.dn(_, stop), {LT('c', ON('c'))}) == True{{}} : Bool}}; hor))))))
""")

G0 = E0
o.append(f"""
# From CJ: lons's step on the cut chain
def ONJ4({KP}, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, {DP}, +G2: List<&2, U32>, r: Ladv.ONP({', '.join([ON(G0)]*6)}, {KV}, base, stop, G2, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), m)) -> {AQ1(ADV('0n', ON(G0)), G0)}:
  match r:
    case (+onq, +hk3):
      match onq:
        case (+m2, +q1):
          match q1:
            case (+ci2, +hor):
              ONF1G({G0}, {KV}, base, stop, G, m, G2, m2, ci2, hk3, Lrnd.ORC({LT(G0, ON(G0))}, Lp.dn(C.place({ON(G0)}, base), stop), hor), Ladvn.PLG({ON(G0)}, base))

# From CJ: the cut (lwin's RB.JC) then the step
def ONJ3({KP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, +G: List<&2, U32>, +m: Nat, {DP}, +hk: {{Lp.stk({G0}) == False{{}} : Bool}}, rb: Lr.RBR({', '.join(['C.rebase(' + G0 + ', e)']*6)}, {KV}, P, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), m)) -> {AQ1(ADV('0n', ON(G0)), G0)}:
  match rb:
    case (+G2, +r0):
      match r0:
        case (+ci, +r1):
          match r1:
            case (+hP, +r2):
              match r2:
                case (+eL, +hg):
                  ONJ4({KV}, base, stop, G, m, {DA}, G2, Ladv.ONC({KV}, P, v, base, stop, hy, G2, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), m, C.rebase({G0}, e), ci, hP, eL, hg, Equal.trans(Bool, Lp.stk(C.rebase({G0}, e)), Lp.stk({G0}), False{{}}, Lm.RBK({G0}, e), hk)))

# From CJ, by whether the step is done at stop
def ONJ2({KP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, +G: List<&2, U32>, +m: Nat, {DP}, +h: {CJ(G0)}, +hk: {{Lp.stk({G0}) == False{{}} : Bool}}, +e1: {{C.place({G0}, base) == {PPT(G0)} : C.Pp}}, b: Bool, +eb: {{{BB(G0)} == b : Bool}}) -> {AQW(ADV('1n', G0), G0)}:
  match b:
    case True{{}}:
      %Equal.sym(C.Pp, C.place({G0}, base), {PPT(G0)}, e1) : {AQW('C.adv(1n, C.adv_go(_, stop), lim, e, stop, base)', G0)}
      %Equal.sym(Bool, {BB(G0)}, True{{}}, eb) : {AQW('C.adv(1n, C.Av{' + G0 + ', Ladvn.pq(' + G0 + ', base), Ladvn.pat(' + G0 + '), True{}, _}, lim, e, stop, base)', G0)}
      (G, (m, (True{{}}, (h, (hk, (Equal.sym(C.Pp, C.place({G0}, base), {PPT(G0)}, e1), (%Equal.sym(Bool, {BB(G0)}, True{{}}, eb) : {{Bool.or(_, {LT(G0, G0, G2='G', m2='m')}) == True{{}} : Bool}}; {{==}})))))))
    case False{{}}:
      %Equal.sym(C.Pp, {ADV('1n', G0)}, {ADV('0n', ON(G0))}, STEPG(0n, {G0}, lim, e, base, stop, e1, eb)) : {AQW('_', G0)}
      AQ1W({ADV('0n', ON(G0))}, {G0}, {KV}, base, stop, G, m, ONJ3({KV}, P, v, base, stop, hy, G, m, {DA}, hk, Lw.RB.JC({KV}, P, Lp.HY.cf({HV}, hy), G, m, On.zbr(x, {VW}), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, eofr, em, Lp.ocd(l), Lr.pa(p), Rr.RGo{{}}, Arr.AR.toArr(y), h)))

# From CJ as data
def ONJ1(+cj: Cj, {KP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, +G: List<&2, U32>, +m: Nat, +h: {CJ(f'chj(cj, {VW})')}, +hk: {{Lp.stk(chj(cj, {VW})) == False{{}} : Bool}}) -> {AQW(ADV('1n', f'chj(cj, {VW})'), f'chj(cj, {VW})')}:
  match cj:
    case Cj{{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}}:
      ONJ2({KV}, P, v, base, stop, hy, G, m, {DA}, h, hk, Ladvn.PLG({G0}, base), {BB(G0)}, {{==}})

# From CJ
def ONJ(-c: C.Ch, {KP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, +G: List<&2, U32>, +m: Nat, +h: {CJ('c')}, +hk: {{Lp.stk(c) == False{{}} : Bool}}, r: Sigma<&2, &2, Cj, cj => {{c == chj(cj, {VW}) : C.Ch}}>) -> {AQW(ADV('1n', 'c'), 'c')}:
  match r:
    case (+cj, +ec):
      %Equal.sym(C.Ch, c, chj(cj, {VW}), ec) : {AQW(ADV('1n', '_'), '_')}
      ONJ1(cj, {KV}, P, v, base, stop, hy, G, m, (%ec : {CJ('_')}; h), (%ec : {{Lp.stk(_) == False{{}} : Bool}}; hk))

# Exported: adv with fuel 1 (few()) from a chain with CW that is not stk
def ONEW(j: Bool, c: C.Ch, {KP}, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: {HY}, +G: List<&2, U32>, +m: Nat, +hcw: Lw.CW(j, c, c, c, {KV}, G, m), +hk: {{Lp.stk(c) == False{{}} : Bool}}) -> {AQW(ADV('1n', 'c'), 'c')}:
  match j:
    case True{{}}:
      ONJ(c, {KV}, P, v, base, stop, hy, G, m, hcw, hk, CJD(c, {KV}, G, m, hcw))
    case False{{}}:
      AQ1W({ADV('1n', 'c')}, c, {KV}, base, stop, G, m, Lrnd.ONE(c, {KV}, P, v, base, stop, hy, G, m, hcw, hk))
""")
open(sys.argv[1] if len(sys.argv) > 1 else "lcw1.bend", "w").write("".join(o))
