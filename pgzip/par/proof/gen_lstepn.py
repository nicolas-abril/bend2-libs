# Writes lstepn.bend: the chain's step before the input's end. Run from its
# directory: python3 gen_lstepn.py OUT
import re
import sys

from genlib import OUT, sigma, w, write

P = "../../proof/"
segm = open(P + "segm.bend").read()
cs1 = open(P + "chstep.bend").read()
cs2 = open(P + "chstep2.bend").read()


def block(src, name):
    return re.search(r"(?ms)^def " + re.escape(name) + r"\(.*?\n(?=\n|\Z)", src).group(0)


def args(s, i):
    """the arguments of the call whose ( is s[i], and where it ends"""
    d, j, k, out = 0, i, i + 1, []
    while True:
        c = s[j]
        if c in "([{" or (c == "<" and s[j - 1] != " " and s[j + 1] != " "):
            d += 1
        elif c in ")]}" or (c == ">" and s[j - 1] not in "=- " and s[j - 2:j] != " >"):
            d -= 1
            if d == 0:
                out.append(s[k:j].strip())
                return out, j + 1
        elif c == "," and d == 1:
            out.append(s[k:j].strip())
            k = j + 1
        j += 1


imps = {}
for f in (segm, cs1, cs2):
    for l in f.splitlines():
        m = re.match(r"import (\S+) as (\w+)", l)
        if m:
            p, a = m.groups()
            p = p.replace("../../", "../../../", 1) if p.startswith("../../") else p.replace("./", P, 1) if p.startswith("./") else p.replace("../", "../../", 1)
            imps[a] = p
imps["Sm"], imps["Cs2"], imps["Cn"] = P + "segm.bend", P + "chstep2.bend", "../chain.bend"
w("""# The chain's step (chain.bend's stepj) at any view, the input's end or
# not: proof/chstep2's CST without its end, for par/chain.bend's copies. A
# member's data that runs short of input leaves the reader short (RIn), its
# invariant kept (the next view makes it go on: lview). And the output
# window never shrinks in a step (rpos). Written by gen_lstepn.py from
# proof/'s segm, chstep and chstep2.
import Base""" + "".join(f"\nimport {p} as {a}" for a, p in imps.items()))

# mem_new when the input ran short
t = block(segm, "MNKF")
t = t.replace("def MNKF(", "def MNKI(").replace("+k: Ws.Sk, ", "").replace("{kok(k, s2) == True{} : Bool}", "{eof == False{} : Bool}")
t = re.sub(r"\bk\b(?!n)", "Ws.KI{}", t)
t = re.sub(r"\+e5 = PH\(.*", "+e5 = PHI(s2, d, rs, n, e, os2, pos2, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)), h)", t)
w("""# the run short of input: mem_ph leaves the reader short
def PHI(+s2: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os2: List<&2, U32>, +pos2: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +seen: U32, +h: {eof == False{} : Bool}) -> {Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(s2), crc, cnt, total, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, crc, cnt, total, eof, seen) : Rr.Rd}:
  %Equal.sym(Bool, eof, False{}, h) : {Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(s2), crc, cnt, total, _, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, crc, cnt, total, _, seen) : Rr.Rd}
  {==}
""")
w(t)

# the window's position
w("""# Exported: the bytes in a reader's output window
def rpos(r: Rr.Rd) -> U32:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match zz:
        case W.Wz{br, o, +pos, ph, last}:
          pos
""")
w("""def ME.P(br: D.Br, -o: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> {rpos(C.alive(Rr.mem_end(br, o, pos, crc, cnt, total, eof))) == pos : U32}:
  match br:
    case D.Br{a, +bp, +n, +buf, +bc}:
      {==}

# the stream's end, or W.bad's stop (not last: bad data)
def MF.P(+last: Bool, br: D.Br, -o: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +seen: U32) -> {rpos(C.alive(Rr.mem_fin(last, br, o, pos, crc, cnt, total, eof, seen))) == pos : U32}:
  match last:
    case True{}:
      ME.P(br, o, pos, crc, cnt, total, eof)
    case False{}:
      {==}

def PIE(eof: Bool, -q: W.Ph, -br: D.Br, -o: Array<U32>, +pos: U32, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +seen: U32) -> {rpos(C.alive(Rr.mem_ph(W.PIn{q}, br, o, pos, last, crc, cnt, total, eof, seen))) == pos : U32}:
  match eof:
    case True{}:
      {==}
    case False{}:
      {==}

def MP.P(+eof: Bool, ph: W.Ph, br: D.Br, -o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +seen: U32) -> {rpos(C.alive(Rr.mem_ph(ph, br, o, pos, last, crc, cnt, total, eof, seen))) == pos : U32}:
  match ph:
    case W.PFull{q}:
      {==}
    case W.PIn{q}:
      PIE(eof, q, br, o, pos, last, crc, cnt, total, seen)
    case W.PEnd{}:
      MF.P(last, br, o, pos, crc, cnt, total, eof, seen)
    case W.PHead{}:
      {==}
    case W.PHuf{hs}:
      {==}
    case W.PSto{left}:
      {==}

def MC.P(r: Array<U32> & U32, br: D.Br, ph: W.Ph, +pos: U32, +last: Bool, +cnt: U32, +total: U32, +eof: Bool, +seen: U32) -> {rpos(C.alive(Rr.mem_crc(r, br, ph, pos, last, cnt, total, eof, seen))) == pos : U32}:
  match r:
    case (o, +crc):
      MP.P(eof, ph, br, o, pos, last, crc, cnt, total, seen)

# a member's data: the window's new end
def AN.P(br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +seen: U32) -> {rpos(C.alive(Rr.mem_new(W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, eof, seen))) == pos : U32}:
  MC.P(Crc32.fast(o, from, (pos - from : U32), crc), br, ph, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), eof, Rr.mem_seen(seen, (pos - from : U32)))
""")

# the other places
for name in "TC TR TS TZ TA HC HS HO HF HM HA SO SA SC SE ST SH SN".split():
    t = block(cs2, name)
    i = t.index("(")
    ps, j = args(t, i)
    ps = [p for p in ps if not re.match(r"\+(KM|d|z|I|N|n|eof|e|lim|Q|G|out|stop|m): ", p) and not p.startswith("h: ")]
    f = re.search(r"-> CSR\(KM, ", t)
    cs, _ = args(t, t.index("(", f.start()))
    body = t[t.index("\n", f.start()) + 1:]
    o = ""
    k = 0
    for m in re.finditer(r"(?<![\w.])([A-Z][A-Z])\(KM, ", body):
        if m.start() < k:
            continue
        a, e = args(body, m.end(1))
        o += body[k:m.start()]
        o += "{==}" if m.group(1) in ("LGO", "LST") else m.group(1) + ".P(" + ", ".join(a[14:-1]) + ")"
        k = e
    body = o + body[k:]
    body = re.sub(r"(LGO|LST)\(.*", "{==}", body)
    body = body.replace("RIG(", "Cs2.RIG(")
    w(f"def {name}.P({', '.join(ps).replace('isg(', 'Cs2.isg(')}) -> {{rpos({cs[1]}) == " + ("wp(zz)" if name in ("ST", "SH", "SN") else "pos") + " : U32}:\n" + body)

PRM = "d, z, I, N, n, eof, e, lim, Q, G, out, stop, m"
# the member's floor: the run's from, and after it (the invariant re-floored)
FL = "Rr.mem_floor(from, seen)"
FL2 = "Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - from : U32)))"
IA = "8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2"
INVRE = f"Mf.INV.re({FL}, {FL2}, {IA}, inv2, Mf.RUNM(Ws.smod(s2), os2, from, pos2, seen, Q, hQ, hat2, Sm.HPP(os, Y, os2, pos2, total, from, hfr, hat2, eY), Mf.INV.m({FL}, {IA}, inv2)))"
w("""# Exported: what a step gives: CSR, and the window no shorter than before
def CSX(+KM: R4.Km, r: Rr.Rd, r2: Rr.Rd, r3: Rr.Rd, r4: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, +from: U32) -> Data:
  Sigma<&2, &2, Cs2.CSR(KM, r, r2, r3, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), _ => {Nat.is_lt(U32.to_nat(rpos(r4)), U32.to_nat(from)) == False{} : Bool}>

def CSXT(+KM: R4.Km, -a: Rr.Rd, -b: Rr.Rd, +eab: {a == b : Rr.Rd}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, +from: U32, h: CSX(KM, a, a, a, a, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from)) -> CSX(KM, b, b, b, b, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from):
  %eab : CSX(KM, _, _, _, _, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from)
  h

def EOF0(+eof: Bool, +N: Nat, +P: Nat, +h: {We.kin(eof, N, P) == True{} : Bool}) -> {eof == False{} : Bool}:
  match eof:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# the new window's end is past the old one's
def YGE(Y: List<&2, U32>, +os: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(os), 1n+Pk.lenn(Lk.lapp(Y, os))) == True{} : Bool}:
  match Y:
    case Nil{}:
      Nt.le.refl(Pk.lenn(os))
    case Con{+y, +Yt}:
      Nt.lt.succ(Pk.lenn(os), 1n+Pk.lenn(Lk.lapp(Yt, os)), YGE(Yt, os))
""")

# STJ without the input's end
j2 = block(cs1, "STJ2")
hd, body = j2[: j2.index("Sm.SMR(KM,")], j2
SEG = "C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen)"
MEM = lambda k: "Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, " + k + "), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)"
MEMX = "C.alive(Rr.mem_new(w, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen))"
TM = "Gb.TM(pad, List.drop(&2, U32, z, B), z)"
F = "St.onto(o, St.onto(done, []))"
MRS = "Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - from : U32))}, eof, Rr.RIn{}}"
SGS = "SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen))"
hd = re.sub(r"\+hf: \{eof == True\{\} : Bool\}, ", "", hd)
# SMNE takes the end as a parameter it does not use: SMN itself
jl = block(cs1, "SMNE")
jl = re.sub(r"\+hf: \{eof == True\{\} : Bool\}, ", "", jl).replace("def SMNE", "def SMNX")
w("# chstep's SMNE with no end\n" + re.sub(r"(?<![\w.])C\.", "Cold.", jl))
csr = lambda r, c="Cs2.CSR": f"{c}(KM, {r}, {r}, {r}, {PRM})"
csx = lambda r: f"CSX(KM, {r}, {r}, {r}, {r}, {PRM}, from)"
h2 = hd.replace("def STJ2", "def NKI").replace("+k2: Ws.Sk, ", "").replace("k2", "Ws.KI{}")
h2 = re.sub(r"\+e2: \{SG\.seg.*? : W\.Wz\}, ", "", h2).rstrip()
w(f"""# the input short: the reader short, its invariant kept
{h2} {csr("C.alive(" + MEM("Ws.KI{}") + ")")}:
  match env:
    case (+hd, +q0):
      match q0:
        case (+h2, +q1):
          match q1:
            case (+hn, +q2):
              match q2:
                case (+hzI, +q3):
                  match q3:
                    case (+hE, +q4):
                      match q4:
                        case (+hEd, +q5):
                          match q5:
                            case (+he, +q6):
                              match q6:
                                case (+h2e, +q7):
                                  match q7:
                                    case (+hlim, +q8):
                                      match q8:
                                        case (+hQ, +q9):
                                          NKI2(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, he, h2e, hlim, hQ, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, inv2, hfn, hO2, Y, eY, Ga.IAT({FL}, z, I, N, eof, {TM}, Q, {F}, G, os2, pos2, s2, inv2), EOF0(eof, N, Hb.rP(Ws.srd(s2)), hfn))
""")
h3 = h2.replace("def NKI", "def NKI2")
h3 = re.sub(r"\+env: As2\.ENV\(8n, \{==\}, z, I, N, n, d, eof, e, lim, Q\), ", "+he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, ", h3)
h3 = re.sub(r"\) -> *$", ", +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hef: {eof == False{} : Bool}) ->", h3)
w(f"""{h3} {csr("C.alive(" + MEM("Ws.KI{}") + ")")}:
  +eL = Equal.trans(List<&2, U32>, os2, Lk.lapp(Y, os), Lk.rev_onto(Lk.rev_onto(Y, []), os), eY, Equal.sym(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(Y, []), os), Lk.lapp(Y, os), Wi.RR(Y, [], os)))
  NKI3(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, he, h2e, hlim, hQ, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, inv2, hfn, hO2, Y, eY, hat2, hef, MNKI(seen, d, Wp.win(z, I, N), n, eof, e, lim, he, h2e, hlim, os, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, hfr, os2, pos2, s2, Y, hat2, hef, hO2, eY, eL, Ga.FIT([], [], os, Y, os2, pos2, total, from, hfr, eL, hat2)))
""")
h4 = h3.replace("def NKI2", "def NKI3")
h4 = re.sub(r"\) ->$", ", mn: Sigma<&2, &2, {" + MEM("Ws.KI{}") + " == Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))) : Rr.Rd}, _ => {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}>) ->", h4)
w(f"""{h4} {csr("C.alive(" + MEM("Ws.KI{}") + ")")}:
  match mn:
    case (+e1, +hk):
      CSRT(KM, C.alive({MRS}), C.alive({MEM("Ws.KI{}")}), Equal.cong(Rr.Rd, Rr.Rd, x => C.alive(x), {MRS}, {MEM("Ws.KI{}")}, Equal.sym(Rr.Rd, {MEM("Ws.KI{}")}, {MRS}, e1)), {PRM},
        (m, (({{==}}, (R4.SKI(eof, N, Ws.srd(s2), R4.IRI({FL}, 8n, z, I, N, eof, {TM}, Q, {F}, G, os2, pos2, s2, inv2), hfn), (os2, (pos2, (s2, (done, (List.append(&2, U32, D, Lk.rev_onto(Y, [])), (o, (tl, (o2, (pad, (B, (Ws.KI{{}}, ({{==}}, ({{==}}, ({{==}}, ((hat2, (hO2, R7.INV.K({FL}, 8n, z, I, N, eof, {TM}, Q, {F}, G, os2, pos2, s2, inv2))), ({INVRE}, (hpd, (hT, (hBz, (hIB, (htl, (hob, (Gx.MD(os, G, D, St.onto(done, []), hD, Y, os2, eY), (Gd.MC.crc(D, Y), (Gd.MC.cnt(D, Y, (pos2 - from : U32), hk), (hout, (gz, hm))))))))))))))))))))))))))))), ({{==}}, {{==}}))))
""")
w(f"""def CSRT(+KM: R4.Km, -a: Rr.Rd, -b: Rr.Rd, +eab: {{a == b : Rr.Rd}}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, h: {csr("a")}) -> {csr("b")}:
  %eab : {csr("_")}
  h
""")
smn = lambda k: f"CSRT(KM, Cold.alive({MEM(k)}), C.alive({MEM(k)}), ALQ({MEM(k)}), {PRM}, Cs2.MG(KM, {PRM}, Cold.alive({MEM(k)}), SMNX(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, {k}, inv2, HK, HG, hO2, Y, eY)))"
hk_ = hd.replace("def STJ2", "def NK")
hk_ = re.sub(r"\+e2: \{SG\.seg.*? : W\.Wz\}, ", "", hk_)
hk_ = re.sub(r"(.*?)\+k2: Ws\.Sk, ", r"\1", hk_).replace("def NK(", "def NK(k2: Ws.Sk, ")
w("""# the old chain's alive is the new one's
def ALQ(r: Rr.Rd) -> {Cold.alive(r) == C.alive(r) : Rr.Rd}:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match st:
""" + "".join(f"        case Rr.{k}{{}}:\n          {{==}}\n" for k in "RGo RFull RIn RDone RBadCrc RBadSize RBadData".split()))
w(f"""# by the run's stop
{hk_.rstrip()} {csr("C.alive(" + MEM("k2") + ")")}:
  match k2:
    case Ws.KL{{}}:
      {smn("Ws.KL{}").replace("HK", "hfn").replace("HG", "{==}")}
    case Ws.KF{{}}:
      {smn("Ws.KF{}").replace("HK", "{==}").replace("HG", "hfn")}
    case Ws.KI{{}}:
      NKI(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, inv2, hfn, hO2, Y, eY)
""")
n2 = hd.replace("def STJ2", "def STN2")
w(f"""# the run's outcome taken apart
{n2.rstrip()} {csx(SEG)}:
  +hat2 = Ga.IAT({FL}, z, I, N, eof, {TM}, Q, {F}, G, os2, pos2, s2, inv2)
  +ep = AN.P(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.wrap(k2, Ws.sph(s2)), Ws.slast(s2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)
  CSXT(KM, C.alive({MEM("k2")}), {SEG}, Equal.cong(W.Wz, Rr.Rd, w => {MEMX}, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), {SGS}, Equal.sym(W.Wz, {SGS}, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), e2)), {PRM}, from,
    (NK(k2, seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, inv2, hfn, hO2, Y, eY), WGE(rpos(C.alive({MEM("k2")})), pos2, from, os, Y, os2, eY, ep, hat2, hfr)))
""")
w("""def WGE(+r: U32, +pos2: U32, +from: U32, +os: List<&2, U32>, +Y: List<&2, U32>, +os2: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +ep: {r == pos2 : U32}, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}) -> {Nat.is_lt(U32.to_nat(r), U32.to_nat(from)) == False{} : Bool}:
  %Equal.sym(U32, r, pos2, ep) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(from)) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(pos2), Pk.lenn(os2), hat2) : {Nat.is_lt(_, U32.to_nat(from)) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(from), Pk.lenn(os), hfr) : {Nat.is_lt(Pk.lenn(os2), _) == False{} : Bool}
  %Equal.sym(List<&2, U32>, os2, Lk.lapp(Y, os), eY) : {Nat.is_lt(Pk.lenn(_), Pk.lenn(os)) == False{} : Bool}
  Nt.le.nlt(Pk.lenn(os), Pk.lenn(Lk.lapp(Y, os)), YGE(Y, os))
""")


def smr_to(t, f):
    """every Sm.SMR(...) replaced by f of its reader"""
    o, k = "", 0
    for m in re.finditer(r"Sm\.SMR\(", t):
        a, e = args(t, m.end() - 1)
        o += t[k:m.start()] + f(a[1])
        k = e
    return o + t[k:]


for name, new in (("STJ1", "STN1"), ("STJ", "STN")):
    t = block(cs1, name)
    t = re.sub(r"\+hf: \{eof == True\{\} : Bool\}, ", "", t)
    t = smr_to(t, csx).replace(f"def {name}(", f"def {new}(")
    t = t.replace("STJ2(", "STN2(").replace("STJ1(", "STN1(").replace("env, hf,", "env,").replace("SEGA(", "Cs.SEGA(")
    if name == "STJ":
        i = t.index("Sm.SMRT(")
        a, k = args(t, i + 7)
        lhs = a[2]
        pad = t[t.rindex("\n", 0, i) + 1:i]
        t = t[:i] + f"%Equal.sym(U32, from, pos, efr) : CSX(KM, {lhs}, {lhs}, {lhs}, {lhs}, {PRM}, _)\n{pad}CSXT(" + ", ".join(a[:16] + a[17:18] + ["pos", a[18]]) + ")" + t[k:]
    w(t)


w("""# the window's end is the bytes CRC'd (the invariant's from)
def wp(zz: W.Wz) -> U32:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      pos
""")
LIST = {"RT": "crc, cnt, from", "RH": "from, first", "RS": "from, flg, hp, crc, cnt"}
EXTRA = {"RT": "+crc: U32, +cnt: U32", "RH": "+first: Bool", "RS": "+flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32"}
WIN = "+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat"
AB = lambda p, os, pos: f"Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), {p}, n, Arr.AR.toArr(Pk.packr(e, {os})), {pos})"
w(f"""# the reader between members, from its invariant
def ABD(-zz: W.Wz, +from: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> Data:
  Sigma<&2, &2, U32, p => Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos => Sigma<&2, &2, {{zz == {AB("p", "os", "pos")} : W.Wz}}, _ => {{from == pos : U32}}>>>>
""")
for nm in LIST:
    ls, pad, cur, v_ = [], "  ", "h", {}
    for i, (b, ty) in enumerate(sigma(nm)):
        v = b or f"h{i}"
        ls += [f"{pad}match {cur}:", f"{pad}  case (+{v}, +q{i}):"]
        pad, cur = pad + "    ", f"q{i}"
        if "zz ==" in ty:
            ez = v
        if "from == pos" in ty:
            ls.append(f"{pad}(p, (os, (pos, ({ez}, {v}))))")
            break
    w(f"def FP.{nm}(+K: R4.Km, -zz: W.Wz, +from: U32, {EXTRA[nm]}, {WIN}, h: R4.{nm}(K, zz, {LIST[nm]}, d, z, I, N, n, e, lim, Q, G, out, m)) -> ABD(zz, from, d, z, I, N, n, e):\n" + "\n".join(ls) + "\n")

w("""def NSH(+r: U32, +p: U32, +from: U32, +e1: {r == p : U32}, +e2: {from == p : U32}) -> {Nat.is_lt(U32.to_nat(r), U32.to_nat(from)) == False{} : Bool}:
  %Equal.sym(U32, r, from, Equal.trans(U32, r, p, from, e1, Equal.sym(U32, from, p, e2))) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(from)) == False{} : Bool}
  Nt.le.nlt(U32.to_nat(from), U32.to_nat(from), Nt.le.refl(U32.to_nat(from)))
""")
for f, fn, ex in (("ST", "Rr.st_trl(@, crc, cnt, total, eof)", "+crc: U32, +cnt: U32, +total: U32, +eof: Bool"), ("SH0", "Rr.st_hdr(@, total, eof, Rr.AHdr{}, Rr.RDone{})", "+total: U32, +eof: Bool"), ("SH1", "Rr.st_hdr(@, total, eof, Rr.AFirst{}, Rr.RBadData{})", "+total: U32, +eof: Bool"), ("SN", "Rr.st_scan(@, flg, hp, crc, cnt, total, eof)", "+flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool")):
    tl = re.sub(r"\+?(\w+): [^,]*", r"\1", ex)
    tl += {"SH0": ", Rr.AHdr{}, Rr.RDone{}, {==}", "SH1": ", Rr.AFirst{}, Rr.RBadData{}, {==}"}.get(f, "")
    f_ = lambda x: fn.replace("@", x)
    w(f"""def {f}.L(-zz: W.Wz, +from: U32, {ex}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, h: ABD(zz, from, d, z, I, N, n, e)) -> {{Nat.is_lt(U32.to_nat(rpos({f_("zz")})), U32.to_nat(from)) == False{{}} : Bool}}:
  match h:
    case (+p, +q0):
      match q0:
        case (+os, +q1):
          match q1:
            case (+pos, +q2):
              match q2:
                case (+ez, +ef):
                  %Equal.sym(W.Wz, zz, {AB("p", "os", "pos")}, ez) : {{Nat.is_lt(U32.to_nat(rpos({f_("_")})), U32.to_nat(from)) == False{{}} : Bool}}
                  NSH(rpos({f_(AB("p", "os", "pos"))}), pos, from, {f[:2]}.P({AB("p", "os", "pos")}, {tl}), ef)
""")
# CST
t = block(cs2, "CST")
t = t.replace("def CST(", "def CSN(").replace("+hf: {eof == True{} : Bool}, ", "").replace("env, hf,", "env,")
i = t.index("CSR(KM, ")
a, k = args(t, i + 3)
t = t[:i] + csx(a[1]) + t[k:]
t = t.replace("m, h: R4.RA(KM, at", "m, h: R4.RA(KM, at")
L = t.split("\n")
o = []
for i, l in enumerate(L):
    m = re.match(r"      (MG|ST|SH|SN)\(", l)
    if not m:
        o.append(l)
        continue
    f = m.group(1)
    if f == "MG":
        a, _ = args(l, 8)
        o.append("      " + a[15].replace("Cs.STJ", "STN"))
        continue
    a, _ = args(l, 8)
    at = re.search(r"case (.*):", L[i - 1]).group(1).replace("+", "")
    nm, ex = {"ST": ("RT", "crc, cnt"), "SH": ("RH", "True{}" if "AFirst" in at else "False{}"), "SN": ("RS", "flg, hp, crc, cnt")}[f]
    o.append("      (Cs2." + l.strip().replace("STE(", "STEN(") + f", {f + ('' if f != 'SH' else '1' if 'AFirst' in at else '0')}.L(zz, from, " + ", ".join(a[15:17] if f == "SH" else a[15:-1]) + f", d, z, I, N, n, e, FP.{nm}(KM, zz, from, {ex}, d, z, I, N, n, e, lim, Q, G, out, m, h)))")
t = "\n".join(o).replace(", at: Rr.At, h: R4.RA", ", at: Rr.At, +h: R4.RA").replace("def CSN(", "def CSN(")
w(re.sub(r"\+hf: \{eof == True\{\} : Bool\}, ", "", block(cs2, "STE")).replace("def STE(", "def STEN("))
w("# Exported: a live step at any view\n" + t)
for i, t in enumerate(OUT):
    OUT[i] = re.sub(r"(?<![\w.])C\.", "Cn.", t).replace("Cold.", "C.")
# the gzip-frame lemmas not given a floor above: the run's
sys.path.insert(0, "../../../deflate/proof")
import mbparam  # noqa: E402
write(sys.argv[1], lambda t, p: mbparam.consumer(t, p, FL))
