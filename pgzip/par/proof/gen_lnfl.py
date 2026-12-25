#!/usr/bin/env python3
# Writes pgzip/par/proof/lnfl.bend (no chain's step leaves it at RFull):
#   python3 pgzip/par/proof/gen_lnfl.py pgzip/par/proof/lnfl.bend
import sys

o = []
w = o.append
STS = ["RGo", "RFull", "RIn", "RDone", "RBadCrc", "RBadSize", "RBadData"]

CTX = "+em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32"
CTXL = "+em: U32, oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32"
CV = "em, oc, lim, e, stop, base"
def K(f, X):
    return "{nfc(Lp.pc(C.adv(%s, C.adv_go(%s, stop), lim, e, stop, base))) == True{} : Bool}" % (f, X)
def K0(rd):
    return K("0n", "C.place(C.Ch{%s, em, oc}, base)" % rd)
def leaf(rd, h="{==}"):
    return "NPRD0(%s, %s, %s)" % (rd, CV, h)

w("""# No step of the chain leaves it at RFull (PAR-PLAN.md 10): the chain's
# reader stops for room only inside a step (chain.bend's alive makes it live
# again), so a round never ends at RFull, where the next view's swap could
# not say where its bits are. Written by gen_lnfl.py.
# NFA: one adv step from a chain not at RFull is not at RFull. NFS: swap
# keeps it.
import Base
import ../../../byte-words/words.bend as Words
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/head.bend as Gzh
import ../../../proof-kit/nat.bend as Nt
import ../../seg.bend as SG
import ../chain.bend as C
import ./lplace.bend as Lp

def nf(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RFull{}:
      False{}
    case r:
      True{}

def nfr(rd: Rr.Rd) -> Bool:
  match rd:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
      nf(st)

# Exported: the chain's reader is not at RFull
def nfc(c: C.Ch) -> Bool:
  match c:
    case C.Ch{rd, +em, oc}:
      nfr(rd)

def sn(s: Rr.Rs & Bool) -> Bool:
  match s:
    case (st, +go):
      nf(st)

def RIN(+eof: Bool) -> {nf(Rr.rin(eof)) == True{} : Bool}:
  match eof:
    case True{}:
      {==}
    case False{}:
      {==}

# The place after no step
# -----------------------
""")
def np(k, ctx):
    f = "%dn" % k
    w("def NP3.K%d(s: Rr.Rs & Bool, a: Rr.At, p: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, %s, +h: {sn(s) == True{} : Bool}) -> %s:" % (k, ctx, K(f, "C.pp3(s, a, p, br, o, pos, last, crc, cnt, total, from, eof, em, oc, base)")))
    w("  match s:")
    w("    case (st, +go):")
    w("      match p:")
    w("        case (ph, +hd):")
    w("          match br:")
    w("            case D.Br{i, +bp, n, buf, +bc}:")
    if k == 0:
        w("              h")
    else:
        w("              NFG(C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{i, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, a, eof, st}, em, oc}, (((bp + base) << 3n) - bc : U32), hd && Bool.not(last), go}, lim, e, stop, base, h)")
    w("")
    w("def NP2.K%d(a: Rr.At & Bool, s: Rr.Rs & Bool, ph: W.Ph, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, %s, +h: {sn(s) == True{} : Bool}) -> %s:" % (k, ctx, K(f, "C.pp2(a, s, ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, base)")))
    w("  match a:")
    w("    case (at, +m):")
    w("      NP3.K%d(s, at, C.in_mem(m, ph), br, o, pos, last, crc, cnt, total, from, eof, %s, h)" % (k, CV))
    w("")

np(0, CTX)
RDL = lambda s: "Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, Rr.%s{}}" % s
w("def NPRD0(rd: Rr.Rd, %s, +h: {nfr(rd) == True{} : Bool}) -> %s:" % (CTX, K0("rd")))
w("  match rd:")
w("    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:")
w("      match zz:")
w("        case W.Wz{br, o, +pos, ph, +last}:")
w("          match st:")
for s in STS:
    w("            case Rr.%s{}:" % s)
    if s == "RFull":
        w("              Nt.clash.ft(%s, h)" % K0(RDL(s)))
    else:
        w("              NP2.K0(C.is_mem(at), C.live(Rr.%s{}), ph, br, o, pos, last, crc, cnt, total, from, eof, %s, {==})" % (s, CV))
w("")

w("""# The steps
# ---------

def NPA(r: Rr.Rd, %(CTX)s) -> %(KA)s:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
      match st:""" % dict(CTX=CTX, KA=K0("C.alive(r)")))
for s in STS:
    w("        case Rr.%s{}:" % s)
    if s == "RFull":
        w("          " + leaf("Rr.Rd{W.resume(zz), crc, cnt, total, from, at, eof, Rr.RGo{}}"))
    else:
        w("          " + leaf("Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.%s{}}" % s))
w("")

def lem(name, params, X, body):
    w("def %s(%s, %s) -> %s:" % (name, params, CTX, K0(X)))
    for l in body:
        w("  " + l)
    w("")

lem("NPSM", "z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +sj: U32, +seen: U32", "C.seg_mem(z, crc, cnt, total, from, lim, eof, sj, seen)",
    ["match z:", "  case W.Wz{br, out, +pos, ph, last}:", "    match br:", "      case D.Br{a, +bp, +n, buf, +bc}:",
     "        NPA(Rr.mem_new(SG.seg(Rr.fuel(n, lim), W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, ph, last}, lim, eof, sj, Rr.mem_floor(from, seen)), crc, cnt, total, from, eof, seen), %s)" % CV])

AB = lambda p: "Rr.at_byte(a, %s, n, out, pos)" % p
# trailer
lem("TRCO", "ok: Bool, a: Array<U32>, out: Array<U32>, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool", "Rr.tr_crc_ok(ok, a, out, x, pos, n, total, eof)",
    ["match ok:", "  case True{}:", "    " + leaf("Rr.Rd{%s, 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}}" % AB("(x + 8 : U32)")),
     "  case False{}:", "    " + leaf("Rr.Rd{%s, 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadCrc{}}" % AB("x"))])
lem("TRC", "r: Array<U32> & U32, out: Array<U32>, +crc: U32, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool", "Rr.tr_crc(r, out, crc, x, pos, n, total, eof)",
    ["match r:", "  case (a, +c):", "    TRCO(U32.is_eq(c, crc), a, out, x, pos, n, total, eof, %s)" % CV])
lem("TRSO", "ok: Bool, a: Array<U32>, out: Array<U32>, +crc: U32, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool", "Rr.tr_size_ok(ok, a, out, crc, x, pos, n, total, eof)",
    ["match ok:", "  case True{}:", "    TRC(Words.le32_at(a, x), out, crc, x, pos, n, total, eof, %s)" % CV,
     "  case False{}:", "    " + leaf("Rr.Rd{%s, 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadSize{}}" % AB("x"))])
lem("TRSZ", "r: Array<U32> & U32, out: Array<U32>, +crc: U32, +cnt: U32, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool", "Rr.tr_size(r, out, crc, cnt, x, pos, n, total, eof)",
    ["match r:", "  case (a, +s):", "    TRSO(U32.is_eq(s, cnt), a, out, crc, x, pos, n, total, eof, %s)" % CV])
lem("TRA", "ok: Bool, a: Array<U32>, out: Array<U32>, +crc: U32, +cnt: U32, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool", "Rr.tr_at(ok, a, out, crc, cnt, x, pos, n, total, eof)",
    ["match ok:", "  case True{}:", "    TRSZ(Words.le32_at(a, (x + 4 : U32)), out, crc, cnt, x, pos, n, total, eof, %s)" % CV,
     "  case False{}:", "    " + leaf("Rr.Rd{%s, crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RIn{}}" % AB("x"))])
lem("STL", "z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +eof: Bool", "Rr.st_trl(z, crc, cnt, total, eof)",
    ["match z:", "  case W.Wz{br, out, +pos, ph, last}:", "    match br:", "      case D.Br{a, +bp, +n, buf, +bc}:",
     "        TRA(eof || U32.is_le((bp + 8 : U32), n) && U32.is_le(bp, (bp + 8 : U32)), a, out, crc, cnt, bp, pos, n, total, eof, %s)" % CV])
# header
lem("HDHC", "r: Array<U32> & Bool, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At", "Rr.hd_hc(r, out, p, q, pos, n, total, eof, at)",
    ["match r:", "  case (a, ok):", "    match ok:", "      case True{}:", "        " + leaf("Rr.Rd{W.Wz{D.Br{a, q, n, 0, 0}, out, pos, W.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}}"),
     "      case False{}:", "        " + leaf("Rr.Rd{%s, 0, 0, total, pos, at, eof, Rr.RBadData{}}" % AB("p"))])
lem("HDS", "r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool", "Rr.hd_scan(r, out, p, pos, n, total, eof)",
    ["match r:", "  case (a, +flg):", "    " + leaf("Rr.Rd{%s, 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, eof, Rr.RGo{}}" % AB("p"))])
lem("HDOK", "ok: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At", "Rr.hd_ok(ok, a, out, p, q, pos, n, total, eof, at)",
    ["match ok:", "  case True{}:", "    HDHC(Gzh.hcrc_at(a, p, q), out, p, q, pos, n, total, eof, at, %s)" % CV,
     "  case False{}:", "    HDS(Words.byte_at(a, (p + 3 : U32)), out, p, pos, n, total, eof, %s)" % CV])
lem("HDF", "r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At", "Rr.hd_fits(r, out, p, pos, n, total, eof, at)",
    ["match r:", "  case (a, +q):", "    HDOK(eof || U32.is_le((q + 1024 : U32), n) && U32.is_le(p, q), a, out, p, q, pos, n, total, eof, at, %s)" % CV])
lem("HDM", "r: Array<U32> & Bool, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At", "Rr.hd_magic(r, out, p, pos, n, total, eof, at)",
    ["match r:", "  case (a, ok):", "    match ok:", "      case True{}:", "        HDF(Gzh.gz_body_at(a, p, n), out, p, pos, n, total, eof, at, %s)" % CV,
     "      case False{}:", "        " + leaf("Rr.Rd{%s, 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RBadData{}}" % AB("p"))])
lem("HDA", "end: Bool, room: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, ok: Rr.Rs, +hok: {nf(ok) == True{} : Bool}", "Rr.hd_at(end, room, a, out, p, pos, n, total, eof, at, ok)",
    ["match end:", "  case True{}:", "    " + leaf("Rr.Rd{%s, 0, 0, total, pos, at, eof, ok}" % AB("p"), "hok"),
     "  case False{}:", "    match room:", "      case True{}:", "        HDM(Gzh.magic_at(a, p), out, p, pos, n, total, eof, at, %s)" % CV,
     "      case False{}:", "        " + leaf("Rr.Rd{%s, 0, 0, total, pos, at, eof, Rr.RIn{}}" % AB("p"))])
lem("STH", "z: W.Wz, +total: U32, +eof: Bool, at: Rr.At, ok: Rr.Rs, +hok: {nf(ok) == True{} : Bool}", "Rr.st_hdr(z, total, eof, at, ok)",
    ["match z:", "  case W.Wz{br, out, +pos, ph, last}:", "    match br:", "      case D.Br{a, +bp, +n, buf, +bc}:",
     "        HDA(eof && U32.is_eq(bp, n), eof || U32.is_le((bp + 4 : U32), n) && U32.is_le(bp, (bp + 4 : U32)), a, out, bp, pos, n, total, eof, at, ok, hok, %s)" % CV])
# scan
lem("SCO", "ok: Bool, a: Array<U32>, out: Array<U32>, +q: U32, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool", "Rr.sc_ok(ok, a, out, q, pos, n, flg, total, eof)",
    ["match ok:", "  case True{}:", "    " + leaf("Rr.Rd{W.Wz{D.Br{a, q, n, 0, 0}, out, pos, W.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}}"),
     "  case False{}:", "    " + leaf("Rr.Rd{%s, 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, eof, Rr.RIn{}}" % AB("q"))])
lem("SCA", "open: Bool, good: Bool, a: Array<U32>, out: Array<U32>, +q: U32, +pos: U32, +n: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +bad: U32, +total: U32, +eof: Bool", "Rr.sc_at(open, good, a, out, q, pos, n, flg, hp, crc, bad, total, eof)",
    ["match open:", "  case False{}:", "    match good:", "      case True{}:",
     "        SCO(eof || U32.is_le((q + 1024 : U32), n) && U32.is_le(q, (q + 1024 : U32)), a, out, q, pos, n, flg, total, eof, %s)" % CV,
     "      case False{}:", "        " + leaf("Rr.Rd{%s, 0, 0, total, pos, Rr.AScan{flg, hp}, eof, Rr.RBadData{}}" % AB("q")),
     "  case True{}:", "    " + leaf("Rr.Rd{%s, crc, bad, total, pos, Rr.AScan{flg, hp}, eof, Rr.rin(eof)}" % AB("q"), "RIN(eof)")])
lem("SCH", "c: Gzh.Hc, out: Array<U32>, +q: U32, +hp: Rr.Hp, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool", "Rr.sc_hc(c, out, q, hp, pos, n, flg, total, eof)",
    ["match c:", "  case Gzh.Hc{a, +crc, +bad}:", "    SCA(Rr.hs_open(hp), U32.is_eq(bad, 0), a, out, q, pos, n, flg, hp, crc, bad, total, eof, %s)" % CV])
lem("SCE", "h: Rr.Hz, out: Array<U32>, +p0: U32, +h0: Rr.Hp, +crc: U32, +bad: U32, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool", "Rr.sc_end(h, out, p0, h0, crc, bad, pos, n, flg, total, eof)",
    ["match h:", "  case Rr.Hz{a, +q, +hp, go}:",
     "    SCH(Gzh.hc_run(a, p0, ((q - p0 : U32) - (Rr.hc_got(flg, hp) - Rr.hc_got(flg, h0) : U32) : U32), Rr.hc_got(flg, h0), Rr.hc_got(flg, hp), crc, bad), out, q, hp, pos, n, flg, total, eof, %s)" % CV])
lem("STS", "z: W.Wz, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool", "Rr.st_scan(z, flg, hp, crc, cnt, total, eof)",
    ["match z:", "  case W.Wz{br, out, +pos, ph, last}:", "    match br:", "      case D.Br{a, +bp, +n, buf, +bc}:",
     "        SCE(Rr.hs_loop(U32.to_nat((n - bp : U32)), Rr.Hz{a, bp, hp, U32.is_lt(bp, n) && Rr.hs_open(hp)}, n, flg), out, bp, hp, crc, cnt, pos, n, flg, total, eof, %s)" % CV])
lem("NPJ", "at: Rr.At, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +sj: U32", "C.stepj(at, z, crc, cnt, total, from, lim, eof, sj)",
    ["match at:", "  case Rr.AMem{+seen}:", "    NPSM(z, crc, cnt, total, from, eof, sj, seen, %s)" % CV,
     "  case Rr.ATrl{}:", "    STL(z, crc, cnt, total, eof, %s)" % CV,
     "  case Rr.AHdr{}:", "    STH(z, total, eof, Rr.AHdr{}, Rr.RDone{}, {==}, %s)" % CV,
     "  case Rr.AFirst{}:", "    STH(z, total, eof, Rr.AFirst{}, Rr.RBadData{}, {==}, %s)" % CV,
     "  case Rr.AScan{+flg, +hp}:", "    STS(z, flg, hp, crc, cnt, total, eof, %s)" % CV])

KON = K("0n", "C.place(C.on(c, lim, sj), base)")
w("""def NPON(c: C.Ch, +lim: U32, +sj: U32, +e: Nat, +stop: U32, +base: U32) -> %(KON)s:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
          NPJ(at, zz, crc, cnt, total, from, eof, sj, %(CV)s)

# One adv step
# ------------

def NFD(done: Bool, c: C.Ch, +q: U32, +at: Bool, +go: Bool, +lim: U32, +e: Nat, +stop: U32, +base: U32, +hn: {nfc(c) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(1n, C.Av{c, q, at, go, done}, lim, e, stop, base))) == True{} : Bool}:
  match done:
    case True{}:
      hn
    case False{}:
      NPON(C.rebase(c, e), lim, (stop - (base << 3n) : U32), e, stop, base)

def NFG(p: C.Pp, +lim: U32, +e: Nat, +stop: U32, +base: U32, +hn: {nfc(Lp.pc(p)) == True{} : Bool}) -> %(KG)s:
  match p:
    case C.Pp{c, +q, +at, +go}:
      NFD(Bool.not(go) || at && U32.is_le(stop, q), c, q, at, go, lim, e, stop, base, hn)
""" % dict(KON=KON, CV=CV, KG=K("1n", "p")))

np(1, CTXL)
KA = K("1n", "C.place(c, base)")
RDA = lambda s: "C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, Rr.%s{}}, em, oc}" % s
w("""# Exported: one adv step from a chain not at RFull is not at RFull
def NFA(c: C.Ch, +lim: U32, +e: Nat, +stop: U32, +base: U32, +hn: {nfc(c) == True{} : Bool}) -> %s:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match st:""" % KA)
for s in STS:
    w("                case Rr.%s{}:" % s)
    if s == "RFull":
        w("                  Nt.clash.ft(%s, hn)" % K("1n", "C.place(%s, base)" % RDA(s)))
    else:
        w("                  NP2.K1(C.is_mem(at), C.live(Rr.%s{}), ph, br, o, pos, last, crc, cnt, total, from, eof, %s, {==})" % (s, CV))
w("")

w("""# Exported: swap keeps the chain off RFull
def NFS(c: C.Ch, -a: Array<U32>, +n: U32, +d: U32, +eof: Bool, +hn: {nfc(c) == True{} : Bool}) -> {nfc(C.swap(c, a, n, d, eof)) == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof0, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a0, +bp, +n0, buf, +bc}:
                  match st:""")
for s in STS:
    w("                    case Rr.%s{}:" % s)
    if s == "RFull":
        w("                      Nt.clash.ft({nfc(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a0, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RFull{}}, em, oc}, a, n, d, eof)) == True{} : Bool}, hn)")
    else:
        w("                      {==}")
w("")
open(sys.argv[1], "w").write("\n".join(o))
