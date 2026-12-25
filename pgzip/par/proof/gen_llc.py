# gen_llc.py: writes llc.bend (python3 gen_llc.py llc.bend): gs4's reader
# invariant RI at a larger window limit. run.bend runs the chain at
# lim() = pl_lim(1 + E0) and its regions at pl_lim(E0), so a region's end
# reader (RI at the regions' lim) is taken over by the chain at its own.
# lim enters RI twice: OW's |os| <= lim (kept by a larger limit) and sok's
# RFull case wfull(lim, ..) = lim < pos + 258 (NOT kept: at RFull with pos
# within 258 of lim, a larger lim' >= pos + 258 makes it false). So RIL
# moves RI only at status RGo (sok True), the status a region's end reader
# has when the chain takes it over (lwin's W4).
import sys

PAR = ("+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +lc: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, "
       "+hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}")
TAIL = "d, z, I, N, n, e, {L}, Q, G, out, m"
ARG = "d, z, I, N, n, e, lim, lc, Q, G, out, m, hll"

# kind: (R4 name, its own leading params (decl), their names, the
# components before OW, the indices of os and pos among them)
KINDS = [
    ("RH", "+K: R4.Km, -zz: Wn.Wz, +from: U32, +first: Bool", "K, zz, from, first", 11, 3, 4),
    ("RS", "+K: R4.Km, -zz: Wn.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32", "K, zz, from, flg, hp, crc, cnt", 14, 3, 4),
    ("RT", "+K: R4.Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32", "K, zz, crc, cnt, from", 12, 3, 4),
    ("RM", "+K: R4.Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32", "K, zz, crc, cnt, from, eof, st, seen", 14, 1, 2),
]

o = []
w = o.append
w("""# gs4's reader invariant RI at a larger window limit lc >= lim (run.bend:
# the chain at pl_lim(1 + E0), its regions at pl_lim(E0)). lim is in RI's
# OW (|os| <= lim, kept) and in sok's RFull case (lim < pos + 258, not
# kept), so RIL takes RI at status RGo. Written by gen_llc.py.
import Base
import ../../../deflate/window.bend as Wn
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk

# OW at lc
def OWL(+os: List<&2, U32>, +pos: U32, +G: List<&2, U32>, +lim: U32, +lc: U32, +Q: Nat, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +ow: R4.OW(os, pos, G, lim, Q)) -> R4.OW(os, pos, G, lc, Q):
  match ow:
    case (+hp, +ow1):
      match ow1:
        case (+hol, +hg):
          (hp, (Nt.le.trans(Pk.lenn(os), U32.to_nat(lim), U32.to_nat(lc), hol, hll), hg))
""")
for (k, lead, leadv, nb, ios, ipos) in KINDS:
    t0 = f"R4.{k}({leadv}, {TAIL.format(L='lim')})"
    t1 = f"R4.{k}({leadv}, {TAIL.format(L='lc')})"
    s = f"\n# {k} at lc\ndef {k}L({lead}, {PAR}, +h: {t0}) -> {t1}:\n"
    cur, ind = "h", 2
    for i in range(1, nb + 1):
        nxt = f"h{i}"
        s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case (+c{i}, +{nxt}):\n"
        ind += 4
        cur = nxt
    s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + "case (+ow, +rest):\n"
    ind += 4
    body = f"(OWL(c{ios}, c{ipos}, G, lim, lc, Q, hll, ow), rest)"
    for i in range(nb, 0, -1):
        body = f"(c{i}, {body})"
    s += " " * ind + body + "\n"
    w(s)

w(f"""
# RA at status RGo, at lc
def RAG(+K: R4.Km, at: Rr.At, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, {PAR}, +h: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{{}}, {TAIL.format(L='lim')})) -> R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{{}}, {TAIL.format(L='lc')}):
  match at:
    case Rr.AMem{{+seen}}:
      RML(K, zz, crc, cnt, from, eof, Rr.RGo{{}}, seen, {ARG}, h)
    case Rr.ATrl{{}}:
      RTL(K, zz, crc, cnt, from, {ARG}, h)
    case Rr.AHdr{{}}:
      RHL(K, zz, from, False{{}}, {ARG}, h)
    case Rr.AFirst{{}}:
      RHL(K, zz, from, True{{}}, {ARG}, h)
    case Rr.AScan{{+flg, +hp}}:
      RSL(K, zz, from, flg, hp, crc, cnt, {ARG}, h)

# Exported: RI of a reader at status RGo, at any lc >= lim
def RIL(+K: R4.Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof2: Bool, +eof: Bool, {PAR},
    +h: R4.RI(K, Rr.Rd{{zz, crc, cnt, total, from, at, eof2, Rr.RGo{{}}}}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> R4.RI(K, Rr.Rd{{zz, crc, cnt, total, from, at, eof2, Rr.RGo{{}}}}, d, z, I, N, n, eof, e, lc, Q, G, out, m):
  match h:
    case (+h0, +h1):
      match h1:
        case (+h2, +ra):
          (h0, (h2, RAG(K, at, zz, crc, cnt, from, eof, {ARG}, ra)))
""")
open(sys.argv[1], "w").write("".join(o))
