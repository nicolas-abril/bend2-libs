# Writes lfi.bend: a good file's reader stopped done (RDone) at the input's
# end: at a member boundary its window and history are out (reversed); at a
# trailer, in a header scan or in a member's data, done is absurd. The cases
# are gzip-frame/proof/gq8.bend's SD.h / SD.t / SD.s / SD.m bodies (law
# source_complete_any), taken from its text at any window depth e and with
# the window facts as the conclusion.
#   python3 gen_lfi.py lfi.bend   (run in pgzip/par/proof)
import re, sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "../../../gzip-frame/proof/gq8.bend")).read()

def block(name):
    i = src.index("\ndef " + name + "(") + 1
    j = src.index("\n\n", i)
    return src[i:j]

GOAL_OLD = "{Sc.shows(out, Sc.Sv{Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RDone{}}, g}, b, lim) == True{} : Bool}"
GOAL = "DNO(G, out, d, z, I, N, n, e, lim, zz)"
COMMON = ("+z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +e: Nat, +lim: U32, +Q: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +G: List<&2, U32>, "
          "+hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +m: Nat")
HS = "+hs: {R4.sok(R4.KOk{}, Rr.RDone{}, eof, N, lim, zz) == True{} : Bool}"
SIGS = {
  "SD.h": f"def DH({COMMON}, +fst: Bool, +h: R4.RH(R4.KOk{{}}, zz, from, fst, d, z, I, N, n, e, lim, Q, G, out, m), {HS})",
  "SD.t": f"def DT({COMMON}, +h: R4.RT(R4.KOk{{}}, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m), {HS})",
  "SD.s": f"def DS({COMMON}, +fl: U32, -hq: Rr.Hp, +h: R4.RS(R4.KOk{{}}, zz, from, fl, hq, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m), {HS})",
  "SD.m": f"def DM(+seen: U32, {COMMON}, +h: R4.RM(R4.KOk{{}}, zz, crc, cnt, from, eof, Rr.RDone{{}}, seen, d, z, I, N, n, e, lim, Q, G, out, m))",
}
NAMES = {"SD.h": "DH", "SD.t": "DT", "SD.s": "DS", "SD.m": "DM"}

def conv(name):
    b = block(name)
    head, body = b.split("\n  match h:\n", 1)
    body = "  match h:\n" + body
    body = body.replace(GOAL_OLD, GOAL)
    body = body.replace("DEOF2(z, I, N, n, eof, hE, d, lim, ", "DEOFE(z, I, N, n, eof, hE, d, e, lim, ")
    body = body.replace("18n", "e")
    if name == "SD.h":
        lines = body.split("\n")
        k = [i for i, l in enumerate(lines) if "+hor = G8.CHN" in l][0]
        ind = lines[k][:len(lines[k]) - len(lines[k].lstrip())]
        lines = lines[:k + 1] + [ind + "(p, (os, (pos, (hzz, (hat, (hO, DOD(out, os, G, done, orest, hD, hout, hor)))))))"]
        body = "\n".join(lines)
    assert "18n" not in body and "Sc." not in body and "SD." not in body, name
    return SIGS[name] + "\n    -> " + GOAL + ":\n" + body

OUT = []
OUT.append('''# Written by gen_lfi.py (do not edit). A good file's reader stopped done
# (RDone) at the input's end (PAR-PLAN.md 12, FINI): at a member boundary
# (gs4's RH) nothing is left of the input, so no member follows and its
# window os after the history G is out, reversed (DNO); at a trailer, in a
# header scan or in a member's data, done is absurd. The cases are
# gzip-frame/proof/gq8.bend's SD.h / SD.t / SD.s / SD.m (law
# source_complete_any) at any window depth e. No law.
import Base
import ../../../gzip-frame/SPEC.bend as Gz
import ../../../gzip-frame/reader.bend as Rr
import ../../../deflate/window.bend as Wn
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/cr2.bend as Cr2
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gd2.bend as G2d
import ../../../gzip-frame/proof/gd8.bend as G8
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt

# Exported: the reader's window (at most lim bytes) and history are out,
# reversed
def DNO(+G: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, -zz: Wn.Wz) -> Data:
  Sigma<&2, &2, U32, p => Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos =>
  Sigma<&2, &2, {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : Wn.Wz}, _ =>
  Sigma<&2, &2, {U32.to_nat(pos) == Pk.lenn(os) : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, _ =>
  {Lk.lapp(os, G) == St.onto(out, []) : List<&2, U32>}>>>>>>

# out is what was done, nothing after it
def DOD(+out: List<&2, U32>, +os: List<&2, U32>, +G: List<&2, U32>, +done: List<&2, U32>, +orest: List<&2, U32>, +hD: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, orest) : List<&2, U32>}, +hor: {orest == [] : List<&2, U32>})
    -> {Lk.lapp(os, G) == St.onto(out, []) : List<&2, U32>}:
  +eo = Equal.trans(List<&2, U32>, out, List.append(&2, U32, done, orest), done, hout,
    Equal.trans(List<&2, U32>, List.append(&2, U32, done, orest), List.append(&2, U32, done, []), done, Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, done, l), orest, [], hor), Cr2.app.nil(done)))
  Equal.trans(List<&2, U32>, Lk.lapp(os, G), St.onto(done, []), St.onto(out, []), hD, Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, []), done, out, Equal.sym(List<&2, U32>, out, done, eo)))

# gd8's DEOF from ENV's eof fact
def DEOFE(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +d: Nat, +e: Nat, +lim: U32, +p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +os: List<&2, U32>, +pos: U32, -zz: Wn.Wz,
    +hzz: {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : Wn.Wz}, +hs: {R4.sok(R4.KOk{}, Rr.RDone{}, eof, N, lim, zz) == True{} : Bool}) -> Sigma<&2, &2, {eof == True{} : Bool}, _ => {List.drop(&2, U32, z, Nat.add(I, P)) == [] : List<&2, U32>}>:
  +hs2 = G2d.SOKR(R4.KOk{}, Rr.RDone{}, eof, N, lim, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), hzz, hs)
  +heof = Arr.BP.and.l(eof, Nat.is_eq(U32.to_nat(p), N), hs2)
  +X = Nat.is_eq(Nat.add(I, N), Pk.lenn(z))
  +hX = Equal.trans(Bool, X, Bool.or(Bool.not(eof), X), True{}, Equal.cong(Bool, Bool, t => Bool.or(Bool.not(t), X), True{}, eof, Equal.sym(Bool, eof, True{}, heof)), hE)
  G8.DEOF(z, I, N, n, eof, Equal.trans(Bool, X, True{}, eof, hX, Equal.sym(Bool, eof, True{}, heof)), d, e, lim, p, P, hp, os, pos, zz, hzz, hs)
''')
for nm in ["SD.h", "SD.t", "SD.s", "SD.m"]:
    OUT.append("\n" + conv(nm) + "\n")
OUT.append('''
# Exported: RDone by the place
def DA(+z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +e: Nat, +lim: U32, +Q: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +G: List<&2, U32>,
    +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +m: Nat,
    +ra: R4.RA(R4.KOk{}, at, zz, crc, cnt, from, eof, Rr.RDone{}, d, z, I, N, n, e, lim, Q, G, out, m), +hs: {R4.sok(R4.KOk{}, Rr.RDone{}, eof, N, lim, zz) == True{} : Bool})
    -> DNO(G, out, d, z, I, N, n, e, lim, zz):
  match at:
    case Rr.AMem{+seen}:
      DM(seen, z, out, d, e, lim, Q, I, N, n, eof, G, hE, zz, crc, cnt, total, from, Rr.AMem{seen}, m, ra)
    case Rr.ATrl{}:
      DT(z, out, d, e, lim, Q, I, N, n, eof, G, hE, zz, crc, cnt, total, from, Rr.ATrl{}, m, ra, hs)
    case Rr.AHdr{}:
      DH(z, out, d, e, lim, Q, I, N, n, eof, G, hE, zz, crc, cnt, total, from, Rr.AHdr{}, m, False{}, ra, hs)
    case Rr.AFirst{}:
      DH(z, out, d, e, lim, Q, I, N, n, eof, G, hE, zz, crc, cnt, total, from, Rr.AFirst{}, m, True{}, ra, hs)
    case Rr.AScan{+fl, +hq}:
      DS(z, out, d, e, lim, Q, I, N, n, eof, G, hE, zz, crc, cnt, total, from, Rr.AScan{fl, hq}, m, fl, hq, ra, hs)

def main() -> Unit:
  Unit{}
''')
open(sys.argv[1], "w").write("".join(OUT))
