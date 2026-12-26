# Writes lround.bend: the chain's steps and rounds. Run from its directory:
# python3 gen_lround.py OUT
import sys

from genlib import F, LU, T, sigma, w, write

N, U = "Nat", "U32"
w("""# The chain's decoding on (chain.bend's adv, ch_end, ch_round's plain cases):
# from any place in any view its reader's invariant is kept, the bytes put
# out are the output's, in order, and with fuel enough it stands at or past
# the stop or its reader ended. Written by gen_lround.py.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wdi.bend as Wi
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gs7.bend as R7
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gd7.bend as G7
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/dfsc.bend as Sb
import ../../proof/accs.bend as As2
import ../../proof/segm.bend as Sm
import ../../proof/chstep2.bend as Cs2
import ../chain.bend as C
import ./lres.bend as Rs
import ./lcut.bend as Lc
import ./lmove.bend as Lm
import ./lstepn.bend as Ln

# Lists
# -----

def LLEN(X: List<&2, U32>, +Y: List<&2, U32>) -> {Pk.lenn(Lk.lapp(X, Y)) == Nat.add(Pk.lenn(X), Pk.lenn(Y)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(Lk.lapp(t, Y)), Nat.add(Pk.lenn(t), Pk.lenn(Y)), LLEN(t, Y))

def hd(l: List<&2, U32>) -> U32:
  match l:
    case Nil{}:
      0
    case Con{+x, +t}:
      x

def tl(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{+x, +t}:
      t

# of two suffixes of one list the shorter is the longer's
def SFX2(X: List<&2, U32>, A: List<&2, U32>, +V: List<&2, U32>, +W: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(V), Pk.lenn(W)) == False{} : Bool}, +e: {Lk.lapp(X, V) == Lk.lapp(A, W) : List<&2, U32>}) -> Ws.SFX(V, W):
  match X A:
    case Nil{} A:
      (A, e)
    case Con{+x, +xt} Nil{}:
      Arr.C1.Bool.clash.tf(Ws.SFX(V, W), Equal.trans(Bool, True{}, Nat.is_lt(Pk.lenn(V), Pk.lenn(W)), False{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(V), Pk.lenn(W)), True{}, (%e : {Nat.is_lt(Pk.lenn(V), Pk.lenn(_)) == True{} : Bool}; %Equal.sym(Nat, Pk.lenn(Lk.lapp(xt, V)), Nat.add(Pk.lenn(xt), Pk.lenn(V)), LLEN(xt, V)) : {Nat.is_lt(Pk.lenn(V), 1n+_) == True{} : Bool}; Nt.le.addl(Pk.lenn(xt), Pk.lenn(V)))), h))
    case Con{+x, +xt} Con{+a, +at}:
      SFX2(xt, at, V, W, h, Equal.cong(List<&2, U32>, List<&2, U32>, l => tl(l), Con{x, Lk.lapp(xt, V)}, Con{a, Lk.lapp(at, W)}, e))

# a prefix no longer than os is os's
def LPY(Y: List<&2, U32>, os: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(os), Pk.lenn(Y)) == False{} : Bool}, +e: {Lk.lapp(os, G) == Lk.lapp(Y, W) : List<&2, U32>}) -> Sigma<&2, &2, List<&2, U32>, o0 => {os == Lk.lapp(Y, o0) : List<&2, U32>}>:
  match Y os:
    case Nil{} os:
      (os, {==})
    case Con{+y, +yt} Nil{}:
      Arr.C1.Bool.clash.tf(Sigma<&2, &2, List<&2, U32>, o0 => {[] == Lk.lapp(Con{y, yt}, o0) : List<&2, U32>}>, h)
    case Con{+y, +yt} Con{+a, +at}:
      LPZ(y, yt, a, at, Equal.cong(List<&2, U32>, U32, l => hd(l), Con{a, Lk.lapp(at, G)}, Con{y, Lk.lapp(yt, W)}, e), LPY(yt, at, G, W, h, Equal.cong(List<&2, U32>, List<&2, U32>, l => tl(l), Con{a, Lk.lapp(at, G)}, Con{y, Lk.lapp(yt, W)}, e)))

def LPZ(+y: U32, +yt: List<&2, U32>, +a: U32, +at: List<&2, U32>, +e: {a == y : U32}, h: Sigma<&2, &2, List<&2, U32>, o0 => {at == Lk.lapp(yt, o0) : List<&2, U32>}>) -> Sigma<&2, &2, List<&2, U32>, o0 => {Con{a, at} == Lk.lapp(Con{y, yt}, o0) : List<&2, U32>}>:
  match h:
    case (+o0, +e1):
      (o0, Equal.trans(List<&2, U32>, Con{a, at}, Con{y, at}, Con{y, Lk.lapp(yt, o0)}, Equal.cong(U32, List<&2, U32>, v => Con{v, at}, a, y, e), Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{y, l}, at, Lk.lapp(yt, o0), e1)))

# What the chain has put out
# --------------------------

# the bytes put out so far, newest first: each piece is its window's bytes
# [start, start + n); Wb the ones the caller took before
def OU(oc: List<&1, C.Oc>, +W: List<&2, U32>, +Wb: List<&2, U32>) -> Data:
  match oc:
    case Nil{}:
      {W == Wb : List<&2, U32>}
    case Con{o, t}:
      match o:
        case C.Oc{a, +s, +l}:
          Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, Nat, ey => Sigma<&2, &2, List<&2, U32>, Y => Sigma<&2, &2, List<&2, U32>, o0 => Sigma<&2, &2, List<&2, U32>, W0 =>
          Sigma<&2, &2, {a == Arr.AR.toArr(y) : Array<U32>}, _ =>
          Sigma<&2, &2, {Rs.OB(ey, y, Lk.lapp(Y, o0)) == True{} : Bool}, _ =>
          Sigma<&2, &2, {U32.to_nat(s) == Pk.lenn(o0) : Nat}, _ =>
          Sigma<&2, &2, {U32.to_nat(l) == Pk.lenn(Y) : Nat}, _ =>
          Sigma<&2, &2, {W == Lk.lapp(Y, W0) : List<&2, U32>}, _ => OU(t, W0, Wb)>>>>>>>>>>

# Exported: the output's first |G| + em bytes are put out
def OUP(+oc2: Nat, oc: List<&1, C.Oc>, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, U32>, W => Sigma<&2, &2, OU(oc, W, Wb), _ => Sigma<&2, &2, {Pk.lenn(W) == Nat.add(oc2, Pk.lenn(G)) : Nat}, _ => Ws.SFX(St.onto(out, []), W)>>>

# The live reader's windows
# -------------------------

def sab(br: D.Br, A: Array<U32>, +n: U32) -> D.Br:
  match br:
    case D.Br{a, +bp, n0, +buf, +bc}:
      D.Br{A, bp, n, buf, bc}

def sa(zz: W.Wz, A: Array<U32>, O: Array<U32>, +n: U32) -> W.Wz:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      W.Wz{sab(br, A, n), O, pos, ph, last}
""")
WIN = "+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32"
WINa = "d, z, I, N, n, e, lim"
A_, O_ = "Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N)))", "Arr.AR.toArr(Pk.packr(e, os))"
SF = "Ws.SFX(St.onto(out, []), Lk.lapp(os, G))"
w(f"""# its input and output windows' bytes: the input's from I on, os; os after
# the history G is output
def WF(-zz: W.Wz, -zz2: W.Wz, -zz3: W.Wz, +from: U32, +G: {LU}, +out: {LU}, {WIN}) -> Data:
  Sigma<&2, &2, {LU}, os =>
  Sigma<&2, &2, {{zz == sa(zz2, {A_}, {O_}, n) : W.Wz}}, _ =>
  Sigma<&2, &2, {{U32.to_nat(from) == Pk.lenn(os) : Nat}}, _ =>
  Sigma<&2, &2, {{from == Ln.wp(zz3) : U32}}, _ =>
  Sigma<&2, &2, {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == {T}}}, _ => {SF}>>>>>

def WF.mk(-zz: W.Wz, -w0: W.Wz, +from: U32, +pos: U32, +G: {LU}, +out: {LU}, {WIN}, +Q: Nat, +os: {LU}, +e0: {{w0 == sa(w0, {A_}, {O_}, n) : W.Wz}}, +ew: {{Ln.wp(w0) == pos : U32}}, +ez: {{zz == w0 : W.Wz}}, +ef: {{from == pos : U32}}, +ow: R4.OW(os, pos, G, lim, Q), +sf: {SF}) -> WF(zz, zz, zz, from, G, out, {WINa}):
  match ow:
    case (+hat, +ow1):
      match ow1:
        case (+hO, +hg):
          (os, ((%Equal.sym(W.Wz, zz, w0, ez) : {{_ == sa(_, {A_}, {O_}, n) : W.Wz}}; e0), ((%Equal.sym(U32, from, pos, ef) : {{U32.to_nat(_) == Pk.lenn(os) : Nat}}; hat), ((%Equal.sym(W.Wz, zz, w0, ez) : {{from == Ln.wp(_) : U32}}; Equal.trans(U32, from, pos, Ln.wp(w0), ef, Equal.sym(U32, Ln.wp(w0), pos, ew))), (hO, sf)))))
""")
TY = {"RM": "R4.RM(K, zz, crc, cnt, from, eof, Rr.RGo{}, seen, ", "RT": "R4.RT(K, zz, crc, cnt, from, ", "RH": "R4.RH(K, zz, from, first, ", "RS": "R4.RS(K, zz, from, flg, hp, crc, cnt, "}
EX = {"RM": "+crc: U32, +cnt: U32, +eof: Bool, +seen: U32", "RT": "+crc: U32, +cnt: U32", "RH": "+first: Bool", "RS": "+flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32"}
AT = "Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, " + O_ + ", pos)"
PAR = f"+Q: Nat, +G: {LU}, +out: {LU}, +m: Nat"
for nm in TY:
    ls, pad, cur, f = [], "  ", "h", {}
    for i, (b, ty) in enumerate(sigma(nm)):
        v = b or f"h{i}"
        last = i == len(sigma(nm)) - 1
        for key, pat in (("ez", "zz =="), ("ef", "from == pos"), ("ow", "OW("), ("inv", "Ws.INV("), ("hl", "Lk.lapp(os, G) =="), ("ho", "out ==")):
            if pat in ty:
                f[key] = v
        if last:
            break
        ls += [f"{pad}match {cur}:", f"{pad}  case (+{v}, +q{i}):"]
        pad, cur = pad + "    ", f"q{i}"
    lz = "Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k)" if nm == "RM" else AT
    H0 = "St.onto(done, [])"
    if nm == "RM":
        FF = f"St.onto(o, {H0})"
        sf = f"G7.OUTS(out, done, o, o2, {f['ho']}, os, G, Wi.FSFX({FF}, Ws.smod(s), Lk.lapp(os, G), Gr.INV.S(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, {FF}, G, os, pos, s, {f['inv']})))"
    else:
        o, o2 = {"RT": ("o", "o2"), "RH": ("[]", "orest"), "RS": ("[]", "List.append(&2, U32, o, o2)")}[nm]
        full = f"St.onto({o}, {H0})" if o != "[]" else H0
        sf = f"G7.OUTS(out, done, {o}, {o2}, {f['ho']}, os, G, ([], Equal.sym({LU}, Lk.lapp(os, G), {full}, {f['hl']})))"
    ls.append(f"{pad}WF.mk(zz, {lz}, from, pos, G, out, {WINa}, Q, os, {{==}}, {{==}}, {f['ez']}, {f['ef']}, {f['ow']}, {sf})")
    w(f"def WF.{nm}(+K: R4.Km, -zz: W.Wz, +from: U32, {EX[nm]}, {WIN}, {PAR}, h: {TY[nm]}d, z, I, N, n, e, lim, Q, G, out, m)) -> WF(zz, zz, zz, from, G, out, {WINa}):\n" + "\n".join(ls) + "\n")
WA = f"{WINa}, Q, G, out, m, h)"
w(f"""# Exported: a live reader's windows
def WFL(+K: R4.Km, at: Rr.At, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, {WIN}, {PAR}, h: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{{}}, d, z, I, N, n, e, lim, Q, G, out, m)) -> WF(zz, zz, zz, from, G, out, {WINa}):
  match at:
    case Rr.AMem{{+seen}}:
      WF.RM(K, zz, from, crc, cnt, eof, seen, {WA}
    case Rr.ATrl{{}}:
      WF.RT(K, zz, from, crc, cnt, {WA}
    case Rr.AHdr{{}}:
      WF.RH(K, zz, from, False{{}}, {WA}
    case Rr.AFirst{{}}:
      WF.RH(K, zz, from, True{{}}, {WA}
    case Rr.AScan{{+flg, +hp}}:
      WF.RS(K, zz, from, flg, hp, crc, cnt, {WA}
""")

# a bundle of facts, with its projections
def bundle(name, params, args, fields):
    w(f"def {name}({params}) -> Data:\n  " + "".join(f"Sigma<&2, &2, {t}, _ => " for _, t in fields[:-1]) + fields[-1][1] + ">" * (len(fields) - 1) + "\n")
    for k, (f, t) in enumerate(fields):
        ls, pad, cur = [], "  ", "x"
        for i in range(min(k + 1, len(fields) - 1)):
            ls += [f"{pad}match {cur}:", f"{pad}  case (+a{i}, +b{i}):"]
            pad, cur = pad + "    ", f"b{i}"
        ls.append(pad + (f"a{k}" if k < len(fields) - 1 else cur))
        w(f"def {name}.{f}({params}, +x: {name}({args})) -> {t}:\n" + "\n".join(ls) + "\n")


LT = lambda a, b: f"{{Nat.is_lt({a}, {b}) == {T}}}"
NLT = lambda a, b: f"{{Nat.is_lt({a}, {b}) == {F}}}"
LE = lambda a, b: LT(a, "1n+" + b)
EQN = lambda a, b: f"{{{a} == {b} : Nat}}"
w("""# The sizes: a window of 2^e words, lim of its bytes at most used, the last
# P = 32 KiB kept
""")
bundle("CF", "+P: Nat, +e: Nat, +lim: U32, +Q: Nat", "P, e, lim, Q", [
    ("h2", LT("2n+e", "32n")), ("he", LT("e", "32n")), ("hP", EQN("U32.to_nat(C.hist())", "P")), ("hQ", EQN("P", "Q")),
    ("hL", LE("Nat.add(P, 258n)", "U32.to_nat(lim)")), ("hdW", LE("8192n", "Arr.AR.P2(e)")), ("hlim", LT("Nat.add(U32.to_nat(lim), 15n)", "Lk.Bd(e)"))])
w("""# a reader's place, as data
type Pl is Data:
  PMem{seen: U32}
  PTrl{}
  PHdr{}
  PFst{}
  PScan{flg: U32, hp: Rr.Hp}

def pa(p: Pl) -> Rr.At:
  match p:
    case PMem{+seen}:
      Rr.AMem{seen}
    case PTrl{}:
      Rr.ATrl{}
    case PHdr{}:
      Rr.AHdr{}
    case PFst{}:
      Rr.AFirst{}
    case PScan{+flg, +hp}:
      Rr.AScan{flg, hp}

def PA(at: Rr.At) -> Sigma<&2, &2, Pl, p => {at == pa(p) : Rr.At}>:
  match at:
    case Rr.AMem{+seen}:
      (PMem{seen}, {==})
    case Rr.ATrl{}:
      (PTrl{}, {==})
    case Rr.AHdr{}:
      (PHdr{}, {==})
    case Rr.AFirst{}:
      (PFst{}, {==})
    case Rr.AScan{+flg, +hp}:
      (PScan{flg, hp}, {==})

def isgo(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case _:
      False{}

# The chain's invariant
# ---------------------
""")
KP = f"+K: R4.Km, +d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: {LU}, +Wb: {LU}"
KA = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb"
RIa = lambda r, G, m: f"R4.RI(K, {r}, d, z, I, N, n, eof, e, lim, Q, {G}, out, {m})"
w(f"""def cgo(c: C.Ch) -> Bool:
  match c:
    case C.Ch{{rd, +em, oc}}:
      isgo(Sm.stof(rd))

def cps(c: C.Ch) -> Nat:
  match c:
    case C.Ch{{rd, +em, oc}}:
      U32.to_nat(Ln.rpos(rd))

def CI.r(c: C.Ch, {KP}, +G: {LU}, +m: Nat) -> Data:
  match c:
    case C.Ch{{rd, +em, oc}}:
      {RIa("rd", "G", "m")}

def CI.e(c: C.Ch) -> Data:
  match c:
    case C.Ch{{rd, +em, oc}}:
      {{Nat.is_lt(U32.to_nat(Ln.rpos(rd)), U32.to_nat(em)) == {F}}}

def CI.o(c: C.Ch, +G: {LU}, +out: {LU}, +Wb: {LU}) -> Data:
  match c:
    case C.Ch{{rd, +em, oc}}:
      OUP(U32.to_nat(em), oc, out, G, Wb)

# Exported: the reader's invariant with the history G and measure m; the
# output's bytes to em put out
def CI(c: C.Ch, c2: C.Ch, c3: C.Ch, {KP}, +G: {LU}, +m: Nat) -> Data:
  Sigma<&2, &2, CI.r(c, {KA}, G, m), _ => Sigma<&2, &2, CI.e(c2), _ => CI.o(c3, G, out, Wb)>>
""")
CIa = lambda c, G, m: f"CI({c}, {c}, {c}, {KA}, {G}, {m})"
w(f"""# The cut
# -------

# what rebase gives: at most P bytes in the window, the output the same
def RBR(c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, c5: C.Ch, c6: C.Ch, {KP}, +P: Nat, +L: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, {LU}, G => Sigma<&2, &2, CI(c, c2, c3, {KA}, G, m), _ => Sigma<&2, &2, {LE("cps(c4)", "P")}, _ => Sigma<&2, &2, {EQN("Nat.add(cps(c5), Pk.lenn(G))", "L")}, _ => {{cgo(c6) == {T}}}>>>>

# the bytes of a window past em, after the ones put out
def CHK(+os: {LU}, +G: {LU}, +W: {LU}, +E: Nat, +out: {LU}, +hE: {NLT("Pk.lenn(os)", "E")}, +hW: {EQN("Pk.lenn(W)", "Nat.add(E, Pk.lenn(G))")}, sw: Ws.SFX(St.onto(out, []), W), sv: {SF}) -> Ws.SFX(Lk.lapp(os, G), W):
  match sw:
    case (+A, +ea):
     match sv:
      case (+X, +ex):
       SFX2(X, A, Lk.lapp(os, G), W, (%Equal.sym(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), LLEN(os, G)) : {NLT("_", "Pk.lenn(W)")}; %Equal.sym(Nat, Pk.lenn(W), Nat.add(E, Pk.lenn(G)), hW) : {NLT("Nat.add(Pk.lenn(os), Pk.lenn(G))", "_")}; Nt.le.nlt(Nat.add(E, Pk.lenn(G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), Nt.add.le.l(E, Pk.lenn(os), Pk.lenn(G), Nt.nlt.le(E, Pk.lenn(os), hE)))), Equal.trans({LU}, Lk.lapp(X, Lk.lapp(os, G)), St.onto(out, []), Lk.lapp(A, W), Equal.sym({LU}, St.onto(out, []), Lk.lapp(X, Lk.lapp(os, G)), ex), ea))

# their count
def CNT(+os: {LU}, +G: {LU}, +W: {LU}, +Y: {LU}, +E: Nat, +hW: {EQN("Pk.lenn(W)", "Nat.add(E, Pk.lenn(G))")}, +eY: {{Lk.lapp(os, G) == Lk.lapp(Y, W) : {LU}}}) -> {EQN("Pk.lenn(os)", "Nat.add(Pk.lenn(Y), E)")}:
  Arr.V.Cancel.r(Pk.lenn(os), Nat.add(Pk.lenn(Y), E), Pk.lenn(G),
    Equal.trans(Nat, Nat.add(Pk.lenn(os), Pk.lenn(G)), Pk.lenn(Lk.lapp(os, G)), Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), Equal.sym(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), LLEN(os, G)),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Pk.lenn(Lk.lapp(Y, W)), Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), Equal.cong({LU}, Nat, l => Pk.lenn(l), Lk.lapp(os, G), Lk.lapp(Y, W), eY),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(Y, W)), Nat.add(Pk.lenn(Y), Pk.lenn(W)), Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), LLEN(Y, W),
    Equal.trans(Nat, Nat.add(Pk.lenn(Y), Pk.lenn(W)), Nat.add(Pk.lenn(Y), Nat.add(E, Pk.lenn(G))), Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), Equal.cong(Nat, Nat, k => Nat.add(Pk.lenn(Y), k), Pk.lenn(W), Nat.add(E, Pk.lenn(G)), hW),
    Equal.sym(Nat, Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), Nat.add(Pk.lenn(Y), Nat.add(E, Pk.lenn(G))), Arr.C4.Nat.add_assoc(Pk.lenn(Y), E, Pk.lenn(G))))))))
""")
BAy = "Rs.OB(ey, y, "
w(f"""# Exported: a window's bytes past em put out
def PUT(+ey: Nat, +y: Arr.D.BT, +os: {LU}, +hb: {{{BAy}os) == {T}}}, +pos: U32, +em: U32, -oc: List<&1, C.Oc>, +G: {LU}, +G2: {LU}, +P2: Nat, +out: {LU}, +Wb: {LU}, +hp: {EQN("U32.to_nat(pos)", "Pk.lenn(os)")}, +hE: {NLT("Pk.lenn(os)", "U32.to_nat(em)")}, +hG: {EQN("Pk.lenn(Lk.lapp(os, G))", "Nat.add(P2, Pk.lenn(G2))")}, +sv: {SF}, h: OUP(U32.to_nat(em), oc, out, G, Wb)) -> OUP(P2, Con{{C.Oc{{Arr.AR.toArr(y), em, (pos - em : U32)}}, oc}}, out, G2, Wb):
  match h:
    case (+W, +h0):
      match h0:
        case (+ou, +h1):
          match h1:
            case (+hW, +sw):
              PUT1(ey, y, os, hb, pos, em, oc, G, G2, P2, out, Wb, hp, hE, hG, sv, W, ou, hW, CHK(os, G, W, U32.to_nat(em), out, hE, hW, sw, sv))

def PUT1(+ey: Nat, +y: Arr.D.BT, +os: {LU}, +hb: {{{BAy}os) == {T}}}, +pos: U32, +em: U32, -oc: List<&1, C.Oc>, +G: {LU}, +G2: {LU}, +P2: Nat, +out: {LU}, +Wb: {LU}, +hp: {EQN("U32.to_nat(pos)", "Pk.lenn(os)")}, +hE: {NLT("Pk.lenn(os)", "U32.to_nat(em)")}, +hG: {EQN("Pk.lenn(Lk.lapp(os, G))", "Nat.add(P2, Pk.lenn(G2))")}, +sv: {SF}, +W: {LU}, +ou: OU(oc, W, Wb), +hW: {EQN("Pk.lenn(W)", "Nat.add(U32.to_nat(em), Pk.lenn(G))")}, cy: Ws.SFX(Lk.lapp(os, G), W)) -> OUP(P2, Con{{C.Oc{{Arr.AR.toArr(y), em, (pos - em : U32)}}, oc}}, out, G2, Wb):
  match cy:
    case (+Y, +eY):
      +hn = CNT(os, G, W, Y, U32.to_nat(em), hW, eY)
      PUT2(ey, y, os, hb, pos, em, oc, G, G2, P2, out, Wb, hp, hG, sv, W, ou, Y, eY, hn, LPY(Y, os, G, W, (%Equal.sym(Nat, Pk.lenn(os), Nat.add(Pk.lenn(Y), U32.to_nat(em)), hn) : {NLT("_", "Pk.lenn(Y)")}; Nt.le.nlt(Pk.lenn(Y), Nat.add(Pk.lenn(Y), U32.to_nat(em)), Nt.le.addr(Pk.lenn(Y), U32.to_nat(em)))), eY))

def PUT2(+ey: Nat, +y: Arr.D.BT, +os: {LU}, +hb: {{{BAy}os) == {T}}}, +pos: U32, +em: U32, -oc: List<&1, C.Oc>, +G: {LU}, +G2: {LU}, +P2: Nat, +out: {LU}, +Wb: {LU}, +hp: {EQN("U32.to_nat(pos)", "Pk.lenn(os)")}, +hG: {EQN("Pk.lenn(Lk.lapp(os, G))", "Nat.add(P2, Pk.lenn(G2))")}, +sv: {SF}, +W: {LU}, +ou: OU(oc, W, Wb), +Y: {LU}, +eY: {{Lk.lapp(os, G) == Lk.lapp(Y, W) : {LU}}}, +hn: {EQN("Pk.lenn(os)", "Nat.add(Pk.lenn(Y), U32.to_nat(em))")}, lp: Sigma<&2, &2, {LU}, o0 => {{os == Lk.lapp(Y, o0) : {LU}}}>) -> OUP(P2, Con{{C.Oc{{Arr.AR.toArr(y), em, (pos - em : U32)}}, oc}}, out, G2, Wb):
  match lp:
    case (+o0, +e0):
      (Lk.lapp(os, G), ((y, (ey, (Y, (o0, (W, ({{==}}, ((%e0 : {{{BAy}_) == {T}}}; hb),
        (Arr.V.Cancel(Pk.lenn(Y), U32.to_nat(em), Pk.lenn(o0), Equal.trans(Nat, Nat.add(Pk.lenn(Y), U32.to_nat(em)), Pk.lenn(os), Nat.add(Pk.lenn(Y), Pk.lenn(o0)), Equal.sym(Nat, Pk.lenn(os), Nat.add(Pk.lenn(Y), U32.to_nat(em)), hn), Equal.trans(Nat, Pk.lenn(os), Pk.lenn(Lk.lapp(Y, o0)), Nat.add(Pk.lenn(Y), Pk.lenn(o0)), Equal.cong({LU}, Nat, l => Pk.lenn(l), os, Lk.lapp(Y, o0), e0), LLEN(Y, o0)))),
        (Sb.SUBB(pos, em, Pk.lenn(Y), Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(os), Nat.add(Pk.lenn(Y), U32.to_nat(em)), hp, hn)), (eY, ou)))))))))), (hG, sv)))
""")

CFG = "+cf: CF(P, e, lim, Q)"
EM = "+em: U32, oc: List<&1, C.Oc>"
RR = "+crc: U32, +cnt: U32, +total: U32, +from: U32"
AQ = f"Arr.AR.toArr(Pk.packr(e, os))"
L_ = lambda p: f"Nat.add({p}, Pk.lenn(G))"
rbr = lambda c, L: "RBR(" + ", ".join([c] * 6) + f", {KA}, P, {L}, m)"
rd = lambda zz, at, st="Rr.RGo{}", fr="from": f"Rr.Rd{{{zz}, crc, cnt, total, {fr}, {at}, eofr, {st}}}"
ch = lambda zz, at, st="Rr.RGo{}", fr="from": f"C.Ch{{{rd(zz, at, st, fr)}, em, oc}}"
WZ = lambda o: f"W.Wz{{br, {o}, pos, ph, last}}"
EQF = "+eqe: {eofr == eof : Bool}"
RAa = lambda at, zz, G="G", m="m": f"R4.RA(K, {at}, {zz}, crc, cnt, from, eof, Rr.RGo{{}}, d, z, I, N, n, e, lim, Q, {G}, out, {m})"
GB = "Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos))"
W1 = "Wo.tk(P, os)"
GBh = GB.replace("C.hist()", "hh")
COM = f"{KP}, +P: Nat, {CFG}, +G: {LU}, +m: Nat"
COMa = f"{KA}, P, cf, G, m"
HE = NLT("U32.to_nat(pos)", "U32.to_nat(em)")
HO_ = "OUP(U32.to_nat(em), oc, out, G, Wb)"
CH1 = ch(WZ(AQ), "pa(p)")
CH2 = f"C.Ch{{Rr.Rd{{W.Wz{{br, Arr.AR.toArr(Pk.packr(e, {W1})), C.hist(), ph, last}}, crc, cnt, total, C.hist(), pa(p), eofr, Rr.RGo{{}}}}, C.hist(), Con{{C.Oc{{{AQ}, em, (pos - em : U32)}}, oc}}}}"
RIo = f"R4.RI(K, {rd(WZ(AQ), 'pa(p)')}, d, z, I, N, n, eof, e, lim, Q, G, out, m)"
WFs = f"+os: {LU}, +hp: {EQN('U32.to_nat(pos)', 'Pk.lenn(os)')}, +efp: {{from == pos : U32}}, +hO: {LE('Pk.lenn(os)', 'U32.to_nat(lim)')}, +sv: {SF}"
WFa = "os, hp, efp, hO, sv"
w(f"""def warr(zz: W.Wz) -> Array<U32>:
  match zz:
    case W.Wz{{br, o, +pos, ph, last}}:
      o

def UEQ(+a: U32) -> {{U32.is_eq(a, a) == {T}}}:
  Nt.ueqr(a)

def ORT(a: Bool) -> {{Bool.or(a, True{{}}) == {T}}}:
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

# the bytes of two windows before one history split
def SUMG(+os: {LU}, +os1: {LU}, +G: {LU}, +G2: {LU}, +P: Nat, +hl: {EQN("Pk.lenn(os)", "Pk.lenn(os1)")}, +hP1: {NLT("Pk.lenn(os)", "P")}, +eH: {{Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : {LU}}}) -> {EQN("Pk.lenn(Lk.lapp(os, G))", "Nat.add(P, Pk.lenn(G2))")}:
  Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), Nat.add(P, Pk.lenn(G2)), LLEN(os, G),
  Equal.trans(Nat, Nat.add(Pk.lenn(os), Pk.lenn(G)), Nat.add(Pk.lenn(os1), Pk.lenn(G)), Nat.add(P, Pk.lenn(G2)), Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G)), Pk.lenn(os), Pk.lenn(os1), hl),
  Equal.trans(Nat, Nat.add(Pk.lenn(os1), Pk.lenn(G)), Pk.lenn(Lk.lapp(os1, G)), Nat.add(P, Pk.lenn(G2)), Equal.sym(Nat, Pk.lenn(Lk.lapp(os1, G)), Nat.add(Pk.lenn(os1), Pk.lenn(G)), LLEN(os1, G)),
  Equal.trans(Nat, Pk.lenn(Lk.lapp(os1, G)), Pk.lenn(Lk.lapp(Wo.tk(P, os1), G2)), Nat.add(P, Pk.lenn(G2)), Equal.cong({LU}, Nat, l => Pk.lenn(l), Lk.lapp(os1, G), Lk.lapp(Wo.tk(P, os1), G2), Equal.sym({LU}, Lk.lapp(Wo.tk(P, os1), G2), Lk.lapp(os1, G), eH)),
  Equal.trans(Nat, Pk.lenn(Lk.lapp(Wo.tk(P, os1), G2)), Nat.add(Pk.lenn(Wo.tk(P, os1)), Pk.lenn(G2)), Nat.add(P, Pk.lenn(G2)), LLEN(Wo.tk(P, os1), G2),
  Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G2)), Pk.lenn(Wo.tk(P, os1)), P, Wo.tk.len(P, os1, (%hl : {NLT("_", "P")}; hP1))))))))
""")
MVT = f"Sigma<&2, &2, {LU}, os1 => Sigma<&2, &2, {LU}, G2 => Sigma<&2, &2, {{Pk.lenn(os) == Pk.lenn(os1) : Nat}}, _ => Sigma<&2, &2, {{Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}}, _ => Sigma<&2, &2, {{Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : {LU}}}, _ => R4.RI(K, Rr.Rd{{W.Wz{{br, Arr.AR.toArr(Pk.packr(e, {W1})), C.hist(), ph, last}}, crc, cnt, total, C.hist(), pa(p), eofr, Rr.RGo{{}}}}, d, z, I, N, n, eof, e, lim, Q, G2, out, m)>>>>>"
hOB = "BND(os, e, lim, hO, CF.hlim(P, e, lim, Q, cf))"
w(f"""def BND(+os: {LU}, +e: Nat, +lim: U32, +hO: {LE("Pk.lenn(os)", "U32.to_nat(lim)")}, +h: {LT("Nat.add(U32.to_nat(lim), 15n)", "Lk.Bd(e)")}) -> {LE("Pk.lenn(os)", "Lk.Bd(e)")}:
  Nt.lt.le1(Pk.lenn(os), Lk.Bd(e), Nt.le.lt(Pk.lenn(os), U32.to_nat(lim), Lk.Bd(e), hO, Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), h)))

# cut
def RB.M({COM}, +hh: U32, +hP: {EQN('U32.to_nat(hh)', 'P')}, p: Pl, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, {RR}, +eofr: Bool, {EM}, {WFs}, +hPO: {NLT("Pk.lenn(os)", "P")}, +he: {HE}, ho: {HO_}, mv: {MVT}) -> {rbr(CH2, L_("U32.to_nat(pos)"))}:
  match mv:
    case (+os1, +m0):
      match m0:
        case (+G2, +m1):
          match m1:
            case (+hl, +m2):
              match m2:
                case (+ht, +m3):
                  match m3:
                    case (+eH, +ri2):
                      +sg = SUMG(os, os1, G, G2, P, hl, hPO, eH)
                      +sh = Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(P, Pk.lenn(G2)), Nat.add(U32.to_nat(C.hist()), Pk.lenn(G2)), sg, Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G2)), P, U32.to_nat(C.hist()), Equal.sym(Nat, U32.to_nat(C.hist()), P, hP)))
                      (G2, ((ri2, (Pk.lt.irrefl(U32.to_nat(C.hist())), PUT(e, Pk.packr(e, os), os, Rs.OB.mk(e, CF.h2(P, e, lim, Q, cf), Pk.packr(e, os), Pk.packr.perf(e, os), os, {hOB}, Lm.BAP(e, os, {hOB})), pos, em, oc, G, G2, U32.to_nat(C.hist()), out, Wb, hp, (%hp : {NLT("_", "U32.to_nat(em)")}; he), sh, sv, ho))),
                        ((%Equal.sym(Nat, U32.to_nat(C.hist()), P, hP) : {LE("_", "P")}; Nt.le.refl(P)),
                        (Equal.trans(Nat, Nat.add(U32.to_nat(C.hist()), Pk.lenn(G2)), Pk.lenn(Lk.lapp(os, G)), {L_("U32.to_nat(pos)")}, Equal.sym(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(U32.to_nat(C.hist()), Pk.lenn(G2)), sh), Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), {L_("Pk.lenn(os)")}, {L_("U32.to_nat(pos)")}, LLEN(os, G), Equal.cong(Nat, Nat, k => {L_("k")}, Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp)))), {{==}}))))
""".replace("C.hist()", "hh"))
REB = f"Lc.REBASE(e, CF.h2(P, e, lim, Q, cf), Pk.packr(e, os), Pk.packr.perf(e, os), os, Lm.BAP(e, os, {hOB}), {hOB}, P, CF.hP(P, e, lim, Q, cf), Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), CF.hP(P, e, lim, Q, cf)), e, CF.he(P, e, lim, Q, cf), CF.hdW(P, e, lim, Q, cf), br, ph, last, crc, cnt, total, pa(p), eofr, Rr.RGo{{}}, em, oc, pos, hp, from, eg)"
RBF = f"{COM}, +p: Pl, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, {RR}, +eofr: Bool, {EM}"
RBFa = f"{COMa}, p, br, pos, ph, last, crc, cnt, total, from, eofr, em, oc"
w(f"""def RB.G(g: Bool, {RBF}, {WFs}, +he: {HE}, ho: {HO_}, +ri: {RIo}, +eg: {{{GB} == g : Bool}}) -> {rbr(f"C.rebase({CH1}, e)", L_("U32.to_nat(pos)"))}:
  match g:
    case True{{}}:
      +hP = CF.hP(P, e, lim, Q, cf)
      +l1 = Nt.u.lt(C.hist(), pos, Arr.BP.and.l(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos), eg))
      +hPO = Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), (%hP : {LT("_", "Pk.lenn(os)")}; %hp : {LT("U32.to_nat(C.hist())", "_")}; l1)))
      %Equal.sym(C.Ch, C.rebase({CH1}, e), {CH2}, {REB}) : {rbr("_", L_("U32.to_nat(pos)"))}
      RB.M({COMa}, C.hist(), hP, p, br, pos, ph, last, crc, cnt, total, from, eofr, em, oc, {WFa}, hPO, he, ho,
        Lm.MV(e, CF.h2(P, e, lim, Q, cf), P, hP, Lm.SZ.i(e, CF.h2(P, e, lim, Q, cf), P, hP), os, hPO, {hOB}, pos, hp, from, C.hist(), (%Equal.sym(Bool, U32.is_eq(C.hist(), C.hist()), True{{}}, UEQ(C.hist())) : {{Bool.or(Bool.not(U32.is_eq(from, pos)), _) == {T}}}; ORT(Bool.not(U32.is_eq(from, pos)))), e, lim, lim, HLP(P, lim, CF.hL(P, e, lim, Q, cf)), Q, CF.hQ(P, e, lim, Q, cf), K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, pa(p), eof, eofr, Rr.RGo{{}}, {{==}}, ri))
    case False{{}}:
      %Equal.sym(C.Ch, C.rebase({CH1}, e), {CH1}, Lc.REBASE.no({AQ}, br, ph, last, crc, cnt, total, pa(p), eofr, Rr.RGo{{}}, em, oc, pos, from, e, eg)) : {rbr("_", L_("U32.to_nat(pos)"))}
      (G, ((ri, (he, ho)), (NOC(C.hist(), P, pos, from, CF.hP(P, e, lim, Q, cf), efp, eg), ({{==}}, {{==}}))))

def HLP(+P: Nat, +lim: U32, +h: {LE("Nat.add(P, 258n)", "U32.to_nat(lim)")}) -> {LE("P", "U32.to_nat(lim)")}:
  Nt.le.trans(P, Nat.add(P, 258n), U32.to_nat(lim), Nt.le.addr(P, 258n), h)

# not cut: no more than P bytes
def NOC(+hh: U32, +P: Nat, +pos: U32, +from: U32, +hP: {EQN("U32.to_nat(hh)", "P")}, +ef: {{from == pos : U32}}, +eg: {{{GBh} == {F}}}) -> {LE("U32.to_nat(pos)", "P")}:
  +e1 = Equal.trans(Bool, U32.is_eq(from, pos), U32.is_eq(pos, pos), True{{}}, Equal.cong(U32, Bool, v => U32.is_eq(v, pos), from, pos, ef), UEQ(pos))
  +e2 = NOT1(U32.is_lt(hh, pos), U32.is_eq(from, pos), e1, eg)
  %hP : {LE("U32.to_nat(pos)", "_")}
  Nt.nlt.le(U32.to_nat(pos), U32.to_nat(hh), Nt.u.nlt(hh, pos, e2))

def NOT1(a: Bool, +b: Bool, +hb: {{b == {T}}}, +h: {{Bool.and(a, b) == {F}}}) -> {{a == {F}}}:
  match a:
    case True{{}}:
      Equal.trans(Bool, True{{}}, b, False{{}}, Equal.sym(Bool, b, True{{}}, hb), h)
    case False{{}}:
      {{==}}
""")
ZV = WZ("o")
w(f"""# the window read off the invariant
def RB.W({RBF}, -o: Array<U32>, +he: {HE}, ho: {HO_}, +ri: R4.RI(K, {rd(ZV, "pa(p)")}, d, z, I, N, n, eof, e, lim, Q, G, out, m), wf: WF({ZV}, {ZV}, {ZV}, from, G, out, {WINa})) -> {rbr(f"C.rebase({ch(ZV, 'pa(p)')}, e)", L_("U32.to_nat(pos)"))}:
  match wf:
    case (+os, +w0):
      match w0:
        case (+es, +w1):
          match w1:
            case (+hfo, +w2):
              match w2:
                case (+efp, +w3):
                  match w3:
                    case (+hO, +sv):
                      +eo = Equal.cong(W.Wz, Array<U32>, x => warr(x), {ZV}, sa({ZV}, {A_}, {AQ}, n), es)
                      %Equal.sym(Array<U32>, o, {AQ}, eo) : {rbr(f"C.rebase({ch(WZ('_'), 'pa(p)')}, e)", L_("U32.to_nat(pos)"))}
                      RB.G({GB}, {RBFa}, os, (%efp : {EQN("U32.to_nat(_)", "Pk.lenn(os)")}; hfo), efp, hO, sv, he, ho, (%eo : R4.RI(K, {rd(WZ("_"), "pa(p)")}, d, z, I, N, n, eof, e, lim, Q, G, out, m); ri), {{==}})
""")
# A window with anything past its bytes (a resolved region's array y, BA):
# the cut reads only the bytes before pos, so rebase gives the same chain as
# from the packed window, but for the piece put out, over y
YJ = "+ey: Nat, +y: Arr.D.BT, +hby: {Rs.BA(ey, y, os) == True{} : Bool}"
CH2J = CH2.replace(f"C.Oc{{{AQ}", "C.Oc{Arr.AR.toArr(y)")
WFsJ = WFs.replace("+os: List<&2, U32>, ", f"+os: List<&2, U32>, {YJ}, ")
AY = "Arr.AR.toArr(y)"
CH1J = ch(WZ(AY), "pa(p)")
w(f"""# cut, from a window y holding os
def RB.MJ({COM}, +hh: U32, +hP: {EQN('U32.to_nat(hh)', 'P')}, p: Pl, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, {RR}, +eofr: Bool, {EM}, {WFsJ}, +h2y: {{Nat.is_lt(2n+ey, 32n) == {T}}}, +hy: {{Arr.AR.perf(ey, y) == {T}}}, +hOy: {LE("Pk.lenn(os)", "Lk.Bd(ey)")}, +hPO: {NLT("Pk.lenn(os)", "P")}, +he: {HE}, ho: {HO_}, mv: {MVT}) -> {rbr(CH2J, L_("U32.to_nat(pos)"))}:
  match mv:
    case (+os1, +m0):
      match m0:
        case (+G2, +m1):
          match m1:
            case (+hl, +m2):
              match m2:
                case (+ht, +m3):
                  match m3:
                    case (+eH, +ri2):
                      +sg = SUMG(os, os1, G, G2, P, hl, hPO, eH)
                      +sh = Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(P, Pk.lenn(G2)), Nat.add(U32.to_nat(C.hist()), Pk.lenn(G2)), sg, Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G2)), P, U32.to_nat(C.hist()), Equal.sym(Nat, U32.to_nat(C.hist()), P, hP)))
                      (G2, ((ri2, (Pk.lt.irrefl(U32.to_nat(C.hist())), PUT(ey, y, os, Rs.OB.mk(ey, h2y, y, hy, os, hOy, hby), pos, em, oc, G, G2, U32.to_nat(C.hist()), out, Wb, hp, (%hp : {NLT("_", "U32.to_nat(em)")}; he), sh, sv, ho))),
                        ((%Equal.sym(Nat, U32.to_nat(C.hist()), P, hP) : {LE("_", "P")}; Nt.le.refl(P)),
                        (Equal.trans(Nat, Nat.add(U32.to_nat(C.hist()), Pk.lenn(G2)), Pk.lenn(Lk.lapp(os, G)), {L_("U32.to_nat(pos)")}, Equal.sym(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(U32.to_nat(C.hist()), Pk.lenn(G2)), sh), Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), {L_("Pk.lenn(os)")}, {L_("U32.to_nat(pos)")}, LLEN(os, G), Equal.cong(Nat, Nat, k => {L_("k")}, Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp)))), {{==}}))))
""".replace("C.hist()", "hh"))
REBJ = f"Lc.REBASE(ey, h2y, y, hy, os, hby, hOy, P, CF.hP(P, e, lim, Q, cf), Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), CF.hP(P, e, lim, Q, cf)), e, CF.he(P, e, lim, Q, cf), CF.hdW(P, e, lim, Q, cf), br, ph, last, crc, cnt, total, pa(p), eofr, Rr.RGo{{}}, em, oc, pos, hp, from, eg)"
w(f"""# Exported: rebase of a chain whose window y holds os (anything past them)
# and is due a cut (from = pos past the history), its reader's invariant
# being over the packed window: RBR, the piece put out over y
def RB.J({RBF}, {WFsJ}, +h2y: {{Nat.is_lt(2n+ey, 32n) == {T}}}, +hy: {{Arr.AR.perf(ey, y) == {T}}}, +hOy: {LE("Pk.lenn(os)", "Lk.Bd(ey)")}, +he: {HE}, ho: {HO_}, +ri: {RIo}, +eg: {{{GB} == {T}}}) -> {rbr(f"C.rebase({CH1J}, e)", L_("U32.to_nat(pos)"))}:
  +hP = CF.hP(P, e, lim, Q, cf)
  +l1 = Nt.u.lt(C.hist(), pos, Arr.BP.and.l(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos), eg))
  +hPO = Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), (%hP : {LT("_", "Pk.lenn(os)")}; %hp : {LT("U32.to_nat(C.hist())", "_")}; l1)))
  %Equal.sym(C.Ch, C.rebase({CH1J}, e), {CH2J}, {REBJ}) : {rbr("_", L_("U32.to_nat(pos)"))}
  RB.MJ({COMa}, C.hist(), hP, p, br, pos, ph, last, crc, cnt, total, from, eofr, em, oc, os, ey, y, hby, hp, efp, hO, sv, h2y, hy, hOy, hPO, he, ho,
    Lm.MV(e, CF.h2(P, e, lim, Q, cf), P, hP, Lm.SZ.i(e, CF.h2(P, e, lim, Q, cf), P, hP), os, hPO, {hOB}, pos, hp, from, C.hist(), (%Equal.sym(Bool, U32.is_eq(C.hist(), C.hist()), True{{}}, UEQ(C.hist())) : {{Bool.or(Bool.not(U32.is_eq(from, pos)), _) == {T}}}; ORT(Bool.not(U32.is_eq(from, pos)))), e, lim, lim, HLP(P, lim, CF.hL(P, e, lim, Q, cf)), Q, CF.hQ(P, e, lim, Q, cf), K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, pa(p), eof, eofr, Rr.RGo{{}}, {{==}}, ri))
""")
write(sys.argv[1])
