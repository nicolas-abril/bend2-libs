# Writes lstored.bend: a stored block's bytes copied onto lanes
# (seg.bend's st_words, st_copy, ws_run), deflate/proof/stored.bend's proof
# with a lane array where it has the window. python3 gen_lstored.py OUT
import sys

T = "True{}"
HLT = lambda a, b, v="True{}": "{Nat.is_lt(%s, %s) == %s : Bool}" % (a, b, v)
A = "Arr.AR.toArr(Pk.packr(d, rs))"
BD = "Lk.Bd(d)"
DB = "Nat.double(Arr.AR.P2(e))"
U = "U32.to_nat"
OK = lambda t, os: "{Bool.and(Arr.AR.perf(e, %s), R.rep(T, e, %s, %s)) == True{} : Bool}" % (t, t, os)
INF = lambda ip, out, at: "D.Inf{D.Br{%s, %s, n, 0, 0}, %s, cap, %s, last}" % (A, ip, out, at)
SRC = ("+d: Nat, +hd: " + HLT("d", "32n") + ", +h2: " + HLT("2n+d", "32n") + ", +rs: List<&2, U32>, +hl: " + HLT("Pk.lenn(rs)", BD))
LAN = ("+T: Arr.D.BT, +hT: {Ll.ids(T, 256n) == True{} : Bool}, +e: Nat, +he: " + HLT("e", "32n") + ", +h2e: " + HLT("2n+e", "32n"))
CTX = SRC + ", " + LAN + ", +n: U32, +cap: U32, +last: Bool"
CA = "d, hd, h2, rs, hl, T, hT, e, he, h2e, n, cap, last"
SR = lambda x, ip, at, os: "SR(T, e, %s, d, rs, %s, n, cap, %s, last, %s)" % (x, ip, at, os)
SRT = "+T: Arr.D.BT, +e: Nat, %s, +d: Nat, +rs: List<&2, U32>, +ip: U32, +n: U32, +cap: U32, +at: U32, +last: Bool, +os: List<&2, U32>"
out = []
w = out.append

w(f"""# A stored block's bytes onto lanes: seg.bend's st_words and st_copy append
# the input's bytes to what the lanes stand for (lrep.bend). Follows
# deflate/proof/stored.bend (the same lists, the same positions), with a
# lane array where it has the window. Written by gen_lstored.py.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/outword.bend as Ow
import ../../../deflate/proof/outcopy.bend as Oc
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/stored.bend as So
import ../../../deflate/proof/fsym.bend as Fs
import ../../../deflate/proof/floop.bend as Fl
import ../../../deflate/proof/fout.bend as Fo
import ../../../byte-words/words.bend as Words
import ../../../deflate/fast.bend as F
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../lane.bend as Ln
import ../seg.bend as P
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lloop.bend as Ll

# Two lanes put
# -------------

def set.c(c: F.Cf, +q: U32, +v: U32) -> F.Cf:
  match c:
    case F.Cf{{o}}:
      F.Cf{{Array.set(U32, o, q, v)}}

def hi.id(+v: U32) -> {{U32.and(U32.shrn(v, 16n), 65535) == U32.shrn(v, 16n) : U32}}:
  +Z = Word.zero(8n)
  +h = Equal.trans(U32, U32.shrn(v, 16n), U32.shrn(By.b4(By.byte0(v), By.byte1(v), By.byte2(v), By.byte3(v)), 16n), By.b4(By.byte2(v), By.byte3(v), Z, Z), Equal.cong(U32, U32, z => U32.shrn(z, 16n), v, By.b4(By.byte0(v), By.byte1(v), By.byte2(v), By.byte3(v)), By.split(v)), R.hi.b4(By.byte0(v), By.byte1(v), By.byte2(v), By.byte3(v)))
  %Equal.sym(U32, U32.shrn(v, 16n), By.b4(By.byte2(v), By.byte3(v), Z, Z), h) : {{U32.and(_, 65535) == _ : U32}}
  R.lo.b4(By.byte2(v), By.byte3(v), Z, Z)

def ob.is(o: Bool) -> {{U32.is_eq(R.ob(o), 1) == o : Bool}}:
  match o:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}
""")

# PUT2 for the odd case: r is the first lane's put
Q = "U32.shrn(pos, 1n)"
WD = "R.hf(Pk.lenn(os))"
L2 = ("+T: Arr.D.BT, +e: Nat, +he: " + HLT("e", "32n") + ", +h2: " + HLT("2n+e", "32n") + ", +t: Arr.D.BT, +os: List<&2, U32>, +pos: U32, +v: U32, +b0: U32, +b1: U32, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +h: {R.rep(T, e, t, os) == True{} : Bool}, "
      "+h0: {R.look(T, U32.and(v, 65535)) == U32.and(b0, 255) : U32}, +h1: {R.look(T, U32.shrn(v, 16n)) == U32.and(b1, 255) : U32}, +hb: " + HLT("1n+Pk.lenn(os)", DB))
A2 = "T, e, he, h2, t, os, pos, v, b0, b1, hP, hp, h, h0, h1, hb"
G0 = f"Array.get(U32, Arr.AR.toArr(t), {Q})"
GP = f"(Arr.AR.toArr(t), Arr.AR.A.at(e, t, {WD}))"
two = lambda g, o: f"F.Cf{{P.two_put({g}, {Q}, v, {o})}}"
sec = lambda g: f"F.Cf{{Array.set(U32, F.put_got({g}, {Q}, 16, v), ({Q} + 1 : U32), U32.shrn(v, 16n))}}"
w(f"""
# the second lane, in the next word, after the first
def PUT2.t({L2}, +hn: {{Pk.lenn(os) == 1n+Nat.double({WD}) : Nat}}, +hw: {HLT("1n+" + WD, "Arr.AR.P2(e)")}, +eq: {{{U}({Q}) == {WD} : Nat}}, r: Lc.RS(T, e, F.Cf{{F.put_got({G0}, {Q}, 16, v)}}, Con{{b0, os}})) -> Lc.RS(T, e, {two(G0, T)}, Con{{b1, Con{{b0, os}}}}):
  match r:
    case (+t1, +r1):
      match r1:
        case (+q1, +h1p):
          +p1 = Arr.BP.and.l(Arr.AR.perf(e, t1), R.rep(T, e, t1, Con{{b0, os}}), h1p)
          +k1 = Arr.BP.and.r(Arr.AR.perf(e, t1), R.rep(T, e, t1, Con{{b0, os}}), h1p)
          +g0 = Lc.get0(e, he, h2, t, hp, {Q}, {WD}, eq, Nt.lt.k(1n, {WD}, Arr.AR.P2(e), hw))
          +t2 = Arr.AR.A.put(e, t1, 1n+{WD}, U32.shrn(v, 16n))
          +e1 = Equal.cong(Array<U32> & U32, F.Cf, g => {two("g", T)}, {G0}, {GP}, g0)
          +e2 = Equal.sym(F.Cf, {sec(G0)}, {sec(GP)}, Equal.cong(Array<U32> & U32, F.Cf, g => {sec("g")}, {G0}, {GP}, g0))
          +e3 = Equal.cong(F.Cf, F.Cf, c => set.c(c, ({Q} + 1 : U32), U32.shrn(v, 16n)), F.Cf{{F.put_got({G0}, {Q}, 16, v)}}, F.Cf{{Arr.AR.toArr(t1)}}, q1)
          +e4 = Equal.cong(Array<U32>, F.Cf, z => F.Cf{{z}}, Array.set(U32, Arr.AR.toArr(t1), ({Q} + 1 : U32), U32.shrn(v, 16n)), Arr.AR.toArr(t2), Lc.set1(e, he, h2, t1, p1, {Q}, {WD}, eq, U32.shrn(v, 16n), hw))
          Lc.RS.eq(T, e, {two(G0, T)}, F.Cf{{Arr.AR.toArr(t2)}}, Con{{b1, Con{{b0, os}}}},
            Equal.trans(F.Cf, {two(G0, T)}, {two(GP, T)}, F.Cf{{Arr.AR.toArr(t2)}}, e1,
              Equal.trans(F.Cf, {sec(GP)}, {sec(G0)}, F.Cf{{Arr.AR.toArr(t2)}}, e2, Equal.trans(F.Cf, {sec(G0)}, F.Cf{{Array.set(U32, Arr.AR.toArr(t1), ({Q} + 1 : U32), U32.shrn(v, 16n))}}, F.Cf{{Arr.AR.toArr(t2)}}, e3, e4))),
            Lc.RS.mk(T, e, t2, Con{{b1, Con{{b0, os}}}}, Arr.AR.perf.put(e, t1, 1n+{WD}, U32.shrn(v, 16n), p1),
              Lc.wordl(T, e, t1, Con{{b0, os}}, 1n+{WD}, U32.shrn(v, 16n), b1, p1, hw, Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(os), 1n+Nat.double({WD}), hn), k1,
                Equal.trans(U32, R.look(T, U32.and(U32.shrn(v, 16n), 65535)), R.look(T, U32.shrn(v, 16n)), U32.and(b1, 255), Equal.cong(U32, U32, z => R.look(T, z), U32.and(U32.shrn(v, 16n), 65535), U32.shrn(v, 16n), hi.id(v)), h1))))

# 1 + (2 w + 1) < 2 B: the next word is there
def nxt(+k: Nat, +w: Nat, +B: Nat, +hn: {{k == 1n+Nat.double(w) : Nat}}, +hb: {HLT("1n+k", "Nat.double(B)")}) -> {HLT("1n+w", "B")}:
  %R.hf.d0(1n+w) : {HLT("_", "B")}
  Lc.half.lt(Nat.double(1n+w), B, Equal.trans(Bool, Nat.is_lt(2n+Nat.double(w), Nat.double(B)), Nat.is_lt(1n+k, Nat.double(B)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+z, Nat.double(B)), 1n+Nat.double(w), k, Equal.sym(Nat, k, 1n+Nat.double(w), hn)), hb))

def PUT2.o(o: Bool, {L2}, +hod: {{R.od(Pk.lenn(os)) == o : Bool}}, +hn: {{Pk.lenn(os) == R.up(o, Nat.double({WD})) : Nat}}, +eq: {{{U}({Q}) == {WD} : Nat}}) -> Lc.RS(T, e, {two(G0, "o")}, Con{{b1, Con{{b0, os}}}}):
  match o:
    case True{{}}:
      +hb0 = Nt.lt.k(1n, Pk.lenn(os), {DB}, hb)
      +hw = nxt(Pk.lenn(os), {WD}, Arr.AR.P2(e), hn, hb)
      PUT2.t({A2}, hn, hw, eq, Lc.PUT.o(True{{}}, T, e, he, h2, t, os, pos, v, b0, hP, hp, h, h0, hb0, hn, Nt.lt.k(1n, {WD}, Arr.AR.P2(e), hw), eq))
    case False{{}}:
      +hb0 = Nt.lt.k(1n, Pk.lenn(os), {DB}, hb)
      +hw = Lc.half.lt(Pk.lenn(os), Arr.AR.P2(e), hb0)
      +g0 = Lc.get0(e, he, h2, t, hp, {Q}, {WD}, eq, hw)
      +t2 = Arr.AR.A.put(e, t, {WD}, v)
      Lc.RS.eq(T, e, {two(G0, "False{}")}, F.Cf{{Arr.AR.toArr(t2)}}, Con{{b1, Con{{b0, os}}}},
        Equal.trans(F.Cf, {two(G0, "False{}")}, {two(GP, "False{}")}, F.Cf{{Arr.AR.toArr(t2)}}, Equal.cong(Array<U32> & U32, F.Cf, g => {two("g", "False{}")}, {G0}, {GP}, g0),
          Equal.cong(Array<U32>, F.Cf, z => F.Cf{{z}}, Array.set(U32, Arr.AR.toArr(t), {Q}, v), Arr.AR.toArr(t2), Lc.set0(e, he, h2, t, hp, {Q}, {WD}, eq, v, hw))),
        Lc.RS.mk(T, e, t2, Con{{b1, Con{{b0, os}}}}, Arr.AR.perf.put(e, t, {WD}, v, hp), R.word2(T, e, t, os, {WD}, v, b0, b1, hp, hw, hn, h, h0, h1)))

# Exported: put2 is two bytes
def PUT2({L2}) -> Lc.RS(T, e, F.Cf{{P.put2(Arr.AR.toArr(t), pos, v)}}, Con{{b1, Con{{b0, os}}}}):
  +o = R.od(Pk.lenn(os))
  +eo = Equal.trans(Bool, U32.is_eq(U32.and(pos, 1), 1), U32.is_eq(R.ob(o), 1), o, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), U32.and(pos, 1), R.ob(o), Equal.trans(U32, U32.and(pos, 1), R.ob(R.od({U}(pos))), R.ob(o), R.odd.ok(pos), Equal.cong(Nat, U32, z => R.ob(R.od(z)), {U}(pos), Pk.lenn(os), hP))), ob.is(o))
  Lc.RS.eq(T, e, F.Cf{{P.put2(Arr.AR.toArr(t), pos, v)}}, {two(G0, "o")}, Con{{b1, Con{{b0, os}}}}, Equal.cong(Bool, F.Cf, c => {two(G0, "c")}, U32.is_eq(U32.and(pos, 1), 1), o, eo),
    PUT2.o(o, {A2}, {{==}}, Lc.dec2(Pk.lenn(os)), R.half.ok2(pos, Pk.lenn(os), hP)))
""")

B = ["By.byte0(Pk.Sp(rs, %sI))" % k for k in ["", "1n+", "2n+", "3n+"]]
S4 = ["Pk.Sp(rs, %sI)" % k for k in ["", "1n+", "2n+", "3n+"]]
V = "By.b4(%s)" % ", ".join(B)
v1 = lambda v: f"U32.or(U32.and({v}, 255), U32.shln(U32.and({v}, 65280), 8n))"
v2 = lambda v: f"U32.or(U32.and(U32.shrn({v}, 16n), 255), U32.and(U32.shrn({v}, 8n), 16711680))"
b8 = lambda p: "WCon{" + ", WCon{".join(f"{p}{i}" for i in range(8)) + ", WNil{}" + "}" * 8
w(f"""
# Stored bytes
# ------------

# Exported: x is a stored copy's state: the reader at byte ip, lanes that
# stand for os, the output position at
def SR({SRT % "-x: D.Inf"}) -> Data:
  Sigma<&2, &2, Arr.D.BT, t => Sigma<&2, &2, {{x == {INF("ip", "Arr.AR.toArr(t)", "at")} : D.Inf}}, _ => {OK("t", "os")}>>

def SR.tr({SRT % "-x: D.Inf, -y: D.Inf"}, +q: {{x == y : D.Inf}}, r: {SR("y", "ip", "at", "os")}) -> {SR("x", "ip", "at", "os")}:
  %Equal.sym(D.Inf, x, y, q) : {SR("_", "ip", "at", "os")}
  r

def p2.c(c: F.Cf, +at: U32, +v: U32) -> F.Cf:
  match c:
    case F.Cf{{o}}:
      F.Cf{{P.put2(o, at, v)}}

def add2.ok(+d: Nat, +h2: {HLT("2n+d", "32n")}, +p: U32, +n: Nat, +hP: {{U32.to_nat(p) == n : Nat}}, +h: {HLT("2n+n", "Lk.Bd(d)")}) -> {{U32.to_nat((p + 2 : U32)) == 2n+n : Nat}}:
  +h1 = Arr.BP.lt.trans(2n+n, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), h, Lk.Bd.lt(d, h2))
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(2)), Nat.add(n, U32.to_nat(2)), 2n+n, Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(2)), U32.to_nat(p), n, hP), Arr.C4.Nat.add_comm(n, 2n))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(2)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(2n+n, Arr.C4.Nat.up(32n, 1n)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(2)), 2n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((p + 2 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(2)), 2n+n, Arr.BP.U.add(p, 2, hs), e1)

# an output put back in a state
def cinf(c: F.Cf, a: Array<U32>, ip: U32, n: U32, cap: U32, at: U32, last: Bool) -> D.Inf:
  match c:
    case F.Cf{{o}}:
      D.Inf{{D.Br{{a, ip, n, 0, 0}}, o, cap, at, last}}

def SR.of({SRT % "-c: F.Cf"}, r: Lc.RS(T, e, c, os)) -> {SR(f"cinf(c, {A}, ip, n, cap, at, last)", "ip", "at", "os")}:
  match r:
    case (+t, +r1):
      match r1:
        case (+q, +h):
          (t, (Equal.cong(F.Cf, D.Inf, z => cinf(z, {A}, ip, n, cap, at, last), c, F.Cf{{Arr.AR.toArr(t)}}, q), h))

# a byte of the input, as the lane x, stands for itself
def LKB(+T: Arr.D.BT, +hT: {{Ll.ids(T, 256n) == True{{}} : Bool}}, +rs: List<&2, U32>, +j: Nat, +x: U32, +hx: {{x == Pk.Sp(rs, j) : U32}}) -> {{R.look(T, x) == U32.and(Pk.Sp(rs, j), 255) : U32}}:
  +hb = Fs.HZ(Pk.Sp(rs, j), 8n, Rd.Sp.hi(rs, j))
  +s = Pk.Sp(rs, j)
  Equal.trans(U32, R.look(T, x), R.look(T, s), U32.and(s, 255), Equal.cong(U32, U32, z => R.look(T, z), x, s, hx),
    Equal.trans(U32, R.look(T, s), s, U32.and(s, 255), Nt.uinj(R.look(T, s), s, Ll.ids.at(T, 256n, {U}(s), hT, hb)), Equal.sym(U32, U32.and(s, 255), s, R.sp8(rs, j))))
""")
BIN = "D.Br{%s, ip, n, 0, 0}" % A
SB = lambda t: f"P.st_byte({BIN}, Arr.AR.toArr({t}), cap, at, last)"
SW = lambda t: f"P.st_word_at({BIN}, Arr.AR.toArr({t}), cap, at, last)"
POS = lambda bi, bo: f"+os: List<&2, U32>, +ip: U32, +at: U32, +I: Nat, +hI: {{{U}(ip) == I : Nat}}, +hat: {{{U}(at) == Pk.lenn(os) : Nat}}, +hbi: {HLT(bi, BD)}, +hbo: {HLT(bo, DB)}"
w(f"""
# one byte
def S1({CTX}, +t: Arr.D.BT, {POS("1n+I", "1n+Pk.lenn(os)")}, +h: {OK("t", "os")}) -> {SR(SB("t"), "(ip + 1 : U32)", "(at + 1 : U32)", "Con{Pk.Sp(rs, I), os}")}:
  +b = Pk.Sp(rs, I)
  +T0 = Pk.packr(d, rs)
  +eb = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T0), ip), (Arr.AR.toArr(T0), Pk.M.byte(d, T0, I)), (Arr.AR.toArr(T0), b), Lk.bt(d, hd, T0, Pk.packr.perf(d, rs), ip, I, hI, Pk.lt.pred(I, {BD}, hbi)),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(T0), z), Pk.M.byte(d, T0, I), b, Pk.Read(d, rs, I, Pk.q4.lt(I, Arr.AR.P2(d), Pk.lt.pred(I, {BD}, hbi)), hl)))
  +hv = Equal.trans(U32, R.look(T, U32.and(b, 65535)), R.look(T, b), U32.and(b, 255), Equal.cong(U32, U32, z => R.look(T, z), U32.and(b, 65535), b, Fs.ANDS(16n, b, {{==}}, Fl.B26({U}(b), 16n, {{==}}, Fs.HZ(b, 8n, Rd.Sp.hi(rs, I))))), LKB(T, hT, rs, I, b, {{==}}))
  SR.tr(T, e, {SB("t")}, cinf(F.Cf{{Ln.put(Arr.AR.toArr(t), at, b)}}, {A}, (ip + 1 : U32), n, cap, (at + 1 : U32), last), d, rs, (ip + 1 : U32), n, cap, (at + 1 : U32), last, Con{{b, os}},
    Equal.cong(Array<U32> & U32, D.Inf, r => P.st_put(r, ip, n, Arr.AR.toArr(t), cap, at, last), Words.byte_at(Arr.AR.toArr(T0), ip), (Arr.AR.toArr(T0), b), eb),
    SR.of(T, e, F.Cf{{Ln.put(Arr.AR.toArr(t), at, b)}}, d, rs, (ip + 1 : U32), n, cap, (at + 1 : U32), last, Con{{b, os}},
      Lc.PUT(T, e, he, h2e, t, os, at, b, b, hat, Arr.BP.and.l(Arr.AR.perf(e, t), R.rep(T, e, t, os), h), Arr.BP.and.r(Arr.AR.perf(e, t), R.rep(T, e, t, os), h), hv, Nt.lt.k(1n, Pk.lenn(os), {DB}, hbo))))

# Exported: st_copy is k bytes of the input
def SC(k: Nat, {CTX}, {POS("Nat.add(k, I)", "Nat.add(k, Pk.lenn(os))")}, -x: D.Inf, r: {SR("x", "ip", "at", "os")}) -> {SR("P.st_copy(k, x)", "So.posc(k, ip)", "So.posc(k, at)", "So.scp(k, os, rs, I)")}:
  match k:
    case 0n:
      r
    case 1n+(+p):
      match r:
        case (+t, +r1):
          match r1:
            case (+q, +h):
              +hbi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+I), {BD}), Nat.is_lt(1n+Nat.add(p, I), {BD}), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, {BD}), Nat.add(p, 1n+I), 1n+Nat.add(p, I), Arr.C4.Nat.add_succ(p, I)), hbi)
              +hbo2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+Pk.lenn(os)), {DB}), Nat.is_lt(1n+Nat.add(p, Pk.lenn(os)), {DB}), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, {DB}), Nat.add(p, 1n+Pk.lenn(os)), 1n+Nat.add(p, Pk.lenn(os)), Arr.C4.Nat.add_succ(p, Pk.lenn(os))), hbo)
              +hI1 = Nt.lt.addr(p, 1n+I, {BD}, hbi2)
              +ho1 = Nt.lt.addr(p, 1n+Pk.lenn(os), {DB}, hbo2)
              SR.tr(T, e, P.st_copy(1n+p, x), P.st_copy(p, {SB("t")}), d, rs, So.posc(1n+p, ip), n, cap, So.posc(1n+p, at), last, So.scp(1n+p, os, rs, I),
                Equal.cong(D.Inf, D.Inf, s => P.st_copy(1n+p, s), x, {INF("ip", "Arr.AR.toArr(t)", "at")}, q),
                SC(p, {CA}, Con{{Pk.Sp(rs, I), os}}, (ip + 1 : U32), (at + 1 : U32), 1n+I, Lk.succ.ok(d, h2, ip, I, hI, hI1), Lk.succ.ok(e, h2e, at, Pk.lenn(os), hat, Ll.BW(e, 1n+Pk.lenn(os), ho1)), hbi2, hbo2, {SB("t")}, S1({CA}, t, os, ip, at, I, hI, hat, hI1, ho1, h)))
""")
zz = "Word.zero(8n)"
X = ["x0", "x1", "x2", "x3"]
w4 = "+x0: Word(8n), +x1: Word(8n), +x2: Word(8n), +x3: Word(8n)"
BX = "By.b4(x0, x1, x2, x3)"
OS2 = f"Con{{{S4[1]}, Con{{{S4[0]}, os}}}}"
OS4 = f"Con{{{S4[3]}, Con{{{S4[2]}, {OS2}}}}}"
P2A = f"P.put2(P.put2(Arr.AR.toArr(t), at, {v1(V)}), (at + 2 : U32), {v2(V)})"
w(f"""
def or2(+a: U32, +b: U32, +x: Word(8n), +y: Word(8n), +ha: {{a == By.b4(x, {zz}, {zz}, {zz}) : U32}}, +hb: {{b == By.b4({zz}, {zz}, y, {zz}) : U32}}) -> {{U32.or(a, b) == By.b4(x, {zz}, y, {zz}) : U32}}:
  Equal.trans(U32, U32.or(a, b), U32.or(By.b4(x, {zz}, {zz}, {zz}), b), By.b4(x, {zz}, y, {zz}), Equal.cong(U32, U32, z => U32.or(z, b), a, By.b4(x, {zz}, {zz}, {zz}), ha),
    Equal.trans(U32, U32.or(By.b4(x, {zz}, {zz}, {zz}), b), U32.or(By.b4(x, {zz}, {zz}, {zz}), By.b4({zz}, {zz}, y, {zz})), By.b4(x, {zz}, y, {zz}), Equal.cong(U32, U32, z => U32.or(By.b4(x, {zz}, {zz}, {zz}), z), b, By.b4({zz}, {zz}, y, {zz}), hb), Lc.or.lohi(x, {zz}, {zz}, {zz}, {zz}, {zz}, y, {zz})))

# four bytes of a word as two pairs of lanes
law m1.c:
  for x0: Word(8n)
  for x1: Word(8n)
  for x2: Word(8n)
  for x3: Word(8n)
  {{U32.and(65280, {BX}) == By.b4({zz}, x1, {zz}, {zz}) : U32}}

def m1.c(x0, x1, x2, x3):
  match x0 x1 x2 x3:
    case {b8("a")} {b8("b")} {b8("c")} {b8("d")}:
      {{==}}

law m2.c:
  for x0: Word(8n)
  for x1: Word(8n)
  for x2: Word(8n)
  for x3: Word(8n)
  {{U32.and(16711680, {BX}) == By.b4({zz}, {zz}, x2, {zz}) : U32}}

def m2.c(x0, x1, x2, x3):
  match x0 x1 x2 x3:
    case {b8("a")} {b8("b")} {b8("c")} {b8("d")}:
      {{==}}

def sp02.c({w4}) -> {{{v1(BX)} == By.b4(x0, {zz}, x1, {zz}) : U32}}:
  +e1 = Equal.trans(U32, U32.and({BX}, 65280), U32.and(65280, {BX}), By.b4({zz}, x1, {zz}, {zz}), By.and_comm({BX}, 65280), m1.c(x0, x1, x2, x3))
  +e2 = Equal.trans(U32, U32.shln(U32.and({BX}, 65280), 8n), U32.shln(By.b4({zz}, x1, {zz}, {zz}), 8n), By.b4({zz}, {zz}, x1, {zz}), Equal.cong(U32, U32, z => U32.shln(z, 8n), U32.and({BX}, 65280), By.b4({zz}, x1, {zz}, {zz}), e1), By.shl8({zz}, x1, {zz}, {zz}))
  or2(U32.and({BX}, 255), U32.shln(U32.and({BX}, 65280), 8n), x0, x1, By.get0(x0, x1, x2, x3), e2)

def sp13.c({w4}) -> {{{v2(BX)} == By.b4(x2, {zz}, x3, {zz}) : U32}}:
  +S8 = By.b4(x1, x2, x3, {zz})
  +e1 = Equal.trans(U32, U32.and(U32.shrn({BX}, 8n), 16711680), U32.and(S8, 16711680), By.b4({zz}, {zz}, x3, {zz}), Equal.cong(U32, U32, z => U32.and(z, 16711680), U32.shrn({BX}, 8n), S8, By.shr8(x0, x1, x2, x3)), Equal.trans(U32, U32.and(S8, 16711680), U32.and(16711680, S8), By.b4({zz}, {zz}, x3, {zz}), By.and_comm(S8, 16711680), m2.c(x1, x2, x3, {zz})))
  or2(U32.and(U32.shrn({BX}, 16n), 255), U32.and(U32.shrn({BX}, 8n), 16711680), x2, x3, By.get2(x0, x1, x2, x3), e1)
""")
LV = lambda v, x, k: f"Equal.trans(U32, {v}, By.b4({x}, {zz}, {zz}, {zz}), {S4[k]}, %s, Equal.sym(U32, {S4[k]}, By.b4({B[k]}, {zz}, {zz}, {zz}), Oc.sp.b4(rs, {['', '1n+', '2n+', '3n+'][k]}I)))"
def half(fn, V4, a, b, lo):
    W4 = f"By.b4({B[a]}, {zz}, {B[b]}, {zz})"
    e0 = f"{fn}({', '.join(B)})"
    v = {"sp02.c": v1(V), "sp13.c": v2(V)}[fn]
    if lo:
        t = f"U32.and({v}, 65535)"
        g = f"Equal.trans(U32, {t}, U32.and({W4}, 65535), By.b4({B[a]}, {zz}, {zz}, {zz}), Equal.cong(U32, U32, z => U32.and(z, 65535), {v}, {W4}, {e0}), R.lo.b4({B[a]}, {zz}, {B[b]}, {zz}))"
        return LV(t, B[a], a) % g, t, a
    t = f"U32.shrn({v}, 16n)"
    g = f"Equal.trans(U32, {t}, U32.shrn({W4}, 16n), By.b4({B[b]}, {zz}, {zz}, {zz}), Equal.cong(U32, U32, z => U32.shrn(z, 16n), {v}, {W4}, {e0}), R.hi.b4({B[a]}, {zz}, {B[b]}, {zz}))"
    return LV(t, B[b], b) % g, t, b
def lk(fn, a, b, lo):
    pf, t, k = half(fn, None, a, b, lo)
    return f"LKB(T, hT, rs, {['', '1n+', '2n+', '3n+'][k]}I, {t}, {pf})"
PF = lambda t, os: f"Arr.BP.and.l(Arr.AR.perf(e, {t}), R.rep(T, e, {t}, {os}), h{'' if t == 't' else '1'})"
PR = PF
PR = lambda t, os: f"Arr.BP.and.r(Arr.AR.perf(e, {t}), R.rep(T, e, {t}, {os}), h{'' if t == 't' else '1'})"
w(f"""
# the word's second pair, after the first
def PUT4.b({CTX}, +t: Arr.D.BT, {POS("4n+I", "4n+Pk.lenn(os)")}, r: Lc.RS(T, e, F.Cf{{P.put2(Arr.AR.toArr(t), at, {v1(V)})}}, {OS2})) -> Lc.RS(T, e, F.Cf{{{P2A}}}, {OS4}):
  match r:
    case (+t1, +r1):
      match r1:
        case (+q, +h1):
          Lc.RS.eq(T, e, F.Cf{{{P2A}}}, F.Cf{{P.put2(Arr.AR.toArr(t1), (at + 2 : U32), {v2(V)})}}, {OS4}, Equal.cong(F.Cf, F.Cf, c => p2.c(c, (at + 2 : U32), {v2(V)}), F.Cf{{P.put2(Arr.AR.toArr(t), at, {v1(V)})}}, F.Cf{{Arr.AR.toArr(t1)}}, q),
            PUT2(T, e, he, h2e, t1, {OS2}, (at + 2 : U32), {v2(V)}, {S4[2]}, {S4[3]}, add2.ok(e, h2e, at, Pk.lenn(os), hat, Ll.BW(e, 2n+Pk.lenn(os), Nt.lt.addr(2n, 2n+Pk.lenn(os), {DB}, hbo))), {PF("t1", OS2)}, {PR("t1", OS2)},
              {lk("sp13.c", 2, 3, True)}, {lk("sp13.c", 2, 3, False)}, Nt.lt.k(1n, 3n+Pk.lenn(os), {DB}, hbo)))

# four bytes
def S4({CTX}, +t: Arr.D.BT, {POS("4n+I", "4n+Pk.lenn(os)")}, +h: {OK("t", "os")}) -> {SR(SW("t"), "(ip + 4 : U32)", "(at + 4 : U32)", "So.scp(4n, os, rs, I)")}:
  SR.tr(T, e, {SW("t")}, cinf(F.Cf{{{P2A}}}, {A}, (ip + 4 : U32), n, cap, (at + 4 : U32), last), d, rs, (ip + 4 : U32), n, cap, (at + 4 : U32), last, {OS4},
    Equal.cong(Array<U32> & U32, D.Inf, r => P.st_word(r, ip, n, Arr.AR.toArr(t), cap, at, last), Words.le32_at({A}, ip), ({A}, {V}), Ow.le.ok(d, hd, h2, rs, ip, I, hI, hl, hbi)),
    SR.of(T, e, F.Cf{{{P2A}}}, d, rs, (ip + 4 : U32), n, cap, (at + 4 : U32), last, {OS4},
      PUT4.b({CA}, t, os, ip, at, I, hI, hat, hbi, hbo,
        PUT2(T, e, he, h2e, t, os, at, {v1(V)}, {S4[0]}, {S4[1]}, hat, {PF("t", "os")}, {PR("t", "os")},
          {lk("sp02.c", 0, 1, True)}, {lk("sp02.c", 0, 1, False)}, Nt.lt.k(2n, 1n+Pk.lenn(os), {DB}, Nt.lt.k(1n, 3n+Pk.lenn(os), {DB}, hbo))))))

# Exported: st_words is 4 m bytes of the input
def SWS(m: Nat, {CTX}, {POS("Nat.add(Ob.dd(m), I)", "Nat.add(Ob.dd(m), Pk.lenn(os))")}, -x: D.Inf, r: {SR("x", "ip", "at", "os")}) -> {SR("P.st_words(m, x)", "So.posw(m, ip)", "So.posw(m, at)", "So.scp(Ob.dd(m), os, rs, I)")}:
  match m:
    case 0n:
      r
    case 1n+(+p):
      match r:
        case (+t, +r1):
          match r1:
            case (+q, +h):
              +os2 = So.scp(4n, os, rs, I)
              +hbi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), 4n+I), {BD}), Nat.is_lt(4n+Nat.add(Ob.dd(p), I), {BD}), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, {BD}), Nat.add(Ob.dd(p), 4n+I), 4n+Nat.add(Ob.dd(p), I), Oc.add4s(Ob.dd(p), I)), hbi)
              +hbo2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), 4n+Pk.lenn(os)), {DB}), Nat.is_lt(4n+Nat.add(Ob.dd(p), Pk.lenn(os)), {DB}), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, {DB}), Nat.add(Ob.dd(p), 4n+Pk.lenn(os)), 4n+Nat.add(Ob.dd(p), Pk.lenn(os)), Oc.add4s(Ob.dd(p), Pk.lenn(os))), hbo)
              +hI4 = Nt.lt.addr(Ob.dd(p), 4n+I, {BD}, hbi2)
              +ho4 = Nt.lt.addr(Ob.dd(p), 4n+Pk.lenn(os), {DB}, hbo2)
              SR.tr(T, e, P.st_words(1n+p, x), P.st_words(p, {SW("t")}), d, rs, So.posw(1n+p, ip), n, cap, So.posw(1n+p, at), last, So.scp(Ob.dd(1n+p), os, rs, I),
                Equal.cong(D.Inf, D.Inf, s => P.st_words(1n+p, s), x, {INF("ip", "Arr.AR.toArr(t)", "at")}, q),
                SWS(p, {CA}, os2, (ip + 4 : U32), (at + 4 : U32), 4n+I, Oc.add4.ok(d, h2, ip, I, hI, hI4), Oc.add4.ok(e, h2e, at, Pk.lenn(os), hat, Ll.BW(e, 4n+Pk.lenn(os), ho4)), hbi2, hbo2, {SW("t")}, S4({CA}, t, os, ip, at, I, hI, hat, hI4, ho4, h)))
""")

M3 = "U32.to_nat(U32.and(m, 3))"
MW = "U32.to_nat(U32.shrn(m, 2n))"
IN0 = "D.Inf{D.Br{%s, ip, n, 0, 0}, Arr.AR.toArr(G), cap, at, last}" % A
XT = f"P.st_copy({M3}, P.st_words({MW}, {IN0}))"
ip2 = f"So.posc({M3}, So.posw({MW}, ip))"
at2 = f"So.posc({M3}, So.posw({MW}, at))"
w(f"""
# Exported: ws_run's copy of m bytes
def TAIL({CTX}, +G: Arr.D.BT, +m: U32, +L: Nat, +hL: {{{U}(m) == L : Nat}}, {POS("Nat.add(L, I)", "Nat.add(L, Pk.lenn(os))")}, +hG: {OK("G", "os")}) -> {SR(XT, ip2, at2, "So.scp(L, os, rs, I)")}:
  +nw = {MW}
  +k = {M3}
  +DD = Ob.dd({MW})
  +Eq = So.lenE(m, L, hL)
  +bi = So.bnd.split(DD, k, L, I, {BD}, Eq, hbi)
  +bo = So.bnd.split(DD, k, L, Pk.lenn(os), {DB}, Eq, hbo)
  +hbw = Nt.lt.addr(k, Nat.add(DD, I), {BD}, bi)
  +hbwo = Nt.lt.addr(k, Nat.add(DD, Pk.lenn(os)), {DB}, bo)
  +os1 = So.scp(DD, os, rs, I)
  +ln1 = So.lenn.scp(DD, os, rs, I)
  +hat1 = Equal.trans(Nat, {U}(So.posw(nw, at)), Nat.add(DD, Pk.lenn(os)), Pk.lenn(os1), So.posw.nat(nw, e, h2e, at, Pk.lenn(os), hat, Ll.BW(e, Nat.add(DD, Pk.lenn(os)), hbwo)), Equal.sym(Nat, Pk.lenn(os1), Nat.add(DD, Pk.lenn(os)), ln1))
  +bo1 = Equal.trans(Bool, Nat.is_lt(Nat.add(k, Pk.lenn(os1)), {DB}), Nat.is_lt(Nat.add(k, Nat.add(DD, Pk.lenn(os))), {DB}), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(k, z), {DB}), Pk.lenn(os1), Nat.add(DD, Pk.lenn(os)), ln1), bo)
  +el = Equal.trans(List<&2, U32>, So.scp(k, os1, rs, Nat.add(DD, I)), So.scp(Nat.add(DD, k), os, rs, I), So.scp(L, os, rs, I), Equal.sym(List<&2, U32>, So.scp(Nat.add(DD, k), os, rs, I), So.scp(k, os1, rs, Nat.add(DD, I)), So.scp.add(DD, k, os, rs, I)), Equal.cong(Nat, List<&2, U32>, z => So.scp(z, os, rs, I), Nat.add(DD, k), L, Eq))
  %el : {SR(XT, ip2, at2, "_")}
  SC({M3}, {CA}, So.scp(Ob.dd({MW}), os, rs, I), So.posw({MW}, ip), So.posw({MW}, at), Nat.add(Ob.dd({MW}), I), So.posw.nat(nw, d, h2, ip, I, hI, hbw), hat1, bi, bo1, P.st_words({MW}, {IN0}),
    SWS({MW}, {CA}, os, ip, at, I, hI, hat, hbw, hbwo, {IN0}, (G, ({{==}}, hG))))

# Exported: a stored slice of m bytes
def WS.of(-x: D.Inf, {SRT % "+left: U32"}, r: {SR("x", "ip", "at", "os")}) -> Sigma<&2, &2, Arr.D.BT, t => Sigma<&2, &2, {{W.ws_of(x, left) == W.wh_go(U32.is_eq(left, 0), D.Br{{{A}, ip, n, 0, 0}}, Arr.AR.toArr(t), at, left, last) : W.Wz}}, _ => {OK("t", "os")}>>:
  match r:
    case (+t, +r1):
      match r1:
        case (+q, +h):
          (t, (Equal.cong(D.Inf, W.Wz, y => W.ws_of(y, left), x, {INF("ip", "Arr.AR.toArr(t)", "at")}, q), h))
""")
body = "".join(out)
sys.stdout = open(sys.argv[1], "w")
sys.stdout.write(body)
