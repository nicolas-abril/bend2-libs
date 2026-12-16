# The window decoder's dynamic-header checks (window.bend's wd_cl, wd_end,
# wd_kl, with deflate.bend's code_ok and rl_loopc) pass on a well-formed
# header: code_ok of an array mirroring a usable code (hvalid) is True
# (KO); the checked run-length loop ends with i == n (wrl.bend's RLLc.n,
# read here by dl_ieq) and then wd_end goes on to the tables (WEND); its
# first length state, prev 16, is never read when the run-length tokens
# do not open with a repeat (stream.bend's r16: R16A, R16S).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./hcnt.bend as K
import ./hufflens.bend as Hl
import ./cs2.bend as C2
import ./reader.bend as Rd
import ./header.bend as Hh
import ./hdyn.bend as Hd
import ./lzt.bend as Lz
import ../deflate.bend as D
import ../window.bend as W
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Small facts
# -----------

# U32.is_le as Nat.is_le of the values
def ule(+a: U32, +b: U32) -> {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.sym(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), U32.is_le(a, b), Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

# two U32s of the same value are equal
def ueq.nat(+a: U32, +b: U32, +N: Nat, +ha: {U32.to_nat(a) == N : Nat}, +hb: {U32.to_nat(b) == N : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  +e = Nt.uinj(a, b, Equal.trans(Nat, U32.to_nat(a), N, U32.to_nat(b), ha, Equal.sym(Nat, U32.to_nat(b), N, hb)))
  Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(a, a), True{}, Equal.cong(U32, Bool, z => U32.is_eq(a, z), b, a, Equal.sym(U32, a, b, e)), Nt.ueqr(a))

# Kraft terms
# -----------

# ko_term of a length L <= 15 is its Kraft term (cs2's kone.go)
def KT(+h: U32, +L: Nat, +hL: {U32.to_nat(h) == L : Nat}, +hle: {Nat.is_le(L, 15n) == True{} : Bool}) -> {U32.to_nat(D.ko_term(h)) == Hl.kterm(L) : Nat}:
  match L:
    case 0n:
      +e0 = Nt.uinj(h, 0, hL)
      Equal.cong(U32, Nat, u => U32.to_nat(D.ko_term(u)), h, 0, e0)
    case 1n+(+m):
      +hz = Equal.trans(Bool, U32.is_eq(h, 0), Nat.is_eq(U32.to_nat(h), 0n), False{}, C2.ueqn(h, 0), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U32.to_nat(h), 1n+m, hL))
      +e1 = Equal.cong(Bool, U32, z => D.pick(z, 0, U32.shrn(32768, U32.to_nat(h))), U32.is_eq(h, 0), False{}, hz)
      +eh = Nt.hfl(h, 1n+m, hL)
      +e2 = Equal.trans(U32, U32.shrn(32768, U32.to_nat(h)), U32.shrn(32768, 1n+m), U32.shln(1, U32.to_nat((15 - h : U32))),
        Equal.cong(Nat, U32, z => U32.shrn(32768, z), U32.to_nat(h), 1n+m, hL),
        Equal.trans(U32, U32.shrn(32768, 1n+m), U32.shln(1, U32.to_nat((15 - U32.from_nat(1n+m) : U32))), U32.shln(1, U32.to_nat((15 - h : U32))), C2.kw(1n+m, hle),
          Equal.cong(U32, U32, u => U32.shln(1, U32.to_nat((15 - u : U32))), U32.from_nat(1n+m), h, eh)))
      Equal.trans(Nat, U32.to_nat(D.ko_term(h)), U32.to_nat(U32.shln(1, U32.to_nat((15 - h : U32)))), Hl.kterm(1n+m),
        Equal.cong(U32, Nat, u => U32.to_nat(u), D.ko_term(h), U32.shln(1, U32.to_nat((15 - h : U32))), Equal.trans(U32, D.ko_term(h), U32.shrn(32768, U32.to_nat(h)), U32.shln(1, U32.to_nat((15 - h : U32))), e1, e2)),
        Hl.TMn(h, 1n+m, hL, {==}, hle))

# the sum ko_loop makes of the lengths xs, from kr
def kacc(+xs: List<&2, Nat>, +kr: U32) -> U32:
  match xs:
    case Nil{}:
      kr
    case Con{+h, +t}:
      kacc(t, (kr + D.ko_term(U32.from_nat(h)) : U32))

# kacc's value: the Kraft terms' sum, while it stays below 2^32
def KON(+xs: List<&2, Nat>, +hl: {S.all_le15(xs) == True{} : Bool}, +kr: U32, +Kn: Nat, +hK: {U32.to_nat(kr) == Kn : Nat}, +hb: {Nat.is_lt(Nat.add(Kn, S.kraft_go(xs)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(kacc(xs, kr)) == Nat.add(Kn, S.kraft_go(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.trans(Nat, U32.to_nat(kr), Kn, Nat.add(Kn, 0n), hK, Equal.sym(Nat, Nat.add(Kn, 0n), Kn, Arr.C4.Nat.add_zero(Kn)))
    case Con{+h, +t}:
      +hle = Arr.BP.and.l(Nat.is_le(h, 15n), S.all_le15(t), hl)
      +ht = Arr.BP.and.r(Nat.is_le(h, 15n), S.all_le15(t), hl)
      +UP = Arr.C4.Nat.up(32n, 1n)
      +kh = U32.from_nat(h)
      +ef = Rd.fn.ok(h, Nt.le.lt(h, 15n, 17n, K.le.lt(h, 15n, hle), {==}))
      +ekt = KT(kh, h, ef, hle)
      +kt = Hl.kterm(h)
      +kg = S.kraft_go(t)
      +ekg = Hl.kg(h, t)
      +hb1 = Nt.lt.rw(Nat.add(Nat.add(Kn, kt), kg), Nat.add(Kn, Nat.add(kt, kg)), UP, Arr.C4.Nat.add_assoc(Kn, kt, kg),
        Nt.lt.rw(Nat.add(Kn, Nat.add(kt, kg)), Nat.add(Kn, S.kraft_go(Con{h, t})), UP, Equal.cong(Nat, Nat, z => Nat.add(Kn, z), Nat.add(kt, kg), S.kraft_go(Con{h, t}), Equal.sym(Nat, S.kraft_go(Con{h, t}), Nat.add(kt, kg), ekg)), hb))
      +hb2 = Arr.V.Lt.mono(Nat.add(Kn, kt), kg, UP, hb1)
      +S1 = Nat.add(U32.to_nat(kr), U32.to_nat(D.ko_term(kh)))
      +eS = Equal.trans(Nat, S1, Nat.add(Kn, U32.to_nat(D.ko_term(kh))), Nat.add(Kn, kt),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(D.ko_term(kh))), U32.to_nat(kr), Kn, hK),
        Equal.cong(Nat, Nat, z => Nat.add(Kn, z), U32.to_nat(D.ko_term(kh)), kt, ekt))
      +eK2 = Equal.trans(Nat, U32.to_nat((kr + D.ko_term(kh) : U32)), S1, Nat.add(Kn, kt), Arr.BP.U.add(kr, D.ko_term(kh), Nt.lt.rw(S1, Nat.add(Kn, kt), UP, eS, hb2)), eS)
      +ih = KON(t, ht, (kr + D.ko_term(kh) : U32), Nat.add(Kn, kt), eK2, hb1)
      Equal.trans(Nat, U32.to_nat(kacc(t, (kr + D.ko_term(kh) : U32))), Nat.add(Nat.add(Kn, kt), kg), Nat.add(Kn, S.kraft_go(Con{h, t})), ih,
        Equal.trans(Nat, Nat.add(Nat.add(Kn, kt), kg), Nat.add(Kn, Nat.add(kt, kg)), Nat.add(Kn, S.kraft_go(Con{h, t})), Arr.C4.Nat.add_assoc(Kn, kt, kg),
          Equal.cong(Nat, Nat, z => Nat.add(Kn, z), Nat.add(kt, kg), S.kraft_go(Con{h, t}), Equal.sym(Nat, S.kraft_go(Con{h, t}), Nat.add(kt, kg), ekg))))

# ko_loop over the lengths k.. of a mirrored array (hcnt's CL): their
# Kraft terms added, every one at most 15
def KOL(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +rest: List<&2, Nat>, +k: Nat, +i: U32, +hi: {U32.to_nat(i) == k : Nat}, +hm: {K.mirr(dl, Lt, rest, k) == True{} : Bool}, +hl: {S.all_le15(rest) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(k, S.lenl(rest)), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +kr: U32) -> {D.ko_loop(S.lenl(rest), D.Ko{Arr.AR.toArr(Lt), kr, True{}}, i) == D.Ko{Arr.AR.toArr(Lt), kacc(rest, kr), True{}} : D.Ko}:
  match rest:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hkm = K.lt.of.add(k, S.lenl(t), Arr.AR.P2(dl), hb)
      +hk = Arr.V.Lt.mono(k, S.lenl(t), Arr.AR.P2(dl), hkm)
      +hi2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Arr.AR.P2(dl)), Nat.is_lt(k, Arr.AR.P2(dl)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(dl)), U32.to_nat(i), k, hi), hk)
      +v = Arr.AR.A.at(dl, Lt, U32.to_nat(i))
      +ev = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(Arr.AR.A.at(dl, Lt, k)), h, Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(dl, Lt, z)), U32.to_nat(i), k, hi), K.mirr.hd(dl, Lt, h, t, k, hm))
      +hle = Arr.BP.and.l(Nat.is_le(h, 15n), S.all_le15(t), hl)
      +e15 = Equal.trans(Bool, U32.is_le(v, 15), Nat.is_le(U32.to_nat(v), 15n), True{}, ule(v, 15), Equal.trans(Bool, Nat.is_le(U32.to_nat(v), 15n), Nat.is_le(h, 15n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 15n), U32.to_nat(v), h, ev), hle))
      +evh = Equal.sym(U32, U32.from_nat(h), v, Nt.hfl(v, h, ev))
      +g1 = Arr.AR.get.ok(dl, Arr.AR.toArr(Lt), Lt, {==}, hp, hd, i, hi2)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+k, S.lenl(t)), 1n+Arr.AR.P2(dl)), Nat.is_lt(Nat.add(k, S.lenl(t)), Arr.AR.P2(dl)), True{}, {==}, hkm)
      +kr2 = (kr + D.ko_term(U32.from_nat(h)) : U32)
      +ih = KOL(dl, hd, Lt, hp, t, 1n+k, (i + 1 : U32), K.inc(dl, hd, i, k, hi, hk), K.mirr.tl(dl, Lt, h, t, k, hm), Arr.BP.and.r(Nat.is_le(h, 15n), S.all_le15(t), hl), hb2, kr2)
      L0 : D.Ko = D.ko_loop(S.lenl(t), D.ko_at(Array.get(U32, Arr.AR.toArr(Lt), i), kr, True{}), (i + 1 : U32))
      L1 : D.Ko = D.ko_loop(S.lenl(t), D.Ko{Arr.AR.toArr(Lt), (kr + D.ko_term(v) : U32), U32.is_le(v, 15)}, (i + 1 : U32))
      L2 : D.Ko = D.ko_loop(S.lenl(t), D.Ko{Arr.AR.toArr(Lt), (kr + D.ko_term(v) : U32), True{}}, (i + 1 : U32))
      L3 : D.Ko = D.ko_loop(S.lenl(t), D.Ko{Arr.AR.toArr(Lt), kr2, True{}}, (i + 1 : U32))
      R : D.Ko = D.Ko{Arr.AR.toArr(Lt), kacc(t, kr2), True{}}
      Equal.trans(D.Ko, L0, L1, R, Equal.cong(Array<U32> & U32, D.Ko, r => D.ko_loop(S.lenl(t), D.ko_at(r, kr, True{}), (i + 1 : U32)), Array.get(U32, Arr.AR.toArr(Lt), i), (Arr.AR.toArr(Lt), v), g1),
        Equal.trans(D.Ko, L1, L2, R, Equal.cong(Bool, D.Ko, c => D.ko_loop(S.lenl(t), D.Ko{Arr.AR.toArr(Lt), (kr + D.ko_term(v) : U32), c}, (i + 1 : U32)), U32.is_le(v, 15), True{}, e15),
          Equal.trans(D.Ko, L2, L3, R, Equal.cong(U32, D.Ko, u => D.ko_loop(S.lenl(t), D.Ko{Arr.AR.toArr(Lt), (kr + D.ko_term(u) : U32), True{}}, (i + 1 : U32)), v, U32.from_nat(h), evh), ih)))

# Exported: code_ok of an array mirroring a usable code of n lengths
def KO(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hb: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +nU: U32, +hn: {U32.to_nat(nU) == S.lenl(l) : Nat}) -> {D.code_ok(Arr.AR.toArr(Lt), nU) == (Arr.AR.toArr(Lt), True{}) : Array<U32> & Bool}:
  +hl = Arr.BP.and.l(S.all_le15(l), Nat.is_le(S.kraft_go(l), P), hv)
  +hk = Arr.BP.and.r(S.all_le15(l), Nat.is_le(S.kraft_go(l), P), hv)
  +KG = S.kraft_go(l)
  +eP2 = Hl.e32768(P, eP)
  +hPu = Nt.lt.rw(P, U32.to_nat(32768), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, U32.to_nat(32768), P, eP2), Lz.u32.lt(32768))
  +hku = Nt.le.lt(KG, P, Arr.C4.Nat.up(32n, 1n), K.le.lt(KG, P, hk), hPu)
  +eN = KON(l, hl, 0, 0n, {==}, Nt.lt.rw(Nat.add(0n, KG), KG, Arr.C4.Nat.up(32n, 1n), {==}, hku))
  +hle = Equal.trans(Bool, U32.is_le(kacc(l, 0), 32768), Nat.is_le(U32.to_nat(kacc(l, 0)), U32.to_nat(32768)), True{}, ule(kacc(l, 0), 32768),
    Equal.trans(Bool, Nat.is_le(U32.to_nat(kacc(l, 0)), U32.to_nat(32768)), Nat.is_le(KG, U32.to_nat(32768)), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(32768)), U32.to_nat(kacc(l, 0)), KG, eN),
      Equal.trans(Bool, Nat.is_le(KG, U32.to_nat(32768)), Nat.is_le(KG, P), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(KG, z), U32.to_nat(32768), P, eP2), hk)))
  +kl = KOL(dl, hd, Lt, hp, l, 0n, 0, {==}, hm, hl, hb, 0)
  L0 : Array<U32> & Bool = D.ko_end(D.ko_loop(U32.to_nat(nU), D.Ko{Arr.AR.toArr(Lt), 0, True{}}, 0))
  L1 : Array<U32> & Bool = D.ko_end(D.ko_loop(S.lenl(l), D.Ko{Arr.AR.toArr(Lt), 0, True{}}, 0))
  L2 : Array<U32> & Bool = (Arr.AR.toArr(Lt), U32.is_le(kacc(l, 0), 32768))
  Equal.trans(Array<U32> & Bool, L0, L1, (Arr.AR.toArr(Lt), True{}), Equal.cong(Nat, Array<U32> & Bool, z => D.ko_end(D.ko_loop(z, D.Ko{Arr.AR.toArr(Lt), 0, True{}}, 0)), U32.to_nat(nU), S.lenl(l), hn),
    Equal.trans(Array<U32> & Bool, L1, L2, (Arr.AR.toArr(Lt), True{}), Equal.cong(D.Ko, Array<U32> & Bool, x => D.ko_end(x), D.ko_loop(S.lenl(l), D.Ko{Arr.AR.toArr(Lt), 0, True{}}, 0), D.Ko{Arr.AR.toArr(Lt), kacc(l, 0), True{}}, kl),
      Equal.cong(Bool, Array<U32> & Bool, c => (Arr.AR.toArr(Lt), c), U32.is_le(kacc(l, 0), 32768), True{}, hle)))

# The run-length loop
# -------------------

# the checked loop's end: i == n
def dl_ieq(st: D.Dl) -> Bool:
  match st:
    case D.Dl{dy, h, +more}:
      match dy:
        case D.Dy{br, lens, +i, +n, +prev}:
          U32.is_eq(i, n)

# a finished checked loop stays finished
def rlstopc(p: Nat, -dy: D.Dy, -h: D.Huf) -> {D.rl_loopc(p, D.Dl{dy, h, False{}}) == D.Dl{dy, h, False{}} : D.Dl}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

# Exported: a loop that ended with i == n gives wd_end the reader and the
# lengths (wd_tables)
def WEND(st: D.Dl, -b: D.Br, -ls: Array<U32>, +he: {D.dy_lens(st) == (b, ls) : D.Br & Array<U32>}, +hq: {dl_ieq(st) == True{} : Bool}, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_end(st, nlit, ndist, out, pos, last) == W.wd_tables((b, ls), nlit, ndist, out, pos, last) : W.Wz}:
  match st:
    case D.Dl{dy, h, +more}:
      match dy:
        case D.Dy{br, lens, +i, +n, +prev}:
          Equal.trans(W.Wz, W.wd_endc(U32.is_eq(i, n), br, lens, nlit, ndist, out, pos, last), W.wd_endc(True{}, br, lens, nlit, ndist, out, pos, last), W.wd_tables((b, ls), nlit, ndist, out, pos, last),
            Equal.cong(Bool, W.Wz, c => W.wd_endc(c, br, lens, nlit, ndist, out, pos, last), U32.is_eq(i, n), True{}, hq),
            Equal.cong(D.Br & Array<U32>, W.Wz, r => W.wd_tables(r, nlit, ndist, out, pos, last), (br, lens), (b, ls), he))

# The first length state
# ----------------------

# rldA's and rlS's step on a token (s, x), the repeat-16 test c and prev p
def eA(+s: U32, +x: U32, +q: List<&2, St.Rt>, +c: Bool, +p: U32) -> List<&2, U32>:
  Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, Hd.rldA(Hd.ann(q), s)}, Bool.pick(List<&2, U32>, c, Hh.napp(Hh.rep(U32.to_nat((3 + x : U32)), p), Hd.rldA(Hd.ann(q), p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), Hh.napp(Hh.rep(U32.to_nat((3 + x : U32)), 0), Hd.rldA(Hd.ann(q), 0)), Hh.napp(Hh.rep(U32.to_nat((11 + x : U32)), 0), Hd.rldA(Hd.ann(q), 0)))))

def eS(+s: U32, +x: U32, +q: List<&2, St.Rt>, +ls: List<&2, U32>, +c: Bool, +p: U32) -> List<&2, U32>:
  Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Hd.rlS(Hd.ann(q), Con{s, ls}, s), Bool.pick(List<&2, U32>, c, Hd.rlS(Hd.ann(q), Hh.fill(U32.to_nat((3 + x : U32)), p, ls), p), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), Hd.rlS(Hd.ann(q), Hh.fill(U32.to_nat((3 + x : U32)), 0, ls), 0), Hd.rlS(Hd.ann(q), Hh.fill(U32.to_nat((11 + x : U32)), 0, ls), 0))))

# Exported: a first token no repeat leaves prev unread: the lengths
def R16A(+rle: List<&2, St.Rt>, +h: {St.r16(rle) == True{} : Bool}) -> {Hd.rldA(Hd.ann(rle), 16) == Hd.rldA(Hd.ann(rle), 0) : List<&2, U32>}:
  match rle:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.Rt{+s, +x}:
          +hc = Hl.not.t(U32.is_eq(s, 16), h)
          Equal.trans(List<&2, U32>, eA(s, x, q, U32.is_eq(s, 16), 16), eA(s, x, q, False{}, 16), eA(s, x, q, U32.is_eq(s, 16), 0),
            Equal.cong(Bool, List<&2, U32>, c => eA(s, x, q, c, 16), U32.is_eq(s, 16), False{}, hc),
            Equal.sym(List<&2, U32>, eA(s, x, q, U32.is_eq(s, 16), 0), eA(s, x, q, False{}, 0), Equal.cong(Bool, List<&2, U32>, c => eA(s, x, q, c, 0), U32.is_eq(s, 16), False{}, hc)))

# ... and the lengths array's contents
def R16S(+rle: List<&2, St.Rt>, +h: {St.r16(rle) == True{} : Bool}, +ls: List<&2, U32>) -> {Hd.rlS(Hd.ann(rle), ls, 16) == Hd.rlS(Hd.ann(rle), ls, 0) : List<&2, U32>}:
  match rle:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.Rt{+s, +x}:
          +hc = Hl.not.t(U32.is_eq(s, 16), h)
          Equal.trans(List<&2, U32>, eS(s, x, q, ls, U32.is_eq(s, 16), 16), eS(s, x, q, ls, False{}, 16), eS(s, x, q, ls, U32.is_eq(s, 16), 0),
            Equal.cong(Bool, List<&2, U32>, c => eS(s, x, q, ls, c, 16), U32.is_eq(s, 16), False{}, hc),
            Equal.sym(List<&2, U32>, eS(s, x, q, ls, U32.is_eq(s, 16), 0), eS(s, x, q, ls, False{}, 0), Equal.cong(Bool, List<&2, U32>, c => eS(s, x, q, ls, c, 0), U32.is_eq(s, 16), False{}, hc)))
