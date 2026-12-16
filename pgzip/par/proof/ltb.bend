# What the literal/length tables hold, whatever code lengths they are made
# from (the input need not be DEFLATE data): a length of one or more in
# every entry that stands for one. A copy then writes at least a lane, and
# the count of words it makes does not run below zero. Written by
# gen_lreg.py from ltb.in.
# - TA: an array's values all pass a test: K0 none, KS the symbols by code
#   (mapped by rich when read), KF the fast table's entries.
# - HK: a code's tables; RICHB: rich_build's, FIXB: fixed_rich's; RDEC: a
#   symbol decoded with them (GL), the tables as they were.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/bits.bend as Bits
import ../../../proof-kit/gget.bend as Gg
import ../../../deflate/proof/lzs.bend as Lz
import ../../../deflate/proof/hrich.bend as Hr
import ../../../deflate/proof/fout.bend as Fo
import ../../../proof-kit/lists.bend as Lk
import ../../../deflate/deflate.bend as D

# both
def And(A: Data, B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

type Kd is Data:
  K0{}
  KS{}
  KF{}

# a payload is a literal, the end of block, or a length that is not 0
def GL(+p: U32) -> Bool:
  Bool.or(U32.is_lt(p, 256), Bool.or(U32.is_eq(p, 256), Bool.not(U32.is_eq(U32.and(p, 511), 0))))

# what the fast loop asks of an entry
def GF(+e: U32) -> Bool:
  Bool.or(Bool.not(U32.is_lt(e, 2147483648)), Bool.or(U32.is_lt(e, 4096), Bool.or(U32.is_eq(U32.shrn(e, 4n), 256), Bool.not(U32.is_eq(U32.and(U32.shrn(e, 4n), 511), 0)))))

# what the decoder on it asks
def GH(+e: U32) -> Bool:
  Bool.or(Bool.not(U32.is_eq(U32.shrn(e, 31n), 0)), GL(U32.shrn(e, 4n)))

def pk(k: Kd, +v: U32) -> Bool:
  match k:
    case K0{}:
      True{}
    case KS{}:
      GL(D.rich(False{}, v))
    case KF{}:
      Bool.and(GF(v), GH(v))

def allt(+k: Kd, t: Arr.D.BT) -> Bool:
  match t:
    case Arr.BTL{+v}:
      pk(k, v)
    case Arr.BTN{l, r}:
      Bool.and(allt(k, l), allt(k, r))

type TA<-k: Kd, -a: Array<U32>> is Data:
  TA{t: Arr.D.BT, q: {Arr.AR.toArr(t) == a : Array<U32>}, h: {allt(k, t) == True{} : Bool}}

def GA(+k: Kd, r: Array<U32> & U32) -> Data:
  match r:
    case (a, +v):
      And(TA<k, a>, {pk(k, v) == True{} : Bool})

# Reads and writes
# ----------------

def all0(t: Arr.D.BT) -> {allt(K0{}, t) == True{} : Bool}:
  match t:
    case Arr.BTL{+v}:
      {==}
    case Arr.BTN{+l, +r}:
      Arr.BP.and.mk(allt(K0{}, l), allt(K0{}, r), all0(l), all0(r))

def any1(-a: Array<U32>, s: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> TA<K0{}, a>:
  match s:
    case (+t, +q):
      TA{t, q, all0(t)}

# any array at all
def ANY(a: Array<U32>) -> TA<K0{}, a>:
  any1(a, Gg.TOFS(a))

def getp(t: Arr.D.BT, +k: Kd, +n: U32, +i: U32, z: Bool, +h: {allt(k, t) == True{} : Bool}) -> {pk(k, Arr.D.bt.get.go(t, n, i, z)) == True{} : Bool}:
  match t, z:
    case Arr.BTL{+v}, zz:
      h
    case Arr.BTN{+l, +r}, True{}:
      getp(l, k, U32.shr(n), i, U32.is_lt(i, U32.shr(U32.shr(n))), Arr.BP.and.l(allt(k, l), allt(k, r), h))
    case Arr.BTN{+l, +r}, False{}:
      +j = U32.sub(i, U32.shr(n))
      getp(r, k, U32.shr(n), j, U32.is_lt(j, U32.shr(U32.shr(n))), Arr.BP.and.r(allt(k, l), allt(k, r), h))

def GETA(+k: Kd, -a: Array<U32>, +i: U32, h: TA<k, a>) -> GA(k, Array.get(U32, a, i)):
  match h:
    case TA{+t, +q, +hl}:
      %q : GA(k, Array.get(U32, _, i))
      %Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)), Gg.gget(t, i)) : GA(k, _)
      +n = Arr.D.bt.size(t)
      +j = U32.and(i, U32.sub(n, 1))
      (TA{t, {==}, hl}, getp(t, k, n, j, U32.is_lt(j, U32.shr(n)), hl))

def swp(t: Arr.D.BT, +k: Kd, +n: U32, +i: U32, +v: U32, z: Bool, +hv: {pk(k, v) == True{} : Bool}, +h: {allt(k, t) == True{} : Bool}) -> {allt(k, Gg.bt.sw(t, n, i, v, z)) == True{} : Bool}:
  match t, z:
    case Arr.BTL{+x}, zz:
      hv
    case Arr.BTN{+l, +r}, True{}:
      Arr.BP.and.mk(allt(k, Gg.bt.sw(l, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n))))), allt(k, r), swp(l, k, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n))), hv, Arr.BP.and.l(allt(k, l), allt(k, r), h)), Arr.BP.and.r(allt(k, l), allt(k, r), h))
    case Arr.BTN{+l, +r}, False{}:
      +j = U32.sub(i, U32.shr(n))
      Arr.BP.and.mk(allt(k, l), allt(k, Gg.bt.sw(r, U32.shr(n), j, v, U32.is_lt(j, U32.shr(U32.shr(n))))), Arr.BP.and.l(allt(k, l), allt(k, r), h), swp(r, k, U32.shr(n), j, v, U32.is_lt(j, U32.shr(U32.shr(n))), hv, Arr.BP.and.r(allt(k, l), allt(k, r), h)))

def SETA(+k: Kd, -a: Array<U32>, +i: U32, +v: U32, +hv: {pk(k, v) == True{} : Bool}, h: TA<k, a>) -> TA<k, Array.set(U32, a, i, v)>:
  match h:
    case TA{+t, +q, +hl}:
      %q : TA<k, Array.set(U32, _, i, v)>
      %Equal.sym(Array<U32>, Array.set(U32, Arr.AR.toArr(t), i, v), Arr.AR.toArr(Gg.bset(t, i, v)), Gg.gset(t, i, v)) : TA<k, _>
      +n = Arr.D.bt.size(t)
      +j = U32.and(i, U32.sub(n, 1))
      TA{Gg.bset(t, i, v), {==}, swp(t, k, n, j, v, U32.is_lt(j, U32.shr(n)), hv, hl)}

def rept(n: Nat, +v: U32) -> Arr.D.BT:
  match n:
    case 0n:
      Arr.BTL{v}
    case 1n+(+p):
      Arr.BTN{rept(p, v), rept(p, v)}

def rept.ok(n: Nat, +v: U32) -> {Arr.AR.toArr(rept(n, v)) == Array.new(U32, n, v) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Array<U32>, Array<U32>, z => ANode{z, z}, Arr.AR.toArr(rept(p, v)), Array.new(U32, p, v), rept.ok(p, v))

def rept.all(n: Nat, +k: Kd, +v: U32, +h: {pk(k, v) == True{} : Bool}) -> {allt(k, rept(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      Arr.BP.and.mk(allt(k, rept(p, v)), allt(k, rept(p, v)), rept.all(p, k, v, h), rept.all(p, k, v, h))

def NEWA(+k: Kd, +n: Nat, +v: U32, +h: {pk(k, v) == True{} : Bool}) -> TA<k, Array.new(U32, n, v)>:
  TA{rept(n, v), rept.ok(n, v), rept.all(n, k, v, h)}

# The symbols
# -----------

# every symbol below 288, and its entry at every code length up to 11
def tabL(n: Nat, +i: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(p))), tabL(p, i))

def tabS(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(Bool.and(pk(KS{}, U32.from_nat(p)), tabL(12n, U32.from_nat(p))), tabS(p))


def getL.c(c: Bool, +p: Nat, +i: U32, +k: Nat, +hk: {Nat.is_lt(k, 1n+p) == True{} : Bool}, +hc: {Nat.is_lt(k, p) == c : Bool}, +hd: {pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(p))) == True{} : Bool}, ih: {Nat.is_lt(k, p) == True{} : Bool} -> {pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(k))) == True{} : Bool}) -> {pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(k))) == True{} : Bool}:
  match c:
    case True{}:
      ih(hc)
    case False{}:
      %Nt.antisym(p, k, Nt.le.nlt(k, p, hk), hc) : {pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(_))) == True{} : Bool}
      hd

def getL(n: Nat, +i: U32, +k: Nat, +hk: {Nat.is_lt(k, n) == True{} : Bool}, +h: {tabL(n, i) == True{} : Bool}) -> {pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(k))) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(k))) == True{} : Bool}, k, hk)
    case 1n+(+p):
      +e = U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(p))
      getL.c(Nat.is_lt(k, p), p, i, k, hk, {==}, Arr.BP.and.l(pk(KF{}, e), tabL(p, i), h), hl => getL(p, i, k, hl, Arr.BP.and.r(pk(KF{}, e), tabL(p, i), h)))

def getS.c(c: Bool, +p: Nat, +k: Nat, +hk: {Nat.is_lt(k, 1n+p) == True{} : Bool}, +hc: {Nat.is_lt(k, p) == c : Bool}, +hd: {Bool.and(pk(KS{}, U32.from_nat(p)), tabL(12n, U32.from_nat(p))) == True{} : Bool}, ih: {Nat.is_lt(k, p) == True{} : Bool} -> {Bool.and(pk(KS{}, U32.from_nat(k)), tabL(12n, U32.from_nat(k))) == True{} : Bool}) -> {Bool.and(pk(KS{}, U32.from_nat(k)), tabL(12n, U32.from_nat(k))) == True{} : Bool}:
  match c:
    case True{}:
      ih(hc)
    case False{}:
      %Nt.antisym(p, k, Nt.le.nlt(k, p, hk), hc) : {Bool.and(pk(KS{}, U32.from_nat(_)), tabL(12n, U32.from_nat(_))) == True{} : Bool}
      hd

def getS(n: Nat, +k: Nat, +hk: {Nat.is_lt(k, n) == True{} : Bool}, +h: {tabS(n) == True{} : Bool}) -> {Bool.and(pk(KS{}, U32.from_nat(k)), tabL(12n, U32.from_nat(k))) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({Bool.and(pk(KS{}, U32.from_nat(k)), tabL(12n, U32.from_nat(k))) == True{} : Bool}, k, hk)
    case 1n+(+p):
      +e = Bool.and(pk(KS{}, U32.from_nat(p)), tabL(12n, U32.from_nat(p)))
      getS.c(Nat.is_lt(k, p), p, k, hk, {==}, Arr.BP.and.l(e, tabS(p), h), hl => getS(p, k, hl, Arr.BP.and.r(e, tabS(p), h)))

def TABS() -> {tabS(288n) == True{} : Bool}:
  {==}


def SYM(+i: U32, +I: Nat, +hI: {U32.to_nat(i) == I : Nat}, +h: {Nat.is_lt(I, 288n) == True{} : Bool}) -> {Bool.and(pk(KS{}, i), tabL(12n, i)) == True{} : Bool}:
  %Nt.hfl(i, I, hI) : {Bool.and(pk(KS{}, _), tabL(12n, _)) == True{} : Bool}
  getS(288n, I, h, TABS())

def ENT1(kf: Bool, +i: U32, +l: U32, +g: {pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), l)) == True{} : Bool}) -> {pk(KF{}, D.tk_ent(D.tk_lit(kf), l, i)) == True{} : Bool}:
  match kf:
    case True{}:
      g
    case False{}:
      g

def ENT(kf: Bool, +i: U32, +I: Nat, +hI: {U32.to_nat(i) == I : Nat}, +h: {Nat.is_lt(I, 288n) == True{} : Bool}, +l: U32, +hl: {Nat.is_lt(U32.to_nat(l), 12n) == True{} : Bool}) -> {pk(KF{}, D.tk_ent(D.tk_lit(kf), l, i)) == True{} : Bool}:
  +g = getL(12n, i, U32.to_nat(l), hl, Arr.BP.and.r(pk(KS{}, i), tabL(12n, i), SYM(i, I, hI, h)))
  +g2 : {pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), l)) == True{} : Bool} = Equal.trans(Bool, pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), l)), pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), U32.from_nat(U32.to_nat(l)))), True{}, Equal.cong(U32, Bool, z => pk(KF{}, U32.or(U32.shln(D.rich(False{}, i), 4n), z)), l, U32.from_nat(U32.to_nat(l)), Equal.sym(U32, U32.from_nat(U32.to_nat(l)), l, Nt.fn.tn(l))), g)
  ENT1(kf, i, l, g2)

# the next index
def nxi(+i: U32, +I: Nat, +hI: {U32.to_nat(i) == I : Nat}, +p: Nat, +h: {Nat.is_lt(Nat.add(1n+p, I), 289n) == True{} : Bool}) -> {U32.to_nat((i + 1 : U32)) == 1n+I : Nat}:
  Fo.UA1(9n, {==}, i, I, hI, Nt.ltB(1n+I, 288n, Lk.Bd(9n), Nt.le.trans(1n+I, 1n+Nat.add(p, I), 288n, Nt.le.addl(p, I), h), {==}))

def nxh(+p: Nat, +I: Nat, +h: {Nat.is_lt(Nat.add(1n+p, I), 289n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(p, 1n+I), 289n) == True{} : Bool}:
  Nt.lt.rw(Nat.add(p, 1n+I), 1n+Nat.add(p, I), 289n, Arr.C4.Nat.add_succ(p, I), h)

def lt288(+p: Nat, +I: Nat, +h: {Nat.is_lt(Nat.add(1n+p, I), 289n) == True{} : Bool}) -> {Nat.is_lt(I, 288n) == True{} : Bool}:
  Nt.le.trans(1n+I, 1n+Nat.add(p, I), 288n, Nt.le.addl(p, I), h)

# The symbols by code
# -------------------

def PL(st: D.Pl) -> Data:
  match st:
    case D.Pl{lens, offs, sym}:
      And(TA<K0{}, lens>, And(TA<K0{}, offs>, TA<KS{}, sym>))

def pldo(lens: Array<U32>, +l: U32, +i: U32, sym: Array<U32>, ro: Array<U32> & U32, +hi: {pk(KS{}, i) == True{} : Bool}, +h: TA<KS{}, sym>) -> PL(D.place_do(lens, l, i, sym, ro)):
  match ro:
    case (offs, +o):
      (ANY(lens), ANY(Array.set(U32, offs, l, (o + 1 : U32))), SETA(KS{}, sym, o, i, hi, h))

def plskip(lens: Array<U32>, -sym: Array<U32>, ro: Array<U32> & U32, +h: TA<KS{}, sym>) -> PL(D.place_skip(lens, sym, ro)):
  match ro:
    case (offs, +o):
      (ANY(lens), ANY(offs), h)

def plput(live: Bool, lens: Array<U32>, +l: U32, +i: U32, sym: Array<U32>, ro: Array<U32> & U32, +hi: {pk(KS{}, i) == True{} : Bool}, +h: TA<KS{}, sym>) -> PL(D.place_put(lens, l, i, sym, ro, live)):
  match live:
    case True{}:
      pldo(lens, l, i, sym, ro, hi, h)
    case False{}:
      plskip(lens, sym, ro, h)

def plat(rl: Array<U32> & U32, offs: Array<U32>, sym: Array<U32>, +i: U32, +hi: {pk(KS{}, i) == True{} : Bool}, +h: TA<KS{}, sym>) -> PL(D.place_at(rl, offs, sym, i)):
  match rl:
    case (lens, +l):
      plput(U32.is_ne(l, 0), lens, l, i, sym, Array.get(U32, offs, l), hi, h)

def PLACE(n: Nat, st: D.Pl, +i: U32, +I: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hb: {Nat.is_lt(Nat.add(n, I), 289n) == True{} : Bool}, h: PL(st)) -> PL(D.place_loop(n, st, i)):
  match n, st, h:
    case 0n, D.Pl{lens, offs, sym}, hh:
      hh
    case 1n+(+p), D.Pl{lens, offs, sym}, (TA{+tl, +ql, +hl}, TA{+tf, +qf, +hf}, TA{+ts, +qs, +hs}):
      %ql : PL(D.place_loop(p, D.place_at(Array.get(U32, _, i), offs, sym, i), (i + 1 : U32)))
      %qf : PL(D.place_loop(p, D.place_at(Array.get(U32, Arr.AR.toArr(tl), i), _, sym, i), (i + 1 : U32)))
      %qs : PL(D.place_loop(p, D.place_at(Array.get(U32, Arr.AR.toArr(tl), i), Arr.AR.toArr(tf), _, i), (i + 1 : U32)))
      PLACE(p, D.place_at(Array.get(U32, Arr.AR.toArr(tl), i), Arr.AR.toArr(tf), Arr.AR.toArr(ts), i), (i + 1 : U32), 1n+I, nxi(i, I, hI, p, hb), nxh(p, I, hb), plat(Array.get(U32, Arr.AR.toArr(tl), i), Arr.AR.toArr(tf), Arr.AR.toArr(ts), i, Arr.BP.and.l(pk(KS{}, i), tabL(12n, i), SYM(i, I, hI, lt288(p, I, hb))), TA{ts, {==}, hs}))

# The fast table
# --------------

def FILL(n: Nat, fast: Array<U32>, +at: U32, +step: U32, +v: U32, +hv: {pk(KF{}, v) == True{} : Bool}, h: TA<KF{}, fast>) -> TA<KF{}, D.hfast_fill(n, fast, at, step, v)>:
  match n:
    case 0n:
      h
    case 1n+(+p):
      FILL(p, Array.set(U32, fast, at, v), (at + step : U32), step, v, hv, SETA(KF{}, fast, at, v, hv, h))

def HF(st: D.Hf) -> Data:
  match st:
    case D.Hf{lens, next, fast}:
      And(TA<K0{}, lens>, And(TA<K0{}, next>, TA<KF{}, fast>))


def hfcode(r: Array<U32> & U32, lens: Array<U32>, fast: Array<U32>, +i: U32, +l: U32, +k: D.Tk, +hv: {pk(KF{}, D.tk_ent(k, l, i)) == True{} : Bool}, +h: TA<KF{}, fast>) -> HF(D.hf_code(r, lens, fast, i, l, k)):
  match r:
    case (next, +c):
      (ANY(lens), ANY(Array.set(U32, next, l, (c + 1 : U32))), FILL(U32.to_nat(U32.shln(1, U32.to_nat((D.tk_root(k) - l : U32)))), fast, D.hrev(U32.to_nat(l), c, 0), U32.shln(1, U32.to_nat(l)), D.tk_ent(k, l, i), hv, h))

def hflive(live: Bool, lens: Array<U32>, next: Array<U32>, fast: Array<U32>, +i: U32, +l: U32, +k: D.Tk, hv: {live == True{} : Bool} -> {pk(KF{}, D.tk_ent(k, l, i)) == True{} : Bool}, +h: TA<KF{}, fast>) -> HF(D.hf_live(lens, next, fast, i, l, k, live)):
  match live:
    case True{}:
      hfcode(Array.get(U32, next, l), lens, fast, i, l, k, hv({==}), h)
    case False{}:
      (ANY(lens), ANY(next), h)

def ULE(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}:
  Lz.ule.nat(a, b, h)

def root(kf: Bool, +l: U32, +h: {Bool.and(U32.is_ne(l, 0), U32.is_le(l, D.tk_root(D.tk_lit(kf)))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(l), 12n) == True{} : Bool}:
  match kf:
    case True{}:
      Nt.le.trans(U32.to_nat(l), 9n, 11n, ULE(l, 9, Arr.BP.and.r(U32.is_ne(l, 0), U32.is_le(l, 9), h)), {==})
    case False{}:
      ULE(l, 11, Arr.BP.and.r(U32.is_ne(l, 0), U32.is_le(l, 11), h))

def hfat(r: Array<U32> & U32, next: Array<U32>, fast: Array<U32>, +i: U32, +I: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hi: {Nat.is_lt(I, 288n) == True{} : Bool}, +kf: Bool, +h: TA<KF{}, fast>) -> HF(D.hf_at(r, next, fast, i, D.tk_lit(kf))):
  match r:
    case (lens, +l):
      hflive(Bool.and(U32.is_ne(l, 0), U32.is_le(l, D.tk_root(D.tk_lit(kf)))), lens, next, fast, i, l, D.tk_lit(kf), hl => ENT(kf, i, I, hI, hi, l, root(kf, l, hl)), h)

def HFL(n: Nat, st: D.Hf, +i: U32, +I: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hb: {Nat.is_lt(Nat.add(n, I), 289n) == True{} : Bool}, +kf: Bool, h: HF(st)) -> HF(D.hf_loop(n, st, i, D.tk_lit(kf))):
  match n, st, h:
    case 0n, D.Hf{lens, next, fast}, hh:
      hh
    case 1n+(+p), D.Hf{lens, next, fast}, (TA{+tl, +ql, +hl}, TA{+tf, +qf, +hf}, TA{+ts, +qs, +hs}):
      +k = D.tk_lit(kf)
      %ql : HF(D.hf_loop(p, D.hf_at(Array.get(U32, _, i), next, fast, i, k), (i + 1 : U32), k))
      %qf : HF(D.hf_loop(p, D.hf_at(Array.get(U32, Arr.AR.toArr(tl), i), _, fast, i, k), (i + 1 : U32), k))
      %qs : HF(D.hf_loop(p, D.hf_at(Array.get(U32, Arr.AR.toArr(tl), i), Arr.AR.toArr(tf), _, i, k), (i + 1 : U32), k))
      HFL(p, D.hf_at(Array.get(U32, Arr.AR.toArr(tl), i), Arr.AR.toArr(tf), Arr.AR.toArr(ts), i, k), (i + 1 : U32), 1n+I, nxi(i, I, hI, p, hb), nxh(p, I, hb), kf, hfat(Array.get(U32, Arr.AR.toArr(tl), i), Arr.AR.toArr(tf), Arr.AR.toArr(ts), i, I, hI, lt288(p, I, hb), kf, TA{ts, {==}, hs}))

# A code's tables
# ---------------

def HK(+ks: Kd, +kf: Kd, h: D.Huf) -> Data:
  match h:
    case D.Huf{cnt, sym, fast}:
      And(TA<K0{}, cnt>, And(TA<ks, sym>, TA<kf, fast>))

def hffast(st: D.Hf, h: HF(st)) -> TA<KF{}, D.hf_fast(st)>:
  match st, h:
    case D.Hf{lens, next, fast}, (a, b, c):
      c

def kmiss(kf: Bool) -> {pk(KF{}, D.tk_miss(D.tk_lit(kf))) == True{} : Bool}:
  match kf:
    case True{}:
      {==}
    case False{}:
      {==}


def n0(+N: Nat, +h: {Nat.is_lt(N, 289n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 0n), 289n) == True{} : Bool}:
  Nt.lt.rw(Nat.add(N, 0n), N, 289n, Nt.add.comm(N, 0n), h)

def fastb1(-lens: Array<U32>, hl: TA<K0{}, lens>, -nx: Array<U32>, hx: TA<K0{}, nx>, +n: U32, +hn: {Nat.is_lt(U32.to_nat(n), 289n) == True{} : Bool}, +kf: Bool) -> TA<KF{}, D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, nx, Array.new(U32, U32.to_nat(D.tk_root(D.tk_lit(kf))), D.tk_miss(D.tk_lit(kf)))}, 0, D.tk_lit(kf)))>:
  match hl, hx:
    case TA{+tl, +ql, +h1}, TA{+tx, +qx, +h2}:
      +k = D.tk_lit(kf)
      +r = U32.to_nat(D.tk_root(k))
      %ql : TA<KF{}, D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{_, nx, Array.new(U32, r, D.tk_miss(k))}, 0, k))>
      %qx : TA<KF{}, D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{Arr.AR.toArr(tl), _, Array.new(U32, r, D.tk_miss(k))}, 0, k))>
      hffast(D.hf_loop(U32.to_nat(n), D.Hf{Arr.AR.toArr(tl), Arr.AR.toArr(tx), Array.new(U32, r, D.tk_miss(k))}, 0, k), HFL(U32.to_nat(n), D.Hf{Arr.AR.toArr(tl), Arr.AR.toArr(tx), Array.new(U32, r, D.tk_miss(k))}, 0, 0n, {==}, n0(U32.to_nat(n), hn), kf, (TA{tl, {==}, h1}, TA{tx, {==}, h2}, NEWA(KF{}, r, D.tk_miss(k), kmiss(kf)))))

def FASTB(lens: Array<U32>, cnt: Array<U32>, +n: U32, +hn: {Nat.is_lt(U32.to_nat(n), 289n) == True{} : Bool}, +kf: Bool) -> TA<KF{}, D.hfast_of(lens, cnt, n, D.tk_lit(kf))>:
  fastb1(lens, ANY(lens), D.hn_next(D.hn_loop(15n, (D.Hn{Array.set(U32, cnt, 0, 0), Array.new(U32, 4n, 0)}, 0), 0)), ANY(D.hn_next(D.hn_loop(15n, (D.Hn{Array.set(U32, cnt, 0, 0), Array.new(U32, 4n, 0)}, 0), 0))), n, hn, kf)

def wfast(r: Array<U32> & Array<U32>, lens: Array<U32>, -sym: Array<U32>, +n: U32, +hn: {Nat.is_lt(U32.to_nat(n), 289n) == True{} : Bool}, +kf: Bool, h: TA<KS{}, sym>) -> HK(KS{}, KF{}, D.huf_with_fast(r, lens, sym, n, D.tk_lit(kf))):
  match r:
    case (cnt, cc):
      (ANY(cnt), h, FASTB(lens, cc, n, hn, kf))

def ofpl(st: D.Pl, cnt: Array<U32>, +n: U32, +hn: {Nat.is_lt(U32.to_nat(n), 289n) == True{} : Bool}, +kf: Bool, h: PL(st)) -> HK(KS{}, KF{}, D.huf_of_pl(st, cnt, n, D.tk_lit(kf))):
  match st, h:
    case D.Pl{lens, offs, sym}, (a, b, c):
      wfast(Array.clone(U32, cnt), lens, sym, n, hn, kf, c)

def ofof1(-cnt: Array<U32>, hc: TA<K0{}, cnt>, -offs: Array<U32>, ho: TA<K0{}, offs>, -lens: Array<U32>, hl: TA<K0{}, lens>, +n: U32, +hn: {Nat.is_lt(U32.to_nat(n), 289n) == True{} : Bool}, +kf: Bool) -> HK(KS{}, KF{}, D.huf_of_of(D.Of{cnt, offs}, lens, n, D.tk_lit(kf))):
  match hc, ho, hl:
    case TA{+tc, +qc, +h1}, TA{+to, +qo, +h2}, TA{+tl, +ql, +h3}:
      %qc : HK(KS{}, KF{}, D.huf_of_of(D.Of{_, offs}, lens, n, D.tk_lit(kf)))
      %qo : HK(KS{}, KF{}, D.huf_of_of(D.Of{Arr.AR.toArr(tc), _}, lens, n, D.tk_lit(kf)))
      %ql : HK(KS{}, KF{}, D.huf_of_of(D.Of{Arr.AR.toArr(tc), Arr.AR.toArr(to)}, _, n, D.tk_lit(kf)))
      +hp = PLACE(U32.to_nat(n), D.Pl{Arr.AR.toArr(tl), Arr.AR.toArr(to), Array.new(U32, 9n, 0)}, 0, 0n, {==}, n0(U32.to_nat(n), hn), (TA{tl, {==}, h3}, TA{to, {==}, h2}, NEWA(KS{}, 9n, 0, {==})))
      ofpl(D.place_loop(U32.to_nat(n), D.Pl{Arr.AR.toArr(tl), Arr.AR.toArr(to), Array.new(U32, 9n, 0)}, 0), Arr.AR.toArr(tc), n, hn, kf, hp)

def ofof(st: D.Of, lens: Array<U32>, +n: U32, +hn: {Nat.is_lt(U32.to_nat(n), 289n) == True{} : Bool}, +kf: Bool) -> HK(KS{}, KF{}, D.huf_of_of(st, lens, n, D.tk_lit(kf))):
  match st:
    case D.Of{cnt, offs}:
      ofof1(cnt, ANY(cnt), offs, ANY(offs), lens, ANY(lens), n, hn, kf)

def ofcs(st: D.Cs, +n: U32, +hn: {Nat.is_lt(U32.to_nat(n), 289n) == True{} : Bool}, +kf: Bool) -> HK(KS{}, KF{}, D.huf_of_cs(st, n, D.tk_lit(kf))):
  match st:
    case D.Cs{lens, cnt}:
      ofof(D.offs_loop(15n, (D.Of{Array.set(U32, cnt, 0, 0), Array.new(U32, 4n, 0)}, 0), 1), lens, n, hn, kf)

# Exported: a dynamic block's literal/length tables
def RICHB(lens: Array<U32>, +n: U32, +hn: {Nat.is_lt(U32.to_nat(n), 289n) == True{} : Bool}) -> HK(KS{}, KF{}, D.rich_build(lens, n, False{})):
  ofcs(D.cnt_loop(U32.to_nat(n), D.Cs{lens, Array.new(U32, 4n, 0)}, 0), n, hn, U32.is_eq(n, 288))

# any tables at all
def ANYH(h: D.Huf) -> HK(K0{}, K0{}, h):
  match h:
    case D.Huf{a, b, c}:
      (ANY(a), ANY(b), ANY(c))

# The fixed tables
# ----------------

def aall(+k: Kd, a: Array<U32>) -> Bool:
  match a:
    case ALeaf{+v}:
      pk(k, v)
    case ANode{l, r}:
      Bool.and(aall(k, l), aall(k, r))

def aeq(t: Arr.D.BT, +k: Kd) -> {aall(k, Arr.AR.toArr(t)) == allt(k, t) : Bool}:
  match t:
    case Arr.BTL{+v}:
      {==}
    case Arr.BTN{+l, +r}:
      Equal.trans(Bool, Bool.and(aall(k, Arr.AR.toArr(l)), aall(k, Arr.AR.toArr(r))), Bool.and(allt(k, l), aall(k, Arr.AR.toArr(r))), Bool.and(allt(k, l), allt(k, r)), Equal.cong(Bool, Bool, z => Bool.and(z, aall(k, Arr.AR.toArr(r))), aall(k, Arr.AR.toArr(l)), allt(k, l), aeq(l, k)), Equal.cong(Bool, Bool, z => Bool.and(allt(k, l), z), aall(k, Arr.AR.toArr(r)), allt(k, r), aeq(r, k)))

def ofa1(+k: Kd, -a: Array<U32>, s: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, +h: {aall(k, a) == True{} : Bool}) -> TA<k, a>:
  match s:
    case (+t, +q):
      +h1 : {aall(k, Arr.AR.toArr(t)) == True{} : Bool} = Equal.trans(Bool, aall(k, Arr.AR.toArr(t)), aall(k, a), True{}, Equal.cong(Array<U32>, Bool, z => aall(k, z), Arr.AR.toArr(t), a, q), h)
      TA{t, q, Equal.trans(Bool, allt(k, t), aall(k, Arr.AR.toArr(t)), True{}, Equal.sym(Bool, aall(k, Arr.AR.toArr(t)), allt(k, t), aeq(t, k)), h1)}

def OFA(+k: Kd, a: Array<U32>, +h: {aall(k, a) == True{} : Bool}) -> TA<k, a>:
  ofa1(k, a, Gg.TOFS(a), h)

# a block's two codes: nothing is asked of the distances'
def HSO(hs: D.Hs) -> Data:
  match hs:
    case D.Hs{lit, dst}:
      And(HK(KS{}, KF{}, lit), HK(K0{}, K0{}, dst))

def allS(hs: D.Hs) -> Bool:
  match hs:
    case D.Hs{D.Huf{c, s, f}, dst}:
      aall(KS{}, s)

def allF(hs: D.Hs) -> Bool:
  match hs:
    case D.Hs{D.Huf{c, s, f}, dst}:
      aall(KF{}, f)

def fix1(hs: D.Hs, +h1: {allS(hs) == True{} : Bool}, +h2: {allF(hs) == True{} : Bool}) -> HSO(hs):
  match hs:
    case D.Hs{D.Huf{c, s, f}, dst}:
      ((ANY(c), (OFA(KS{}, s, h1), OFA(KF{}, f, h2))), ANYH(dst))

# Exported
def FIXB() -> HSO(D.fixed_rich()):
  fix1(D.fixed_rich(), {==}, {==})

# A symbol read
# -------------

def ks(dist: Bool) -> Kd:
  match dist:
    case True{}:
      K0{}
    case False{}:
      KS{}

def kf(dist: Bool) -> Kd:
  match dist:
    case True{}:
      K0{}
    case False{}:
      KF{}

def gl(dist: Bool, +p: U32) -> Bool:
  match dist:
    case True{}:
      True{}
    case False{}:
      GL(p)

def HD(+dist: Bool, d: D.Hd) -> Data:
  match d:
    case D.Hd{br, h, +sym}:
      And(HK(ks(dist), kf(dist), h), {gl(dist, sym) == True{} : Bool})

def HW(+dist: Bool, d: D.Hd) -> Data:
  match d:
    case D.Hd{br, h, +sym}:
      And(HK(ks(dist), kf(dist), h), {pk(ks(dist), sym) == True{} : Bool})

def hdof(+dist: Bool, rs: Array<U32> & U32, cnt: Array<U32>, -fast: Array<U32>, a: Array<U32>, +pos: U32, +n: U32, +buf: U32, +bits: U32, +len: U32, +hf: TA<kf(dist), fast>, h: GA(ks(dist), rs)) -> HW(dist, D.hd_of(rs, cnt, fast, a, pos, n, buf, bits, len)):
  match rs, h:
    case (sym, +v), (hs, hv):
      ((ANY(cnt), (hs, hf)), hv)

# no code matched: symbol 287 (D.hd_at), whose payload is a length's
def pk287(+dist: Bool) -> {pk(ks(dist), 287) == True{} : Bool}:
  match dist:
    case True{}:
      {==}
    case False{}:
      {==}

def hdat.c(+dist: Bool, hit: Bool, cnt: Array<U32>, +buf: U32, +len: U32, -code: U32, -first: U32, -index: U32, +at: U32, -sym: Array<U32>, -fast: Array<U32>, a: Array<U32>, +pos: U32, +n: U32, +bits: U32, +t: Arr.D.BT, +q: {Arr.AR.toArr(t) == sym : Array<U32>}, +h: {allt(ks(dist), t) == True{} : Bool}, +hf: TA<kf(dist), fast>) -> HW(dist, D.hd_at(D.Hl{cnt, buf, len, code, first, index, at, hit}, sym, fast, a, pos, n, bits)):
  match hit:
    case True{}:
      %q : HW(dist, D.hd_of(Array.get(U32, _, at), cnt, fast, a, pos, n, buf, bits, len))
      hdof(dist, Array.get(U32, Arr.AR.toArr(t), at), cnt, fast, a, pos, n, buf, bits, len, hf, GETA(ks(dist), Arr.AR.toArr(t), at, TA{t, {==}, h}))
    case False{}:
      %q : HW(dist, D.hd_of((_, 287), cnt, fast, a, pos, n, buf, bits, len))
      hdof(dist, (Arr.AR.toArr(t), 287), cnt, fast, a, pos, n, buf, bits, len, hf, (TA{t, {==}, h}, pk287(dist)))

def hdat(+dist: Bool, st: D.Hl, -sym: Array<U32>, -fast: Array<U32>, a: Array<U32>, +pos: U32, +n: U32, +bits: U32, hs: TA<ks(dist), sym>, +hf: TA<kf(dist), fast>) -> HW(dist, D.hd_at(st, sym, fast, a, pos, n, bits)):
  match st, hs:
    case D.Hl{cnt, +buf, +len, code, first, index, +at, hit}, TA{+t, +q, +h}:
      hdat.c(dist, hit, cnt, buf, len, code, first, index, at, sym, fast, a, pos, n, bits, t, q, h, hf)

def walk(+dist: Bool, br: D.Br, h: D.Huf, hh: HK(ks(dist), kf(dist), h)) -> HW(dist, D.huf_walk(br, h)):
  match br, h, hh:
    case D.Br{a, +pos, +n, +buf, +cnt}, D.Huf{hc, sym, fast}, (h1, h2, h3):
      hdat(dist, D.hl_loop(15n, D.Hl{hc, buf, 0, 0, 0, 0, 0, False{}}), sym, fast, a, pos, n, cnt, h2, h3)

def hrwalk(dist: Bool, d: D.Hd, h: HW(dist, d)) -> HD(dist, D.hr_walk(d, dist)):
  match dist, d, h:
    case True{}, D.Hd{br, hf, +sym}, (h1, h2):
      (h1, {==})
    case False{}, D.Hd{br, hf, +sym}, (h1, h2):
      (h1, h2)

def orl(a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +h: {Bool.or(Bool.not(a), b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Nt.clash.ft({b == True{} : Bool}, ha)

def ghgl(dist: Bool, +v: U32, +hit: {U32.is_eq(U32.shrn(v, 31n), 0) == True{} : Bool}, +h: {pk(kf(dist), v) == True{} : Bool}) -> {gl(dist, U32.shrn(v, 4n)) == True{} : Bool}:
  match dist:
    case True{}:
      {==}
    case False{}:
      +g = Arr.BP.and.r(GF(v), GH(v), h)
      orl(U32.is_eq(U32.shrn(v, 31n), 0), GL(U32.shrn(v, 4n)), hit, g)

def hrfast(+dist: Bool, br: D.Br, cnt: Array<U32>, -sym: Array<U32>, -fast: Array<U32>, +v: U32, +hg: {gl(dist, U32.shrn(v, 4n)) == True{} : Bool}, +hs: TA<ks(dist), sym>, +hf: TA<kf(dist), fast>) -> HD(dist, D.hr_fast(br, cnt, sym, fast, v)):
  match br:
    case D.Br{a, pos, n, buf, bits}:
      ((ANY(cnt), (hs, hf)), hg)

# a reader on a tree's array
type BR<-b: D.Br> is Data:
  BR{t: Arr.D.BT, pos: U32, n: U32, buf: U32, cnt: U32, q: {D.Br{Arr.AR.toArr(t), pos, n, buf, cnt} == b : D.Br}}

def anyb1(-a: Array<U32>, h: TA<K0{}, a>, +pos: U32, +n: U32, +buf: U32, +cnt: U32) -> BR<D.Br{a, pos, n, buf, cnt}>:
  match h:
    case TA{+t, +q, +h1}:
      %q : BR<D.Br{_, pos, n, buf, cnt}>
      BR{t, pos, n, buf, cnt, {==}}

def ANYB(b: D.Br) -> BR<b>:
  match b:
    case D.Br{a, +pos, +n, +buf, +cnt}:
      anyb1(a, ANY(a), pos, n, buf, cnt)

def hrr2(-br: D.Br, hb: BR<br>, -cnt: Array<U32>, hc: TA<K0{}, cnt>, +dist: Bool, +ts: Arr.D.BT, -sym: Array<U32>, +qs: {Arr.AR.toArr(ts) == sym : Array<U32>}, +h1: {allt(ks(dist), ts) == True{} : Bool}, +tf: Arr.D.BT, -fast: Array<U32>, +qf: {Arr.AR.toArr(tf) == fast : Array<U32>}, +h2: {allt(kf(dist), tf) == True{} : Bool}) -> HD(dist, D.hr_walk(D.huf_walk(br, D.Huf{cnt, sym, fast}), dist)):
  match hb, hc:
    case BR{+ta, +pos, +n, +buf, +bits, +qb}, TA{+tc, +qc, +h3}:
      %qb : HD(dist, D.hr_walk(D.huf_walk(_, D.Huf{cnt, sym, fast}), dist))
      %qc : HD(dist, D.hr_walk(D.huf_walk(D.Br{Arr.AR.toArr(ta), pos, n, buf, bits}, D.Huf{_, sym, fast}), dist))
      %qs : HD(dist, D.hr_walk(D.huf_walk(D.Br{Arr.AR.toArr(ta), pos, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), _, fast}), dist))
      %qf : HD(dist, D.hr_walk(D.huf_walk(D.Br{Arr.AR.toArr(ta), pos, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), _}), dist))
      hrwalk(dist, D.huf_walk(D.Br{Arr.AR.toArr(ta), pos, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), Arr.AR.toArr(tf)}), walk(dist, D.Br{Arr.AR.toArr(ta), pos, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), Arr.AR.toArr(tf)}, (TA{tc, {==}, h3}, (TA{ts, {==}, h1}, TA{tf, {==}, h2}))))

def hrrun(hit: Bool, +dist: Bool, -fast: Array<U32>, br: D.Br, cnt: Array<U32>, -sym: Array<U32>, +v: U32, +hq: {U32.is_eq(U32.shrn(v, 31n), 0) == hit : Bool}, +hv: {pk(kf(dist), v) == True{} : Bool}, hs: TA<ks(dist), sym>, hf: TA<kf(dist), fast>) -> HD(dist, D.hr_run(fast, br, cnt, sym, dist, v, hit)):
  match hit, hs, hf:
    case True{}, TA{+ts, +qs, +h1}, TA{+tf, +qf, +h2}:
      hrfast(dist, br, cnt, sym, fast, v, ghgl(dist, v, hq, hv), TA{ts, qs, h1}, TA{tf, qf, h2})
    case False{}, TA{+ts, +qs, +h1}, TA{+tf, +qf, +h2}:
      hrr2(br, ANYB(br), cnt, ANY(cnt), dist, ts, sym, qs, h1, tf, fast, qf, h2)

def hrpick(+dist: Bool, r: Array<U32> & U32, br: D.Br, cnt: Array<U32>, -sym: Array<U32>, hs: TA<ks(dist), sym>, h: GA(kf(dist), r)) -> HD(dist, D.hr_pick(r, br, cnt, sym, dist)):
  match r, h:
    case (fast, +v), (hf, +hv):
      hrrun(U32.is_eq(U32.shrn(v, 31n), 0), dist, fast, br, cnt, sym, v, {==}, hv, hs, hf)

def hrat(+dist: Bool, br: D.Br, h: D.Huf, hh: HK(ks(dist), kf(dist), h)) -> HD(dist, D.hr_at(br, h, dist)):
  match br, h, hh:
    case D.Br{a, +pos, +n, +b, +bits}, D.Huf{cnt, sym, fast}, (h1, h2, TA{+t, +q, +h3}):
      %q : HD(dist, D.hr_pick(Array.get(U32, _, b), D.Br{a, pos, n, b, bits}, cnt, sym, dist))
      hrpick(dist, Array.get(U32, Arr.AR.toArr(t), b), D.Br{a, pos, n, b, bits}, cnt, sym, h2, GETA(kf(dist), Arr.AR.toArr(t), b, TA{t, {==}, h3}))

# Exported: a symbol decoded, and the tables as they were
def RDEC(+dist: Bool, br: D.Br, h: D.Huf, hh: HK(ks(dist), kf(dist), h)) -> HD(dist, D.huf_rdec(br, h, dist)):
  hrat(dist, D.br_ready(br, 15), h, hh)

# A length
# --------

def m7b(b0: Bool, b1: Bool, b2: Bool) -> {Nat.is_lt(U32.to_nat(U32.sub(U32.shln(1, U32.to_nat(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), Word.zero(29n)}}}})), 1)), 128n) == True{} : Bool}:
  match b0 b1 b2:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# the mask of up to 7 extra bits
def m7(+y: U32) -> {Nat.is_lt(U32.to_nat(U32.sub(U32.shln(1, U32.to_nat(U32.and(y, 7))), 1)), 128n) == True{} : Bool}:
  match y:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      %Equal.sym(Word(29n), Word.and(29n, w, Word.zero(29n)), Word.zero(29n), Bits.and_zero(29n, w)) : {Nat.is_lt(U32.to_nat(U32.sub(U32.shln(1, U32.to_nat(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), _}}}})), 1)), 128n) == True{} : Bool}
      m7b(b0, b1, b2)

type LN<-x: U32> is Data:
  LN{l: Nat, e: {U32.to_nat(x) == 1n+l : Nat}, h: {Nat.is_lt(l, 638n) == True{} : Bool}}

def leng1(B: Nat, +b: U32, +x: U32, +eb: {U32.to_nat(b) == B : Nat}, +hb: {Nat.is_lt(B, 512n) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}, +hp: {U32.is_eq(b, 0) == False{} : Bool}) -> LN<U32.add(b, x)>:
  match B:
    case 0n:
      Nt.clash.ft(LN<U32.add(b, x)>, Equal.trans(Bool, False{}, U32.is_eq(b, 0), True{}, Equal.sym(Bool, U32.is_eq(b, 0), False{}, hp), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), b, 0, Nt.uinj(b, 0, eb))))
    case 1n+(+k):
      +X = U32.to_nat(x)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(z, X), U32.to_nat(b), 1n+k, eb)
      +h0 : {Nat.is_lt(Nat.add(1n+k, X), 639n) == True{} : Bool} = Nt.add.le(1n+k, X, 511n, 127n, hb, hx)
      +h1 = Nt.lt.rw(Nat.add(U32.to_nat(b), X), Nat.add(1n+k, X), Arr.C4.Nat.up(32n, 1n), e1, Arr.BP.lt.trans(Nat.add(1n+k, X), Lk.Bd(9n), Arr.C4.Nat.up(32n, 1n), Nt.lt.le2(Nat.add(1n+k, X), 639n, Lk.Bd(9n), h0, {==}), Lk.Bd.lt(9n, {==})))
      LN{Nat.add(k, X), Equal.trans(Nat, U32.to_nat(U32.add(b, x)), Nat.add(U32.to_nat(b), X), 1n+Nat.add(k, X), Arr.BP.U.add(b, x, h1), e1), h0}

# Exported: a length's base and extra bits: 1 to 638
def LENG(+p: U32, +y: U32, +w: U32, +hp: {U32.is_eq(U32.and(p, 511), 0) == False{} : Bool}) -> LN<U32.add(U32.and(p, 511), U32.and(w, U32.sub(U32.shln(1, U32.to_nat(U32.and(y, 7))), 1)))>:
  +b = U32.and(p, 511)
  +x = U32.and(w, U32.sub(U32.shln(1, U32.to_nat(U32.and(y, 7))), 1))
  +hb = Hr.u.and.le(p, 511)
  +hx = Nt.lelt(U32.to_nat(x), U32.to_nat(U32.sub(U32.shln(1, U32.to_nat(U32.and(y, 7))), 1)), 128n, Hr.u.and.le(w, U32.sub(U32.shln(1, U32.to_nat(U32.and(y, 7))), 1)), m7(y))
  leng1(U32.to_nat(b), b, x, {==}, hb, hx, hp)
