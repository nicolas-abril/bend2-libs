# A member's head (Ustar.entry_head) as the laws see it, for any size (a
# U64): its length is entry_len (HLEN, EHL), its bytes are bytes (ECOK),
# it does not start with gzip's magic (EMG), and a name with no pax block
# fits the name field (NPS). The member's header goes through hs.bend
# (any size field); a pax block's records are the path's and the size's
# (RCOK, RLB, RNR). Then the in-memory reads (RDH, RDX, RDE).
import Base
import ../../proof-kit/array.bend as Arr
import ../../byte-words/lists.bend as BL
import ./hx.bend as HX
import ./hs.bend as HS
import ./px.bend as PX
import ./sz.bend as SZ
import ./dig.bend as DGT
import ./tar5.bend as T5
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../tar.bend as T
import ./tar1.bend as T1
import ./tar2.bend as T2
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64

def CUTID(m: Nat, s: String, +h: {Nat.is_lt(String.length(s), 1n+m) == True{} : Bool}) -> {Ustar.cut(m, s) == s : String}:
  match m, s:
    case 0n, SNil{}:
      {==}
    case 0n, SCon{c, t}:
      Arr.C1.Bool.clash.ft({Ustar.cut(0n, SCon{c, t}) == SCon{c, t} : String}, Equal.trans(Bool, False{}, Nat.is_lt(String.length(t), 0n), True{}, Equal.sym(Bool, Nat.is_lt(String.length(t), 0n), False{}, Arr.V.Lt.no0(String.length(t))), h))
    case 1n+p, SNil{}:
      {==}
    case 1n+p, SCon{c, t}:
      Equal.cong(String, String, z => SCon{c, z}, Ustar.cut(p, t), t, CUTID(p, t, h))

# a name with no pax block has at most 100 bytes
def NPL(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool}) -> {Nat.is_lt(String.length(name), 101n) == True{} : Bool}:
  T1.NPLc(name, hp)

def NPS(+name: String, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool}) -> {T.str_ok(name, 0) == True{} : Bool}:
  Equal.trans(Bool, T.str_ok(name, 0), T.str_ok(Ustar.cut(100n, name), 0), True{}, Equal.cong(String, Bool, s => T.str_ok(s, 0), name, Ustar.cut(100n, name), Equal.sym(String, Ustar.cut(100n, name), name, CUTID(100n, name, NPL(name, hb, hp)))), HX.CUT100(name, hc))

# no pax block: the name needs none
def NXP(+name: String, +size: U64.U64, +hp: {Ustar.needs_x(name, size) == False{} : Bool}) -> {Ustar.needs_pax(name) == False{} : Bool}:
  Nt.ORL(Ustar.needs_pax(name), Ustar.big_size(size), hp)

# a header's characters are bytes, any size
def HCOK(+name: String, +size: U64.U64, +hs: {T.str_ok(name, 0) == True{} : Bool}) -> {BL.chars_ok(Ustar.header(name, size)) == True{} : Bool}:
  +hln = T1.name.len(name, hs)
  +F = Ustar.field(100, name)
  +Hs = Ustar.header(name, size)
  +H = HS.HT(F, Ustar.size_field(size))
  +cokF = Equal.trans(Bool, BL.chars_ok(F), BL.chars_ok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), F, String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)), T2.cok.F(name, hs))
  Equal.trans(Bool, BL.chars_ok(Hs), BL.chars_ok(String.append(F, H)), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Hs, String.append(F, H), HS.HEQ(name, size, hln)), Lk.chars_ok.app(F, H, cokF, HS.cok.HT(F, Ustar.size_field(size), HS.SFOK(size))))

# a pax header's tail ('x') is bytes
def cok.HTx(+F: String, +size: U32) -> {BL.chars_ok(T1.HTt(120, F, size)) == True{} : Bool}:
  +O = Ustar.octal(11n, size, "\0")
  +CK = Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(120, size)), 0), "\0 ")
  +h5 = Lk.chars_ok.app(CK, Ustar.sdrop(20n, T1.C2t(120)), T2.cok.oct(6n, Ustar.ssum(String.append(F, T1.Ktt(120, size)), 0), "\0 ", {==}), {==})
  +h4 = Lk.chars_ok.app(Ustar.stake(12n, T1.C2t(120)), String.append(CK, Ustar.sdrop(20n, T1.C2t(120))), {==}, h5)
  +h3 = Lk.chars_ok.app(O, String.append(Ustar.stake(12n, T1.C2t(120)), String.append(CK, Ustar.sdrop(20n, T1.C2t(120)))), T2.cok.oct(11n, size, "\0", {==}), h4)
  Lk.chars_ok.app(T1.C1(), String.append(O, String.append(Ustar.stake(12n, T1.C2t(120)), String.append(CK, Ustar.sdrop(20n, T1.C2t(120))))), {==}, h3)

# Pax records
# -----------

# a size record's digits are bytes
def LT10(+v: U64.U64) -> {U32.is_lt((48 + Ustar.divr(v, 10) : U32), 256) == True{} : Bool}:
  +r = Ustar.divr(v, 10)
  Arr.BP.and.l(U32.is_lt((48 + r : U32), 256), PX.dg((48 + r : U32)), Arr.BP.and.l(Bool.and(U32.is_lt((48 + r : U32), 256), PX.dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), DGT.G10(v)))

def cok.decs(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String, +h: {BL.chars_ok(tail) == True{} : Bool}) -> {BL.chars_ok(Ustar.decs(fuel, stop, v, tail)) == True{} : Bool}:
  match fuel, stop:
    case f, True{}:
      h
    case 0n, False{}:
      h
    case 1n+(+p), False{}:
      cok.decs(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}, Arr.BP.and.mk(U32.is_lt((48 + Ustar.divr(v, 10) : U32), 256), BL.chars_ok(tail), LT10(v), h))

# decs writes at most fuel digits
def DLB(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String) -> {Nat.is_lt(String.length(Ustar.decs(fuel, stop, v, tail)), 1n+Nat.add(fuel, String.length(tail))) == True{} : Bool}:
  match fuel, stop:
    case f, True{}:
      Nt.le.addl(f, String.length(tail))
    case 0n, False{}:
      Nt.le.refl(String.length(tail))
    case 1n+(+p), False{}:
      +X = String.length(Ustar.decs(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}))
      +TL = String.length(tail)
      Equal.trans(Bool, Nat.is_lt(X, 2n+Nat.add(p, TL)), Nat.is_lt(X, 1n+Nat.add(p, 1n+TL)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(X, 1n+z), 1n+Nat.add(p, TL), Nat.add(p, 1n+TL), Equal.sym(Nat, Nat.add(p, 1n+TL), 1n+Nat.add(p, TL), Arr.C4.Nat.add_succ(p, TL))),
        DLB(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}))

# ndigits is at most 10
def PK11(c: Bool, +a: U32, +b: U32, +ha: {Nat.is_lt(U32.to_nat(a), 11n) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), 11n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.pick(c, a, b)), 11n) == True{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def NDL(+v: U32) -> {Nat.is_lt(U32.to_nat(Ustar.ndigits(v)), 11n) == True{} : Bool}:
  PK11(U32.is_lt(v, 10), 1, Ustar.pick(U32.is_lt(v, 100), 2, Ustar.pick(U32.is_lt(v, 1000), 3, Ustar.pick(U32.is_lt(v, 10000), 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)))))))), {==}, PK11(U32.is_lt(v, 100), 2, Ustar.pick(U32.is_lt(v, 1000), 3, Ustar.pick(U32.is_lt(v, 10000), 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10))))))), {==}, PK11(U32.is_lt(v, 1000), 3, Ustar.pick(U32.is_lt(v, 10000), 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)))))), {==}, PK11(U32.is_lt(v, 10000), 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10))))), {==}, PK11(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)))), {==}, PK11(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10))), {==}, PK11(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)), {==}, PK11(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10), {==}, PK11(U32.is_lt(v, 1000000000), 9, 10, {==}, {==})))))))))

# a size record is bytes, and under 100 of them
def SRCOK(+size: U64.U64) -> {BL.chars_ok(Ustar.size_record(size)) == True{} : Bool}:
  +d = Ustar.dec64(size)
  +l = Ustar.rec_len((Ustar.slen(d, 0) + 7 : U32))
  +D = Ustar.decw(U32.to_nat(Ustar.ndigits(l)), l, SNil{})
  Lk.chars_ok.app(D, String.append(" size=", String.append(d, "\n")), PX.cok.w(U32.to_nat(Ustar.ndigits(l)), l, SNil{}, {==}),
    Lk.chars_ok.app(" size=", String.append(d, "\n"), {==}, Lk.chars_ok.app(d, "\n", cok.decs(64n, False{}, size, SNil{}, {==}), {==})))

def SRL(+size: U64.U64) -> {Nat.is_lt(String.length(Ustar.size_record(size)), 100n) == True{} : Bool}:
  +d = Ustar.dec64(size)
  +l = Ustar.rec_len((Ustar.slen(d, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(l))
  +D = Ustar.decw(K, l, SNil{})
  +Tl = String.append(" size=", String.append(d, "\n"))
  +hD = Nt.lt.rw(String.length(D), K, 11n, Equal.trans(Nat, String.length(D), Nat.add(K, 0n), K, PX.len.w(K, l, SNil{}), Arr.C4.Nat.add_zero(K)), NDL(l))
  +hd1 = Nt.lt.rw(String.length(String.append(d, "\n")), Nat.add(String.length(d), 1n), 66n, T1.slen.app(d, "\n"), Nt.lt.add2(String.length(d), 65n, 1n, 1n, DLB(64n, False{}, size, SNil{}), {==}))
  +hT : {Nat.is_lt(String.length(Tl), 72n) == True{} : Bool} = hd1
  Nt.lt.rw(String.length(String.append(D, Tl)), Nat.add(String.length(D), String.length(Tl)), 100n, T1.slen.app(D, Tl), Nt.ltB(Nat.add(String.length(D), String.length(Tl)), 81n, 100n, Nt.lt.add2(String.length(D), 11n, String.length(Tl), 71n, hD, hT), {==}))

# a member's records are bytes ...
def RCOK.b(np: Bool, nb: Bool, +name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}) -> {BL.chars_ok(Ustar.pax_recs_if(np, nb, name, size)) == True{} : Bool}:
  match np, nb:
    case True{}, False{}:
      HX.REC.cok(name, HX.COKN(name, hc))
    case True{}, True{}:
      Lk.chars_ok.app(Ustar.pax_record(name), Ustar.size_record(size), HX.REC.cok(name, HX.COKN(name, hc)), SRCOK(size))
    case False{}, True{}:
      SRCOK(size)
    case False{}, False{}:
      {==}

def RCOK(+name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}) -> {BL.chars_ok(Ustar.pax_recs(name, size)) == True{} : Bool}:
  RCOK.b(Ustar.needs_pax(name), Ustar.big_size(size), name, size, hc)

# ... under 8400 of them ...
def RLB.b(np: Bool, nb: Bool, +name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(String.length(Ustar.pax_recs_if(np, nb, name, size)), 8400n) == True{} : Bool}:
  match np, nb:
    case True{}, False{}:
      Nt.lt.le(Lk.Bd(11n), String.length(Ustar.pax_record(name)), 8400n, PX.REC.el(name, hb), {==})
    case True{}, True{}:
      +P = String.length(Ustar.pax_record(name))
      +Q = String.length(Ustar.size_record(size))
      Nt.lt.rw(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), Nat.add(P, Q), 8400n, T1.slen.app(Ustar.pax_record(name), Ustar.size_record(size)),
        Nt.lt.le(Nat.add(Lk.Bd(11n), 99n), Nat.add(P, Q), 8400n, Nt.lt.add2(P, Lk.Bd(11n), Q, 99n, PX.REC.el(name, hb), SRL(size)), {==}))
    case False{}, True{}:
      Nt.lt.le(100n, String.length(Ustar.size_record(size)), 8400n, SRL(size), {==})
    case False{}, False{}:
      {==}

def RLB(+name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(String.length(Ustar.pax_recs(name, size)), 8400n) == True{} : Bool}:
  RLB.b(Ustar.needs_pax(name), Ustar.big_size(size), name, size, hb)

# ... and counted right
def RNR(+name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0)) == String.length(Ustar.pax_recs(name, size)) : Nat}:
  +r = Ustar.pax_recs(name, size)
  +L = String.length(r)
  +h = Nt.lt.rw(Nat.add(L, 0n), L, Lk.Bd(12n), Arr.C4.Nat.add_zero(L), Nt.lt.le(8400n, L, Lk.Bd(12n), RLB(name, size, hb), {==}))
  Equal.trans(Nat, U32.to_nat(Ustar.slen(r, 0)), Nat.add(L, 0n), L, PX.SLNd(12n, {==}, r, 0, 0n, {==}, h), Arr.C4.Nat.add_zero(L))

def NRB(+name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0)), 8400n) == True{} : Bool}:
  Nt.lt.rw(U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0)), String.length(Ustar.pax_recs(name, size)), 8400n, RNR(name, size, hb), RLB(name, size, hb))

# The head's bytes
# ----------------

# a member's head is bytes: its header, after a pax block if it has one
def ECOK.b(b: Bool, +name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_x(name, size) == b : Bool}) -> {BL.chars_ok(Ustar.entry_if(b, name, size)) == True{} : Bool}:
  match b:
    case False{}:
      HCOK(name, size, NPS(name, hc, hb, NXP(name, size, hp)))
    case True{}:
      +r = Ustar.pax_recs(name, size)
      +nr = Ustar.slen(r, 0)
      +F = Ustar.field(100, "PaxHeader")
      +Pd = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
      +nm = Ustar.cut(100n, name)
      +hph = Equal.trans(Bool, BL.chars_ok(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr))), BL.chars_ok(String.append(F, T1.HTt(120, F, nr))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(F, T1.HTt(120, F, nr)), T1.HEQ.t(120, "PaxHeader", nr, {==})), Lk.chars_ok.app(F, T1.HTt(120, F, nr), {==}, cok.HTx(F, nr)))
      +hrp = Lk.chars_ok.app(r, Pd, RCOK(name, size, hc), T2.cok.sfill(U32.to_nat(Ustar.pad32(nr)), SNil{}, {==}))
      +hpb = Lk.chars_ok.app(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd), hph, hrp)
      Lk.chars_ok.app(String.append(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd)), Ustar.header(nm, size), hpb, HCOK(nm, size, HX.CUT100(name, hc)))

def ECOK(+name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {BL.chars_ok(Ustar.entry_head(name, size)) == True{} : Bool}:
  ECOK.b(Ustar.needs_x(name, size), name, size, hc, hb, {==})

# Gzip's magic
# ------------

# a name of at most 100 bytes that does not start with the magic, then
# anything: it does not either (a name of under two bytes is followed by
# NULs)
def SMF(name: String, +Tl: String, +hm: {Ustar.starts_magic(name) == False{} : Bool}) -> {Ustar.starts_magic(String.append(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), Tl)) == False{} : Bool}:
  match name:
    case SNil{}:
      {==}
    case SCon{Chr{+a}, SNil{}}:
      Nt.andF(U32.is_eq(a, 31))
    case SCon{Chr{+a}, SCon{Chr{+c}, +s}}:
      hm

def HMG(+name: String, +size: U64.U64, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hm: {Ustar.starts_magic(name) == False{} : Bool}) -> {Ustar.starts_magic(Ustar.header(name, size)) == False{} : Bool}:
  +hln = T1.name.len(name, hs)
  +F = Ustar.field(100, name)
  +H = HS.HT(F, Ustar.size_field(size))
  +G = String.append(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), H)
  +E = Equal.trans(String, Ustar.header(name, size), String.append(F, H), G, HS.HEQ(name, size, hln),
    Equal.cong(String, String, z => String.append(z, H), F, String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)))
  Equal.trans(Bool, Ustar.starts_magic(Ustar.header(name, size)), Ustar.starts_magic(G), False{}, Equal.cong(String, Bool, z => Ustar.starts_magic(z), Ustar.header(name, size), G, E), SMF(name, H, hm))

# a member's head does not start with gzip's magic: a pax block starts
# with its header's name, PaxHeader
def EMG.b(b: Bool, +name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_x(name, size) == b : Bool}) -> {Ustar.starts_magic(Ustar.entry_if(b, name, size)) == False{} : Bool}:
  match b:
    case False{}:
      +hq = NXP(name, size, hp)
      HMG(name, size, NPS(name, hc, hb, hq), Nt.ORR(U32.is_lt(100, Ustar.scap(101n, name, 0)), Ustar.starts_magic(name), hq))
    case True{}:
      +r = Ustar.pax_recs(name, size)
      +nr = Ustar.slen(r, 0)
      +F = Ustar.field(100, "PaxHeader")
      +Pd = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
      +H2 = Ustar.header(Ustar.cut(100n, name), size)
      +e = Equal.cong(String, Bool, z => Ustar.starts_magic(String.append(String.append(z, String.append(r, Pd)), H2)), Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(F, T1.HTt(120, F, nr)), T1.HEQ.t(120, "PaxHeader", nr, {==}))
      Equal.trans(Bool, Ustar.starts_magic(String.append(String.append(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd)), H2)), Ustar.starts_magic(String.append(String.append(String.append(F, T1.HTt(120, F, nr)), String.append(r, Pd)), H2)), False{}, e, {==})

def EMG(+name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Ustar.starts_magic(Ustar.entry_head(name, size)) == False{} : Bool}:
  EMG.b(Ustar.needs_x(name, size), name, size, hc, hb, {==})

# Sizes
# -----

# padding is below 512, and a size with its padding is whole words
def PADL(+n: U64.U64) -> {Nat.is_lt(U32.to_nat(Ustar.padding(n)), 512n) == True{} : Bool}:
  HX.PDL(U64.low(n))

def PADW(+n: U64.U64) -> {Nat.double(Nat.double(Pk.q4(Nat.add(U64.to_nat(n), U32.to_nat(Ustar.padding(n)))))) == Nat.add(U64.to_nat(n), U32.to_nat(Ustar.padding(n))) : Nat}:
  match n:
    case U64.U64{+hi, +lo}:
      +H = U32.to_nat(hi)
      +L = U32.to_nat(lo)
      +P = U32.to_nat(Ustar.pad32(lo))
      +S0 = Nat.add(L, P)
      +S = Nat.add(Nat.add(U64.up(32n, H), L), P)
      +R = Nat.add(U64.up(30n, H), Pk.q4(S0))
      +DR = Nat.double(Nat.double(R))
      +eS = Equal.trans(Nat, S, Nat.add(U64.up(32n, H), S0), DR, Arr.C4.Nat.add_assoc(U64.up(32n, H), L, P),
        Equal.trans(Nat, Nat.add(U64.up(32n, H), S0), Nat.add(U64.up(32n, H), Nat.double(Nat.double(Pk.q4(S0)))), DR, Equal.cong(Nat, Nat, z => Nat.add(U64.up(32n, H), z), S0, Nat.double(Nat.double(Pk.q4(S0))), Equal.sym(Nat, Nat.double(Nat.double(Pk.q4(S0))), S0, T5.PADq(lo))),
          Equal.sym(Nat, DR, Nat.add(U64.up(32n, H), Nat.double(Nat.double(Pk.q4(S0)))), Nt.DDA(U64.up(30n, H), Pk.q4(S0)))))
      Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(S))), DR, S, Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(S))), Nat.double(Nat.double(Pk.q4(DR))), DR, Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Pk.q4(z))), S, DR, eS), Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), Pk.q4(DR), R, Pk.q4.c0(R))), Equal.sym(Nat, S, DR, eS))

# a name of at most 4096 bytes has a pax record under 8 KiB (Bd(11))
def RLEN(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0)), Lk.Bd(11n)) == True{} : Bool}:
  +r = Ustar.pax_record(name)
  +NR = U32.to_nat(Ustar.slen(r, 0))
  +hr = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(r), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(r), 0n), String.length(r), Arr.C4.Nat.add_zero(String.length(r))), PX.REC.el(name, hb))
  +hk = Equal.trans(Nat, NR, Nat.add(String.length(r), 0n), String.length(r), PX.SLN(r, 0, 0n, {==}, hr), Arr.C4.Nat.add_zero(String.length(r)))
  Equal.trans(Bool, Nat.is_lt(NR, Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), NR, String.length(r), hk), PX.REC.el(name, hb))

# a pax head's length, as Nats (the path record alone: EV; any records: EVs)
def EV(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat((1024 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_record(name), 0)) : U32)) == Nat.add(Nat.add(1024n, U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0))), U32.to_nat(Ustar.pad32(Ustar.slen(Ustar.pax_record(name), 0)))) : Nat}:
  +nr = Ustar.slen(Ustar.pax_record(name), 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.pad32(nr))
  +g1 = Nt.add.le(1024n, NR, 1024n, 8191n, Nt.le.refl(1024n), RLEN(name, hb))
  +g2 = Nt.add.le(Nat.add(1024n, NR), PD, 9215n, 511n, g1, HX.PDL(nr))
  +b2 = Nt.ltB(Nat.add(Nat.add(1024n, NR), PD), 9726n, Lk.Bd(12n), g2, {==})
  +b1 = Nt.ltB(Nat.add(1024n, NR), Nat.add(Nat.add(1024n, NR), PD), Lk.Bd(12n), Nt.le.addr(Nat.add(1024n, NR), PD), b2)
  +u1 = Lk.uadd(12n, {==}, 1024, nr, 1024n, NR, {==}, {==}, b1)
  Lk.uadd(12n, {==}, (1024 + nr : U32), Ustar.pad32(nr), Nat.add(1024n, NR), PD, u1, {==}, b2)

def EVs(+name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat((1024 + Ustar.slen(Ustar.pax_recs(name, size), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)) : U32)) == Nat.add(Nat.add(1024n, U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0))), U32.to_nat(Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)))) : Nat}:
  +nr = Ustar.slen(Ustar.pax_recs(name, size), 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.pad32(nr))
  +g1 = Nt.add.le(1024n, NR, 1024n, 8399n, Nt.le.refl(1024n), NRB(name, size, hb))
  +g2 = Nt.add.le(Nat.add(1024n, NR), PD, 9423n, 511n, g1, HX.PDL(nr))
  +b2 = Nt.ltB(Nat.add(Nat.add(1024n, NR), PD), 9934n, Lk.Bd(12n), g2, {==})
  +b1 = Nt.ltB(Nat.add(1024n, NR), Nat.add(Nat.add(1024n, NR), PD), Lk.Bd(12n), Nt.le.addr(Nat.add(1024n, NR), PD), b2)
  +u1 = Lk.uadd(12n, {==}, 1024, nr, 1024n, NR, {==}, {==}, b1)
  Lk.uadd(12n, {==}, (1024 + nr : U32), Ustar.pad32(nr), Nat.add(1024n, NR), PD, u1, {==}, b2)

# (((L + 512) + NR) + PD) + 512 = L + ((1024 + NR) + PD)
def A4(+L: Nat, +NR: Nat, +PD: Nat) -> {Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n) == Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)) : Nat}:
  +Y = Nat.add(NR, PD)
  +X = Nat.add(512n, Y)
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), Nat.add(Nat.add(L, 512n), Y), Nat.add(L, X), Arr.C4.Nat.add_assoc(Nat.add(L, 512n), NR, PD), Arr.C4.Nat.add_assoc(L, 512n, Y))
  Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n), Nat.add(Nat.add(L, X), 512n), Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), Nat.add(L, X), e1),
    Equal.trans(Nat, Nat.add(Nat.add(L, X), 512n), Nat.add(L, Nat.add(X, 512n)), Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)), Arr.C4.Nat.add_assoc(L, X, 512n),
      Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.add(X, 512n), Nat.add(512n, X), Arr.C4.Nat.add_comm(X, 512n))))

# The head's length
# -----------------

# the head's bytes are entry_len, either way (replaces hx's old EHL)
def EHL.b(b: Bool, +name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_x(name, size) == b : Bool})
    -> {Pk.lenn(BL.str_bytes(Ustar.entry_if(b, name, size))) == U32.to_nat(Ustar.entry_len_if(b, name, size)) : Nat}:
  match b:
    case False{}:
      HS.LHB(name, size, T1.NPLc(name, NXP(name, size, hp)))
    case True{}:
      +r = Ustar.pax_recs(name, size)
      +nr = Ustar.slen(r, 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.pad32(nr))
      +F = Ustar.field(100, "PaxHeader")
      +HTx = T1.HTt(120, F, nr)
      +Pd = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
      +nm = Ustar.cut(100n, name)
      +F2 = Ustar.field(100, nm)
      +HT2 = HS.HT(F2, Ustar.size_field(size))
      +hl2 = T1.name.len(nm, HX.CUT100(name, hc))
      +EH = String.append(String.append(String.append(F, HTx), String.append(r, Pd)), String.append(F2, HT2))
      +eH = Equal.trans(String, String.append(String.append(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd)), Ustar.header(nm, size)), String.append(String.append(String.append(F, HTx), String.append(r, Pd)), Ustar.header(nm, size)), EH,
        Equal.cong(String, String, z => String.append(String.append(z, String.append(r, Pd)), Ustar.header(nm, size)), Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(F, HTx), T1.HEQ.t(120, "PaxHeader", nr, {==})),
        Equal.cong(String, String, z => String.append(String.append(String.append(F, HTx), String.append(r, Pd)), z), Ustar.header(nm, size), String.append(F2, HT2), HS.HEQ(nm, size, hl2)))
      +eLr = Equal.trans(Nat, Pk.lenn(BL.str_bytes(r)), String.length(r), NR, Lk.lenn.sb(r), Equal.sym(Nat, NR, String.length(r), RNR(name, size, hb)))
      +eLP = Equal.trans(Nat, Pk.lenn(BL.str_bytes(Pd)), String.length(Pd), PD, Lk.lenn.sb(Pd), Equal.trans(Nat, String.length(Pd), Nat.add(PD, 0n), PD, T1.sfill.len(PD, 0, SNil{}), Arr.C4.Nat.add_zero(PD)))
      +eA1 = HX.L2v(String.append(F, HTx), String.append(r, Pd), 512n, Nat.add(NR, PD), HX.L2c(F, HTx, 100n, 412n, 512n, T5.lsbF("PaxHeader", {==}), T1.HT.len.t(120, F, nr), {==}), HX.L2v(r, Pd, NR, PD, eLr, eLP))
      +eA2 = HX.L2c(F2, HT2, 100n, 412n, 512n, T5.lsbF(nm, hl2), HS.HT.len.t(48, F2, Ustar.size_field(size)), {==})
      +X = Nat.add(512n, Nat.add(NR, PD))
      +eEH = HX.L2v(String.append(String.append(F, HTx), String.append(r, Pd)), String.append(F2, HT2), X, 512n, eA1, eA2)
      +u2 = EVs(name, size, hb)
      Equal.trans(Nat, Pk.lenn(BL.str_bytes(String.append(String.append(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd)), Ustar.header(nm, size)))), Pk.lenn(BL.str_bytes(EH)), U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)),
        Equal.cong(String, Nat, s => Pk.lenn(BL.str_bytes(s)), String.append(String.append(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd)), Ustar.header(nm, size)), EH, eH),
        Equal.trans(Nat, Pk.lenn(BL.str_bytes(EH)), Nat.add(X, 512n), U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), eEH,
          Equal.trans(Nat, Nat.add(X, 512n), Nat.add(512n, X), U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), Arr.C4.Nat.add_comm(X, 512n), Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), Nat.add(512n, X), u2))))

def EHL(+name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Pk.lenn(BL.str_bytes(Ustar.entry_head(name, size))) == U32.to_nat(Ustar.entry_len(name, size)) : Nat}:
  EHL.b(Ustar.needs_x(name, size), name, size, hc, hb, {==})

# the head is entry_len bytes
def HLEN(+name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {String.length(Ustar.entry_head(name, size)) == U32.to_nat(Ustar.entry_len(name, size)) : Nat}:
  +EH = Ustar.entry_head(name, size)
  Equal.trans(Nat, String.length(EH), Pk.lenn(BL.str_bytes(EH)), U32.to_nat(Ustar.entry_len(name, size)), Equal.sym(Nat, Pk.lenn(BL.str_bytes(EH)), String.length(EH), Lk.lenn.sb(EH)), EHL(name, size, hc, hb))

# Reading a member back
# ---------------------

# the packed list's length is within its bound
def HL(+xs: List<&2, U32>, +d: Nat, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)), Nat.is_lt(Pk.lenn(xs), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Lk.ro.len0(xs)), Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), room))

# H, written after pre in xs, ends within xs
def HEND(+pre: List<&2, U32>, +H: List<&2, U32>, +W: List<&2, U32>, +xs: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(H, W)) : List<&2, U32>}) -> {Nat.is_lt(Nat.add(Pk.lenn(pre), Pk.lenn(H)), 1n+Pk.lenn(xs)) == True{} : Bool}:
  +P = Pk.lenn(pre)
  +LH = Pk.lenn(H)
  +e = Equal.trans(Nat, Pk.lenn(xs), Nat.add(P, Pk.lenn(BL.app(H, W))), Nat.add(P, Nat.add(LH, Pk.lenn(W))), Lk.lenx(xs, pre, BL.app(H, W), hx), Equal.cong(Nat, Nat, z => Nat.add(P, z), Pk.lenn(BL.app(H, W)), Nat.add(LH, Pk.lenn(W)), Lk.lenn.app(H, W)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(P, LH), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(P, LH), 1n+Nat.add(P, Nat.add(LH, Pk.lenn(W)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, LH), 1n+z), Pk.lenn(xs), Nat.add(P, Nat.add(LH, Pk.lenn(W))), e), Nt.le.add3(P, LH, Pk.lenn(W)))

# a name that needs a pax block is not empty
def NE(name: String, +hp: {Ustar.needs_pax(name) == True{} : Bool}) -> {String.eq(name, SNil{}) == False{} : Bool}:
  match name:
    case SNil{}:
      Arr.C1.Bool.clash.ft({String.eq(SNil{}, SNil{}) == False{} : Bool}, hp)
    case SCon{c, t}:
      {==}

# a list is within its concatenations
def PREL(+A: List<&2, U32>, +B: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(A), 1n+Pk.lenn(BL.app(A, B))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(A), 1n+Pk.lenn(BL.app(A, B))), Nat.is_lt(Pk.lenn(A), 1n+Nat.add(Pk.lenn(A), Pk.lenn(B))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.lenn(A), 1n+z), Pk.lenn(BL.app(A, B)), Nat.add(Pk.lenn(A), Pk.lenn(B)), Lk.lenn.app(A, B)), Nt.le.addr(Pk.lenn(A), Pk.lenn(B)))

def SUFL(+A: List<&2, U32>, +B: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(B), 1n+Pk.lenn(BL.app(A, B))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(B), 1n+Pk.lenn(BL.app(A, B))), Nat.is_lt(Pk.lenn(B), 1n+Nat.add(Pk.lenn(A), Pk.lenn(B))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.lenn(B), 1n+z), Pk.lenn(BL.app(A, B)), Nat.add(Pk.lenn(A), Pk.lenn(B)), Lk.lenn.app(A, B)), Nt.le.addl(Pk.lenn(A), Pk.lenn(B)))

# a member's data is within xs ...
def DLX(+pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +rest: List<&2, U32>, +xs: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(data), 1n+Pk.lenn(xs)) == True{} : Bool}:
  +Z = BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data))))
  +E = BL.str_bytes(Ustar.entry_head(name, T.size_of(data)))
  +M = T.xmember_bytes(name, data)
  +h2 = Nt.le.trans(Pk.lenn(data), Pk.lenn(BL.app(data, Z)), Pk.lenn(M), PREL(data, Z), SUFL(E, BL.app(data, Z)))
  +h3 = Nt.le.trans(Pk.lenn(data), Pk.lenn(M), Pk.lenn(BL.app(M, rest)), h2, PREL(M, rest))
  +h4 = Nt.le.trans(Pk.lenn(data), Pk.lenn(BL.app(M, rest)), Pk.lenn(BL.app(pre, BL.app(M, rest))), h3, SUFL(pre, BL.app(M, rest)))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(data), 1n+Pk.lenn(xs)), Nat.is_lt(Pk.lenn(data), 1n+Pk.lenn(BL.app(pre, BL.app(M, rest)))), True{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(data), 1n+Pk.lenn(l)), xs, BL.app(pre, BL.app(M, rest)), hx), h4)

# ... so its size is its U32 length
def HZ(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +rest: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)) : List<&2, U32>}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}) -> {T.size_of(data) == U64.from_u32(BL.len(data)) : U64.U64}:
  SZ.SO32(data, d, h2, Nt.le.lt(Pk.lenn(data), Pk.lenn(xs), Lk.Bd(d), DLX(pre, name, data, rest, xs, hx), Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), room)))

# a member with no pax block: header_at_x reads its header at off
def RDH(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, T.size_of(data), 48, off, False{}} : Ustar.Hdr}:
  +sz = BL.len(data)
  +hz = HZ(d, h2, xs, pre, name, data, rest, hx, room)
  +hs = NPS(name, hc, hb, hp)
  +hln = T1.name.len(name, hs)
  +Hb = BL.str_bytes(Ustar.header(name, U64.from_u32(sz)))
  +DP = BL.app(data, BL.zeros(U32.to_nat(Ustar.pad32(sz))))
  +F = Ustar.field(100, name)
  +sF = BL.str_bytes(F)
  +sH = BL.str_bytes(T1.HT(F, sz))
  +eE = Equal.trans(String, Ustar.entry_head(name, U64.from_u32(sz)), Ustar.entry_if(Ustar.needs_pax(name), name, U64.from_u32(sz)), Ustar.header(name, U64.from_u32(sz)), HX.EH0(name, sz), Equal.cong(Bool, String, b => Ustar.entry_if(b, name, U64.from_u32(sz)), Ustar.needs_pax(name), False{}, hp))
  +eh0 = Equal.trans(List<&2, U32>, T.xmember_bytes(name, data), BL.app(BL.str_bytes(Ustar.entry_head(name, U64.from_u32(sz))), DP), BL.app(Hb, DP), HX.XMB(name, data, hz), Equal.cong(String, List<&2, U32>, s => BL.app(BL.str_bytes(s), DP), Ustar.entry_head(name, U64.from_u32(sz)), Ustar.header(name, U64.from_u32(sz)), eE))
  +eH = Equal.trans(List<&2, U32>, Hb, BL.str_bytes(String.append(F, T1.HT(F, sz))), BL.app(sF, sH), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.header(name, U64.from_u32(sz)), String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), Lk.sb.app(F, T1.HT(F, sz)))
  +eZ = Equal.trans(List<&2, U32>, BL.app(BL.app(Hb, DP), rest), BL.app(Hb, BL.app(DP, rest)), BL.app(sF, BL.app(sH, BL.app(DP, rest))), Lk.app.assoc(Hb, DP, rest),
    Equal.trans(List<&2, U32>, BL.app(Hb, BL.app(DP, rest)), BL.app(BL.app(sF, sH), BL.app(DP, rest)), BL.app(sF, BL.app(sH, BL.app(DP, rest))), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.app(DP, rest)), Hb, BL.app(sF, sH), eH), Lk.app.assoc(sF, sH, BL.app(DP, rest))))
  +hx1 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)), BL.app(pre, BL.app(BL.app(Hb, DP), rest)), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, BL.app(l, rest)), T.xmember_bytes(name, data), BL.app(Hb, DP), eh0))
  +hxH = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, DP), rest)), BL.app(pre, BL.app(sF, BL.app(sH, BL.app(DP, rest)))), hx1, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, DP), rest), BL.app(sF, BL.app(sH, BL.app(DP, rest))), eZ))
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, DP), rest)), BL.app(pre, BL.app(Hb, BL.app(DP, rest))), hx1, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, DP), rest), BL.app(Hb, BL.app(DP, rest)), Lk.app.assoc(Hb, DP, rest)))
  +P = Pk.lenn(pre)
  +X : Nat = 1n+Pk.lenn(xs)
  +hM = Equal.trans(Bool, Nat.is_lt(Nat.add(P, 512n), X), Nat.is_lt(Nat.add(P, Pk.lenn(Hb)), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, z), X), 512n, Pk.lenn(Hb), Equal.sym(Nat, Pk.lenn(Hb), 512n, T5.LHB(name, sz, hln))), HEND(pre, Hb, BL.app(DP, rest), xs, hx2))
  Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, U64.from_u32(sz), 48, off, False{}}, Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, T.size_of(data), 48, off, False{}},
    HX.HXN(d, hd, h2, xs, HL(xs, d, room), pre, name, sz, BL.app(DP, rest), hxH, off, hoff, q, hq, n, hn, room, hs, hM),
    Equal.cong(U64.U64, Ustar.Hdr, z => Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, z, 48, off, False{}}, U64.from_u32(sz), T.size_of(data), Equal.sym(U64.U64, T.size_of(data), U64.from_u32(sz), hz)))

# a member with a pax block: header_at_x reads its own header, past the
# block, under the pax record's whole name
def RDX(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, T.size_of(data), 48, (off + 512 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_record(name), 0)) : U32), False{}} : Ustar.Hdr}:
  +sz = BL.len(data)
  +hz = HZ(d, h2, xs, pre, name, data, rest, hx, room)
  +EH = BL.str_bytes(Ustar.entry_head(name, U64.from_u32(sz)))
  +DP = BL.app(data, BL.zeros(U32.to_nat(Ustar.pad32(sz))))
  +hxm = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)), BL.app(pre, BL.app(BL.app(EH, DP), rest)), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, BL.app(l, rest)), T.xmember_bytes(name, data), BL.app(EH, DP), HX.XMB(name, data, hz)))
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(EH, DP), rest)), BL.app(pre, BL.app(EH, BL.app(DP, rest))), hxm, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(EH, DP), rest), BL.app(EH, BL.app(DP, rest)), Lk.app.assoc(EH, DP, rest)))
  +P = Pk.lenn(pre)
  +X : Nat = 1n+Pk.lenn(xs)
  +nr = Ustar.slen(Ustar.pax_record(name), 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.pad32(nr))
  +P4 = Nat.add(Nat.add(Nat.add(Nat.add(P, 512n), NR), PD), 512n)
  +E = U32.to_nat(Ustar.entry_len(name, U64.from_u32(sz)))
  +hxT = Equal.trans(Bool, Ustar.needs_x(name, U64.from_u32(sz)), Ustar.needs_pax(name), True{}, HX.ORF(Ustar.needs_pax(name)), hp)
  +eE = Equal.trans(Nat, E, U32.to_nat(Ustar.entry_len_if(True{}, name, U64.from_u32(sz))), Nat.add(Nat.add(1024n, NR), PD), Equal.cong(Bool, Nat, z => U32.to_nat(Ustar.entry_len_if(z, name, U64.from_u32(sz))), Ustar.needs_x(name, U64.from_u32(sz)), True{}, hxT),
    Equal.trans(Nat, U32.to_nat(Ustar.entry_len_if(True{}, name, U64.from_u32(sz))), U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), Nat.add(Nat.add(1024n, NR), PD), HX.ELT(name, sz, hp), EV(name, hb)))
  +e4 = Equal.trans(Nat, P4, Nat.add(P, Nat.add(Nat.add(1024n, NR), PD)), Nat.add(P, Pk.lenn(EH)), A4(P, NR, PD),
    Equal.cong(Nat, Nat, z => Nat.add(P, z), Nat.add(Nat.add(1024n, NR), PD), Pk.lenn(EH), Equal.trans(Nat, Nat.add(Nat.add(1024n, NR), PD), E, Pk.lenn(EH), Equal.sym(Nat, E, Nat.add(Nat.add(1024n, NR), PD), eE), Equal.sym(Nat, Pk.lenn(EH), E, EHL(name, U64.from_u32(sz), hc, hb)))))
  +hM2 = Equal.trans(Bool, Nat.is_lt(P4, X), Nat.is_lt(Nat.add(P, Pk.lenn(EH)), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, X), P4, Nat.add(P, Pk.lenn(EH)), e4), HEND(pre, EH, BL.app(DP, rest), xs, hx2))
  +O2 = (off + 512 + nr + Ustar.pad32(nr) : U32)
  Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, U64.from_u32(sz), 48, O2, False{}}, Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, T.size_of(data), 48, O2, False{}},
    HX.HDRX(d, hd, h2, xs, HL(xs, d, room), pre, name, data, rest, hx, off, hoff, q, hq, n, hn, room, hc, hb, NE(name, hp), hp, hz, hM2),
    Equal.cong(U64.U64, Ustar.Hdr, z => Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, z, 48, O2, False{}}, U64.from_u32(sz), T.size_of(data), Equal.sym(U64.U64, T.size_of(data), U64.from_u32(sz), hz)))

# the trailer reads as the archive's end
def RDE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +hx: {xs == BL.app(pre, BL.zeros(1024n)) : List<&2, U32>},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool})
    -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  T5.HDR0(d, hd, h2, xs, HL(xs, d, room), pre, hx, off, hoff, q, hq, n, hn, room)

# The archive model
# -----------------

# the archive is bytes, on a copy of the members
def ARBc(-ms: List<&1, T.NMember>, r: Sigma<&2, &2, List<&2, T5.Md>, c => {T5.mup(c) == ms : List<&1, T.NMember>}>, +ok: {T.members_ok(ms) == True{} : Bool}) -> {BL.bytes(T.archive(ms)) == T.archive(ms) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, T.members_ok(T5.mup(c)), T.members_ok(ms), True{}, Equal.cong(List<&1, T.NMember>, Bool, l => T.members_ok(l), T5.mup(c), ms, ec), ok)
      Equal.trans(List<&2, U32>, BL.bytes(T.archive(ms)), BL.bytes(T.archive(T5.mup(c))), T.archive(ms),
        Equal.sym(List<&2, U32>, BL.bytes(T.archive(T5.mup(c))), BL.bytes(T.archive(ms)), Equal.cong(List<&1, T.NMember>, List<&2, U32>, l => BL.bytes(T.archive(l)), T5.mup(c), ms, ec)),
        Equal.trans(List<&2, U32>, BL.bytes(T.archive(T5.mup(c))), T.archive(T5.mup(c)), T.archive(ms), T5.ARB(c, ok2), Equal.cong(List<&1, T.NMember>, List<&2, U32>, l => T.archive(l), T5.mup(c), ms, ec)))
