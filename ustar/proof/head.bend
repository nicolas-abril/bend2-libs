# A member's head (Ustar.entry_head) as the laws see it: its bytes are
# bytes (ECOK), it does not start with gzip's magic (EMG), and a name
# with no pax block fits the name field (NPS).
import Base
import ../../proof-kit/array.bend as Arr
import ../../byte-words/lists.bend as BL
import ./hx.bend as HX
import ./px.bend as PX
import ./tar5.bend as T5
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../tar.bend as T
import ./tar1.bend as T1
import ./tar2.bend as T2
import ../ustar.bend as Ustar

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
  +L = String.length(name)
  +a = Nt.ORL(U32.is_lt(100, Ustar.slen(name, 0)), Ustar.starts_magic(name), hp)
  +a2 = Equal.trans(Bool, Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), U32.is_lt(100, Ustar.slen(name, 0)), False{}, Equal.sym(Bool, U32.is_lt(100, Ustar.slen(name, 0)), Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), Arr.AR.u32.lt(100, Ustar.slen(name, 0))), a)
  +a3 = Equal.trans(Bool, Nat.is_lt(100n, L), Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(100n, z), L, U32.to_nat(Ustar.slen(name, 0)), Equal.sym(Nat, U32.to_nat(Ustar.slen(name, 0)), L, HX.NLN(name, hb))), a2)
  Nt.nlt.le(L, 100n, a3)

def NPS(+name: String, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool}) -> {T.str_ok(name, 0) == True{} : Bool}:
  Equal.trans(Bool, T.str_ok(name, 0), T.str_ok(Ustar.cut(100n, name), 0), True{}, Equal.cong(String, Bool, s => T.str_ok(s, 0), name, Ustar.cut(100n, name), Equal.sym(String, Ustar.cut(100n, name), name, CUTID(100n, name, NPL(name, hb, hp)))), HX.CUT100(name, hc))

# a header's characters are bytes (tar5's ARB)
def HCOK(+name: String, +sz: U32, +hs: {T.str_ok(name, 0) == True{} : Bool}) -> {BL.chars_ok(Ustar.header(name, sz)) == True{} : Bool}:
  +hln = T1.name.len(name, hs)
  +F = Ustar.field(100, name)
  +Hs = Ustar.header(name, sz)
  +cokF = Equal.trans(Bool, BL.chars_ok(F), BL.chars_ok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), F, String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)), T2.cok.F(name, hs))
  Equal.trans(Bool, BL.chars_ok(Hs), BL.chars_ok(String.append(F, T1.HT(F, sz))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Hs, String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), Lk.chars_ok.app(F, T1.HT(F, sz), cokF, T2.cok.HT(F, sz)))

# a pax header's tail ('x') is bytes
def cok.HTx(+F: String, +size: U32) -> {BL.chars_ok(T1.HTt(120, F, size)) == True{} : Bool}:
  +O = Ustar.octal(11n, size, "\0")
  +CK = Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(120, size)), 0), "\0 ")
  +h5 = Lk.chars_ok.app(CK, Ustar.sdrop(20n, T1.C2t(120)), T2.cok.oct(6n, Ustar.ssum(String.append(F, T1.Ktt(120, size)), 0), "\0 ", {==}), {==})
  +h4 = Lk.chars_ok.app(Ustar.stake(12n, T1.C2t(120)), String.append(CK, Ustar.sdrop(20n, T1.C2t(120))), {==}, h5)
  +h3 = Lk.chars_ok.app(O, String.append(Ustar.stake(12n, T1.C2t(120)), String.append(CK, Ustar.sdrop(20n, T1.C2t(120)))), T2.cok.oct(11n, size, "\0", {==}), h4)
  Lk.chars_ok.app(T1.C1(), String.append(O, String.append(Ustar.stake(12n, T1.C2t(120)), String.append(CK, Ustar.sdrop(20n, T1.C2t(120))))), {==}, h3)

# a member's head is bytes: its header, after a pax block if it has one
def ECOK.b(b: Bool, +name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == b : Bool}) -> {BL.chars_ok(Ustar.entry_if(b, name, sz)) == True{} : Bool}:
  match b:
    case False{}:
      HCOK(name, sz, NPS(name, hc, hb, hp))
    case True{}:
      +r = Ustar.pax_record(name)
      +nr = Ustar.slen(r, 0)
      +F = Ustar.field(100, "PaxHeader")
      +Pd = Ustar.sfill(U32.to_nat(Ustar.padding(nr)), 0, SNil{})
      +nm = Ustar.cut(100n, name)
      +hph = Equal.trans(Bool, BL.chars_ok(Ustar.header_t("x", "PaxHeader", nr)), BL.chars_ok(String.append(F, T1.HTt(120, F, nr))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Ustar.header_t("x", "PaxHeader", nr), String.append(F, T1.HTt(120, F, nr)), T1.HEQ.t(120, "PaxHeader", nr, {==})), Lk.chars_ok.app(F, T1.HTt(120, F, nr), {==}, cok.HTx(F, nr)))
      +hrp = Lk.chars_ok.app(r, Pd, HX.REC.cok(name, HX.COKN(name, hc)), T2.cok.sfill(U32.to_nat(Ustar.padding(nr)), SNil{}, {==}))
      +hpb = Lk.chars_ok.app(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd), hph, hrp)
      Lk.chars_ok.app(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz), hpb, HCOK(nm, sz, HX.CUT100(name, hc)))

def ECOK(+name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {BL.chars_ok(Ustar.entry_head(name, sz)) == True{} : Bool}:
  ECOK.b(Ustar.needs_pax(name), name, sz, hc, hb, {==})

# Gzip's magic
# ------------

# a name of at most 100 bytes that does not start with the magic: its
# header does not either (a name of under two bytes is followed by NULs)
def SMF(name: String, +sz: U32, +hm: {Ustar.starts_magic(name) == False{} : Bool}) -> {Ustar.starts_magic(String.append(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.HT(Ustar.field(100, name), sz))) == False{} : Bool}:
  match name:
    case SNil{}:
      {==}
    case SCon{Chr{+a}, SNil{}}:
      Nt.andF(U32.is_eq(a, 31))
    case SCon{Chr{+a}, SCon{Chr{+c}, +s}}:
      hm

def HMG(+name: String, +sz: U32, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hm: {Ustar.starts_magic(name) == False{} : Bool}) -> {Ustar.starts_magic(Ustar.header(name, sz)) == False{} : Bool}:
  +hln = T1.name.len(name, hs)
  +F = Ustar.field(100, name)
  +G = String.append(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.HT(F, sz))
  +E = Equal.trans(String, Ustar.header(name, sz), String.append(F, T1.HT(F, sz)), G, T1.HEQ(name, sz, hln),
    Equal.cong(String, String, z => String.append(z, T1.HT(F, sz)), F, String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)))
  Equal.trans(Bool, Ustar.starts_magic(Ustar.header(name, sz)), Ustar.starts_magic(G), False{}, Equal.cong(String, Bool, z => Ustar.starts_magic(z), Ustar.header(name, sz), G, E), SMF(name, sz, hm))

# a member's head does not start with gzip's magic: a pax block starts
# with its header's name, PaxHeader
def EMG.b(b: Bool, +name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == b : Bool}) -> {Ustar.starts_magic(Ustar.entry_if(b, name, sz)) == False{} : Bool}:
  match b:
    case False{}:
      HMG(name, sz, NPS(name, hc, hb, hp), Nt.ORR(U32.is_lt(100, Ustar.slen(name, 0)), Ustar.starts_magic(name), hp))
    case True{}:
      +r = Ustar.pax_record(name)
      +nr = Ustar.slen(r, 0)
      +F = Ustar.field(100, "PaxHeader")
      +Pd = Ustar.sfill(U32.to_nat(Ustar.padding(nr)), 0, SNil{})
      +H2 = Ustar.header(Ustar.cut(100n, name), sz)
      +e = Equal.cong(String, Bool, z => Ustar.starts_magic(String.append(String.append(z, String.append(r, Pd)), H2)), Ustar.header_t("x", "PaxHeader", nr), String.append(F, T1.HTt(120, F, nr)), T1.HEQ.t(120, "PaxHeader", nr, {==}))
      Equal.trans(Bool, Ustar.starts_magic(String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), H2)), Ustar.starts_magic(String.append(String.append(String.append(F, T1.HTt(120, F, nr)), String.append(r, Pd)), H2)), False{}, e, {==})

def EMG(+name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Ustar.starts_magic(Ustar.entry_head(name, sz)) == False{} : Bool}:
  EMG.b(Ustar.needs_pax(name), name, sz, hc, hb, {==})

# Sizes
# -----

# padding is below 512, and a size with its padding is whole words
def PADL(+n: U32) -> {Nat.is_lt(U32.to_nat(Ustar.padding(n)), 512n) == True{} : Bool}:
  HX.PDL(n)

def PADW(+n: U32) -> {Nat.double(Nat.double(Pk.q4(Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n)))))) == Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n))) : Nat}:
  T5.PADq(n)

# a pax record is under 8 KiB (header_at_x reads one of up to 8192 bytes)
def RLEN(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0)), Lk.Bd(11n)) == True{} : Bool}:
  +r = Ustar.pax_record(name)
  +NR = U32.to_nat(Ustar.slen(r, 0))
  +hr = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(r), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(r), 0n), String.length(r), Arr.C4.Nat.add_zero(String.length(r))), PX.REC.el(name, hb))
  +hk = Equal.trans(Nat, NR, Nat.add(String.length(r), 0n), String.length(r), PX.SLN(r, 0, 0n, {==}, hr), Arr.C4.Nat.add_zero(String.length(r)))
  Equal.trans(Bool, Nat.is_lt(NR, Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), NR, String.length(r), hk), PX.REC.el(name, hb))

# a pax head's length, as Nats
def EV(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat((1024 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)) : U32)) == Nat.add(Nat.add(1024n, U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0))), U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)))) : Nat}:
  +nr = Ustar.slen(Ustar.pax_record(name), 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.padding(nr))
  +g1 = Nt.add.le(1024n, NR, 1024n, 8191n, Nt.le.refl(1024n), RLEN(name, hb))
  +g2 = Nt.add.le(Nat.add(1024n, NR), PD, 9215n, 511n, g1, HX.PDL(nr))
  +b2 = Nt.ltB(Nat.add(Nat.add(1024n, NR), PD), 9726n, Lk.Bd(12n), g2, {==})
  +b1 = Nt.ltB(Nat.add(1024n, NR), Nat.add(Nat.add(1024n, NR), PD), Lk.Bd(12n), Nt.le.addr(Nat.add(1024n, NR), PD), b2)
  +u1 = Lk.uadd(12n, {==}, 1024, nr, 1024n, NR, {==}, {==}, b1)
  Lk.uadd(12n, {==}, (1024 + nr : U32), Ustar.padding(nr), Nat.add(1024n, NR), PD, u1, {==}, b2)

# (((L + 512) + NR) + PD) + 512 = L + ((1024 + NR) + PD)
def A4(+L: Nat, +NR: Nat, +PD: Nat) -> {Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n) == Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)) : Nat}:
  +Y = Nat.add(NR, PD)
  +X = Nat.add(512n, Y)
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), Nat.add(Nat.add(L, 512n), Y), Nat.add(L, X), Arr.C4.Nat.add_assoc(Nat.add(L, 512n), NR, PD), Arr.C4.Nat.add_assoc(L, 512n, Y))
  Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n), Nat.add(Nat.add(L, X), 512n), Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), Nat.add(L, X), e1),
    Equal.trans(Nat, Nat.add(Nat.add(L, X), 512n), Nat.add(L, Nat.add(X, 512n)), Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)), Arr.C4.Nat.add_assoc(L, X, 512n),
      Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.add(X, 512n), Nat.add(512n, X), Arr.C4.Nat.add_comm(X, 512n))))

# the head is entry_len bytes
def HLEN(+name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {String.length(Ustar.entry_head(name, sz)) == U32.to_nat(Ustar.entry_len(name)) : Nat}:
  +EH = Ustar.entry_head(name, sz)
  Equal.trans(Nat, String.length(EH), Pk.lenn(BL.str_bytes(EH)), U32.to_nat(Ustar.entry_len(name)), Equal.sym(Nat, Pk.lenn(BL.str_bytes(EH)), String.length(EH), Lk.lenn.sb(EH)), HX.EHL(name, sz, hc, hb))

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

# a member with no pax block: header_at_x reads its header at off
def RDH(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, BL.len(data), 48, off, False{}} : Ustar.Hdr}:
  +sz = BL.len(data)
  +hs = NPS(name, hc, hb, hp)
  +hln = T1.name.len(name, hs)
  +Hb = BL.str_bytes(Ustar.header(name, sz))
  +DP = BL.app(data, BL.zeros(U32.to_nat(Ustar.padding(sz))))
  +F = Ustar.field(100, name)
  +sF = BL.str_bytes(F)
  +sH = BL.str_bytes(T1.HT(F, sz))
  +eh0 = Equal.cong(Bool, List<&2, U32>, z => BL.app(BL.str_bytes(Ustar.entry_if(z, name, sz)), DP), Ustar.needs_pax(name), False{}, hp)
  +eH = Equal.trans(List<&2, U32>, Hb, BL.str_bytes(String.append(F, T1.HT(F, sz))), BL.app(sF, sH), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.header(name, sz), String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), Lk.sb.app(F, T1.HT(F, sz)))
  +eZ = Equal.trans(List<&2, U32>, BL.app(BL.app(Hb, DP), rest), BL.app(Hb, BL.app(DP, rest)), BL.app(sF, BL.app(sH, BL.app(DP, rest))), Lk.app.assoc(Hb, DP, rest),
    Equal.trans(List<&2, U32>, BL.app(Hb, BL.app(DP, rest)), BL.app(BL.app(sF, sH), BL.app(DP, rest)), BL.app(sF, BL.app(sH, BL.app(DP, rest))), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.app(DP, rest)), Hb, BL.app(sF, sH), eH), Lk.app.assoc(sF, sH, BL.app(DP, rest))))
  +hx1 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)), BL.app(pre, BL.app(BL.app(Hb, DP), rest)), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, BL.app(l, rest)), T.xmember_bytes(name, data), BL.app(Hb, DP), eh0))
  +hxH = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, DP), rest)), BL.app(pre, BL.app(sF, BL.app(sH, BL.app(DP, rest)))), hx1, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, DP), rest), BL.app(sF, BL.app(sH, BL.app(DP, rest))), eZ))
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, DP), rest)), BL.app(pre, BL.app(Hb, BL.app(DP, rest))), hx1, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, DP), rest), BL.app(Hb, BL.app(DP, rest)), Lk.app.assoc(Hb, DP, rest)))
  +P = Pk.lenn(pre)
  +X : Nat = 1n+Pk.lenn(xs)
  +hM = Equal.trans(Bool, Nat.is_lt(Nat.add(P, 512n), X), Nat.is_lt(Nat.add(P, Pk.lenn(Hb)), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, z), X), 512n, Pk.lenn(Hb), Equal.sym(Nat, Pk.lenn(Hb), 512n, T5.LHB(name, sz, hln))), HEND(pre, Hb, BL.app(DP, rest), xs, hx2))
  HX.HXN(d, hd, h2, xs, HL(xs, d, room), pre, name, sz, BL.app(DP, rest), hxH, off, hoff, q, hq, n, hn, room, hs, hM)

# a member with a pax block: header_at_x reads its own header, past the
# block, under the pax record's whole name
def RDX(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, BL.len(data), 48, (off + 512 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)) : U32), False{}} : Ustar.Hdr}:
  +sz = BL.len(data)
  +EH = BL.str_bytes(Ustar.entry_head(name, sz))
  +DP = BL.app(data, BL.zeros(U32.to_nat(Ustar.padding(sz))))
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)), BL.app(pre, BL.app(EH, BL.app(DP, rest))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(EH, DP), rest), BL.app(EH, BL.app(DP, rest)), Lk.app.assoc(EH, DP, rest)))
  +P = Pk.lenn(pre)
  +X : Nat = 1n+Pk.lenn(xs)
  +nr = Ustar.slen(Ustar.pax_record(name), 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.padding(nr))
  +P4 = Nat.add(Nat.add(Nat.add(Nat.add(P, 512n), NR), PD), 512n)
  +E = U32.to_nat(Ustar.entry_len(name))
  +eE = Equal.trans(Nat, E, U32.to_nat(Ustar.entry_len_if(True{}, name)), Nat.add(Nat.add(1024n, NR), PD), Equal.cong(Bool, Nat, z => U32.to_nat(Ustar.entry_len_if(z, name)), Ustar.needs_pax(name), True{}, hp), EV(name, hb))
  +e4 = Equal.trans(Nat, P4, Nat.add(P, Nat.add(Nat.add(1024n, NR), PD)), Nat.add(P, Pk.lenn(EH)), A4(P, NR, PD),
    Equal.cong(Nat, Nat, z => Nat.add(P, z), Nat.add(Nat.add(1024n, NR), PD), Pk.lenn(EH), Equal.trans(Nat, Nat.add(Nat.add(1024n, NR), PD), E, Pk.lenn(EH), Equal.sym(Nat, E, Nat.add(Nat.add(1024n, NR), PD), eE), Equal.sym(Nat, Pk.lenn(EH), E, HX.EHL(name, sz, hc, hb)))))
  +hM2 = Equal.trans(Bool, Nat.is_lt(P4, X), Nat.is_lt(Nat.add(P, Pk.lenn(EH)), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, X), P4, Nat.add(P, Pk.lenn(EH)), e4), HEND(pre, EH, BL.app(DP, rest), xs, hx2))
  HX.HDRX(d, hd, h2, xs, HL(xs, d, room), pre, name, data, rest, hx, off, hoff, q, hq, n, hn, room, hc, hb, NE(name, hp), hp, hM2)

# the trailer reads as the archive's end
def RDE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +hx: {xs == BL.app(pre, BL.zeros(1024n)) : List<&2, U32>},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool})
    -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}:
  T5.HDR0(d, hd, h2, xs, HL(xs, d, room), pre, hx, off, hoff, q, hq, n, hn, room)

# The archive model
# -----------------

# the archive is bytes, on a copy of the members
def ARBc(-ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, T5.Md>, c => {T5.mup(c) == ms : List<&1, T.Member>}>, +ok: {T.members_ok(ms) == True{} : Bool}) -> {BL.bytes(T.archive(ms)) == T.archive(ms) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, T.members_ok(T5.mup(c)), T.members_ok(ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.members_ok(l), T5.mup(c), ms, ec), ok)
      Equal.trans(List<&2, U32>, BL.bytes(T.archive(ms)), BL.bytes(T.archive(T5.mup(c))), T.archive(ms),
        Equal.sym(List<&2, U32>, BL.bytes(T.archive(T5.mup(c))), BL.bytes(T.archive(ms)), Equal.cong(List<&1, T.Member>, List<&2, U32>, l => BL.bytes(T.archive(l)), T5.mup(c), ms, ec)),
        Equal.trans(List<&2, U32>, BL.bytes(T.archive(T5.mup(c))), T.archive(T5.mup(c)), T.archive(ms), T5.ARB(c, ok2), Equal.cong(List<&1, T.Member>, List<&2, U32>, l => T.archive(l), T5.mup(c), ms, ec)))
