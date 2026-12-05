# tar x's walk over the archive tar c writes (T.xarchive), a member at a
# time: its head is entry_len bytes (512, or a pax block and a header);
# header_at_x reads it as the member's own header, at xoff, under its
# whole name (XEH); the data starts right after the head (XST), the
# next member right after the padding (XNO, XQ), and a member is at
# least 512 bytes (XF).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar5.bend as T5
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ./px.bend as PX
import ./hx.bend as HX

# the member's own header: past its pax block, if it has one
def xoff(b: Bool, +name: String, +off: U32) -> U32:
  match b:
    case False{}:
      off
    case True{}:
      (off + 512 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)) : U32)

# a quarter of the head's length
def qE(b: Bool, +name: String) -> Nat:
  match b:
    case False{}:
      128n
    case True{}:
      Nat.add(256n, Pk.q4(Nat.add(U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0)), U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0))))))

# Names
# -----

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
  +a = HX.ORL(U32.is_lt(100, Ustar.slen(name, 0)), Ustar.starts_magic(name), hp)
  +a2 = Equal.trans(Bool, Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), U32.is_lt(100, Ustar.slen(name, 0)), False{}, Equal.sym(Bool, U32.is_lt(100, Ustar.slen(name, 0)), Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), Arr.AR.u32.lt(100, Ustar.slen(name, 0))), a)
  +a3 = Equal.trans(Bool, Nat.is_lt(100n, L), Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(100n, z), L, U32.to_nat(Ustar.slen(name, 0)), Equal.sym(Nat, U32.to_nat(Ustar.slen(name, 0)), L, HX.NLN(name, hb))), a2)
  C2.nlt.le(L, 100n, a3)

def NPS(+name: String, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool}) -> {T.str_ok(name, 0) == True{} : Bool}:
  Equal.trans(Bool, T.str_ok(name, 0), T.str_ok(Ustar.cut(100n, name), 0), True{}, Equal.cong(String, Bool, s => T.str_ok(s, 0), name, Ustar.cut(100n, name), Equal.sym(String, Ustar.cut(100n, name), name, CUTID(100n, name, NPL(name, hb, hp)))), HX.CUT100(name, hc))

def NN(b: Bool) -> {b == Bool.not(Bool.not(b)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a name tar c takes is not empty
def HNE(+name: String, +h: {Tar.name_ok(name) == True{} : Bool}) -> {String.eq(name, SNil{}) == False{} : Bool}:
  +u = Arr.BP.and.r(Bool.not(Ustar.head_is(name, 47)), Bool.not(Tar.unsafe(name)), h)
  +u2 = Equal.trans(Bool, Tar.unsafe(name), Bool.not(Bool.not(Tar.unsafe(name))), False{}, NN(Tar.unsafe(name)), Equal.cong(Bool, Bool, z => Bool.not(z), Bool.not(Tar.unsafe(name)), True{}, u))
  HX.ORL(String.eq(name, SNil{}), Tar.dotdot(name, 0), u2)

# The head's length
# -----------------

# a pax head's length, as Nats
def EV(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat((1024 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)) : U32)) == Nat.add(Nat.add(1024n, U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0))), U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)))) : Nat}:
  +r = Ustar.pax_record(name)
  +nr = Ustar.slen(r, 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.padding(nr))
  +hr = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(r), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(r), 0n), String.length(r), Arr.C4.Nat.add_zero(String.length(r))), PX.REC.el(name, hb))
  +hk = Equal.trans(Nat, NR, Nat.add(String.length(r), 0n), String.length(r), PX.SLN(r, 0, 0n, {==}, hr), Arr.C4.Nat.add_zero(String.length(r)))
  +h8 = Equal.trans(Bool, Nat.is_lt(NR, Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), NR, String.length(r), hk), PX.REC.el(name, hb))
  +g1 = C2.add.le(1024n, NR, 1024n, 8191n, C2.le.refl(1024n), h8)
  +g2 = C2.add.le(Nat.add(1024n, NR), PD, 9215n, 511n, g1, HX.PDL(nr))
  +b2 = T5.ltB(Nat.add(Nat.add(1024n, NR), PD), 9726n, Lk.Bd(12n), g2, {==})
  +b1 = T5.ltB(Nat.add(1024n, NR), Nat.add(Nat.add(1024n, NR), PD), Lk.Bd(12n), C2.le.addr(Nat.add(1024n, NR), PD), b2)
  +u1 = T5.uadd(12n, {==}, 1024, nr, 1024n, NR, {==}, {==}, b1)
  T5.uadd(12n, {==}, (1024 + nr : U32), Ustar.padding(nr), Nat.add(1024n, NR), PD, u1, {==}, b2)

# its length is at least 512
def XEL(b: Bool, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.entry_len_if(b, name)), 512n) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +nr = Ustar.slen(Ustar.pax_record(name), 0)
      +X = Nat.add(Nat.add(1024n, U32.to_nat(nr)), U32.to_nat(Ustar.padding(nr)))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), 512n), Nat.is_lt(X, 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), X, EV(name, hb)), {==})

# four quarters
def XQE(b: Bool, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.double(Nat.double(qE(b, name))) == U32.to_nat(Ustar.entry_len_if(b, name)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      +nr = Ustar.slen(Ustar.pax_record(name), 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.padding(nr))
      +q = Pk.q4(Nat.add(NR, PD))
      Equal.trans(Nat, Nat.double(Nat.double(Nat.add(256n, q))), Nat.add(1024n, Nat.add(NR, PD)), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)),
        Equal.trans(Nat, Nat.double(Nat.double(Nat.add(256n, q))), Nat.add(1024n, Nat.double(Nat.double(q))), Nat.add(1024n, Nat.add(NR, PD)), T2.DDA(256n, q), Equal.cong(Nat, Nat, z => Nat.add(1024n, z), Nat.double(Nat.double(q)), Nat.add(NR, PD), T5.PADq(nr))),
        Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Nat.add(1024n, Nat.add(NR, PD)), EV(name, hb)))

# (((L + 512) + NR) + PD) + 512 = L + ((1024 + NR) + PD)
def A4(+L: Nat, +NR: Nat, +PD: Nat) -> {Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n) == Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)) : Nat}:
  +Y = Nat.add(NR, PD)
  +X = Nat.add(512n, Y)
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), Nat.add(Nat.add(L, 512n), Y), Nat.add(L, X), Arr.C4.Nat.add_assoc(Nat.add(L, 512n), NR, PD), Arr.C4.Nat.add_assoc(L, 512n, Y))
  Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n), Nat.add(Nat.add(L, X), 512n), Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), Nat.add(L, X), e1),
    Equal.trans(Nat, Nat.add(Nat.add(L, X), 512n), Nat.add(L, Nat.add(X, 512n)), Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)), Arr.C4.Nat.add_assoc(L, X, 512n),
      Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.add(X, 512n), Nat.add(512n, X), Arr.C4.Nat.add_comm(X, 512n))))

# the data starts after the head: xoff + 512 = L + entry_len
def XST(b: Bool, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +name: String, +off: U32, +L: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(L, U32.to_nat(Ustar.entry_len_if(b, name))), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((xoff(b, name, off) + 512 : U32)) == Nat.add(L, U32.to_nat(Ustar.entry_len_if(b, name))) : Nat}:
  match b:
    case False{}:
      T5.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB)
    case True{}:
      +nr = Ustar.slen(Ustar.pax_record(name), 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.padding(nr))
      +E = Nat.add(Nat.add(1024n, NR), PD)
      +eE = EV(name, hb)
      +hB2 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, E), Lk.Bd(d)), Nat.is_lt(Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, z), Lk.Bd(d)), E, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), E, eE)), hB)
      +P4 = Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n)
      +eA = A4(L, NR, PD)
      +b4 = Equal.trans(Bool, Nat.is_lt(P4, Lk.Bd(d)), Nat.is_lt(Nat.add(L, E), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), P4, Nat.add(L, E), eA), hB2)
      +b3 = Arr.V.Lt.mono(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n, Lk.Bd(d), b4)
      +b2 = Arr.V.Lt.mono(Nat.add(Nat.add(L, 512n), NR), PD, Lk.Bd(d), b3)
      +b1 = Arr.V.Lt.mono(Nat.add(L, 512n), NR, Lk.Bd(d), b2)
      +u1 = T5.uadd(d, h2, off, 512, L, 512n, hoff, {==}, b1)
      +u2 = T5.uadd(d, h2, (off + 512 : U32), nr, Nat.add(L, 512n), NR, u1, {==}, b2)
      +u3 = T5.uadd(d, h2, (off + 512 + nr : U32), Ustar.padding(nr), Nat.add(Nat.add(L, 512n), NR), PD, u2, {==}, b3)
      +u4 = T5.uadd(d, h2, (off + 512 + nr + Ustar.padding(nr) : U32), 512, Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n, u3, {==}, b4)
      Equal.trans(Nat, U32.to_nat((off + 512 + nr + Ustar.padding(nr) + 512 : U32)), P4, Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), u4,
        Equal.trans(Nat, P4, Nat.add(L, E), Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), eA, Equal.cong(Nat, Nat, z => Nat.add(L, z), E, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), E, eE))))

# The member's bytes
# ------------------

# its head, then its data, its padding and what follows
def XB(+pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>)
    -> {T.app(pre, T.app(T.xmember_bytes(name, data), Rt)) == T.app(T.app(pre, T.str_bytes(Ustar.entry_head(name, R.len(data)))), T.app(data, T.app(T.zeros(U32.to_nat(Ustar.padding(R.len(data)))), Rt))) : List<&2, U32>}:
  +HB = T.str_bytes(Ustar.entry_head(name, R.len(data)))
  +PD = T.zeros(U32.to_nat(Ustar.padding(R.len(data))))
  +e1 = Equal.trans(List<&2, U32>, T.app(T.app(HB, T.app(data, PD)), Rt), T.app(HB, T.app(T.app(data, PD), Rt)), T.app(HB, T.app(data, T.app(PD, Rt))), T1.app.assoc(HB, T.app(data, PD), Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(HB, l), T.app(T.app(data, PD), Rt), T.app(data, T.app(PD, Rt)), T1.app.assoc(data, PD, Rt)))
  Equal.trans(List<&2, U32>, T.app(pre, T.app(T.app(HB, T.app(data, PD)), Rt)), T.app(pre, T.app(HB, T.app(data, T.app(PD, Rt)))), T.app(T.app(pre, HB), T.app(data, T.app(PD, Rt))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(HB, T.app(data, PD)), Rt), T.app(HB, T.app(data, T.app(PD, Rt))), e1),
    Equal.sym(List<&2, U32>, T.app(T.app(pre, HB), T.app(data, T.app(PD, Rt))), T.app(pre, T.app(HB, T.app(data, T.app(PD, Rt)))), T1.app.assoc(pre, HB, T.app(data, T.app(PD, Rt)))))

# the bytes up to the data: L + entry_len
def XLP2(+pre: List<&2, U32>, +name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Pk.lenn(T.app(pre, T.str_bytes(Ustar.entry_head(name, sz)))) == Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name))) : Nat}:
  +HB = T.str_bytes(Ustar.entry_head(name, sz))
  Equal.trans(Nat, Pk.lenn(T.app(pre, HB)), Nat.add(Pk.lenn(pre), Pk.lenn(HB)), Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name))), T1.lenn.app(pre, HB), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(HB), U32.to_nat(Ustar.entry_len(name)), HX.EHL(name, sz, hc, hb)))

# the bytes up to the next member
def XLP(+pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Pk.lenn(T.app(pre, T.xmember_bytes(name, data))) == Nat.add(Nat.add(Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name))), Pk.lenn(data)), Pk.lenn(T.zeros(U32.to_nat(Ustar.padding(R.len(data)))))) : Nat}:
  +HB = T.str_bytes(Ustar.entry_head(name, R.len(data)))
  +PD = T.zeros(U32.to_nat(Ustar.padding(R.len(data))))
  +L = Pk.lenn(pre)
  +E = U32.to_nat(Ustar.entry_len(name))
  +ld = Pk.lenn(data)
  +lp = Pk.lenn(PD)
  +e0 = Equal.sym(List<&2, U32>, T.app(T.app(pre, HB), T.app(data, PD)), T.app(pre, T.app(HB, T.app(data, PD))), T1.app.assoc(pre, HB, T.app(data, PD)))
  +e1 = Equal.trans(Nat, Pk.lenn(T.app(T.app(pre, HB), T.app(data, PD))), Nat.add(Pk.lenn(T.app(pre, HB)), Pk.lenn(T.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), T1.lenn.app(T.app(pre, HB), T.app(data, PD)),
    Equal.trans(Nat, Nat.add(Pk.lenn(T.app(pre, HB)), Pk.lenn(T.app(data, PD))), Nat.add(Nat.add(L, E), Pk.lenn(T.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(T.app(data, PD))), Pk.lenn(T.app(pre, HB)), Nat.add(L, E), XLP2(pre, name, R.len(data), hc, hb)),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, E), z), Pk.lenn(T.app(data, PD)), Nat.add(ld, lp), T1.lenn.app(data, PD))))
  Equal.trans(Nat, Pk.lenn(T.app(pre, T.xmember_bytes(name, data))), Pk.lenn(T.app(T.app(pre, HB), T.app(data, PD))), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), T.app(pre, T.xmember_bytes(name, data)), T.app(T.app(pre, HB), T.app(data, PD)), e0),
    Equal.trans(Nat, Pk.lenn(T.app(T.app(pre, HB), T.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Nat.add(Nat.add(Nat.add(L, E), ld), lp), e1, Equal.sym(Nat, Nat.add(Nat.add(Nat.add(L, E), ld), lp), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Arr.C4.Nat.add_assoc(Nat.add(L, E), ld, lp))))

# The header
# ----------

def XEH(b: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>,
    +hx: {xs == T.app(pre, T.app(T.xmember_bytes(name, data), Rt)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hne: {String.eq(name, SNil{}) == False{} : Bool}, +hp: {Ustar.needs_pax(name) == b : Bool},
    +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len_if(b, name))), 1n+Pk.lenn(xs)) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, R.len(data), 48, xoff(b, name, off), False{}} : Ustar.Hdr}:
  match b:
    case False{}:
      +sz = R.len(data)
      +hs = NPS(name, hc, hb, hp)
      +hln = T1.name.len(name, hs)
      +Hb = T.str_bytes(Ustar.header(name, sz))
      +DP = T.app(data, T.zeros(U32.to_nat(Ustar.padding(sz))))
      +F = Ustar.field(100, name)
      +sF = T.str_bytes(F)
      +sH = T.str_bytes(T1.HT(F, sz))
      +eh0 = Equal.cong(Bool, List<&2, U32>, z => T.app(T.str_bytes(Ustar.entry_if(z, name, sz)), DP), Ustar.needs_pax(name), False{}, hp)
      +eH = Equal.trans(List<&2, U32>, Hb, T.str_bytes(String.append(F, T1.HT(F, sz))), T.app(sF, sH), Equal.cong(String, List<&2, U32>, s => T.str_bytes(s), Ustar.header(name, sz), String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), T1.sb.app(F, T1.HT(F, sz)))
      +eZ = Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), T1.app.assoc(Hb, DP, Rt),
        Equal.trans(List<&2, U32>, T.app(Hb, T.app(DP, Rt)), T.app(T.app(sF, sH), T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, T.app(DP, Rt)), Hb, T.app(sF, sH), eH), T1.app.assoc(sF, sH, T.app(DP, Rt))))
      +hx1 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.xmember_bytes(name, data), Rt)), T.app(pre, T.app(T.app(Hb, DP), Rt)), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, T.app(l, Rt)), T.xmember_bytes(name, data), T.app(Hb, DP), eh0))
      +hxH = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(sF, T.app(sH, T.app(DP, Rt)))), hx1, Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(sF, T.app(sH, T.app(DP, Rt))), eZ))
      HX.HXN(d, hd, h2, xs, hl, pre, name, sz, T.app(DP, Rt), hxH, off, hoff, Q, hQ, n, hn, hN, hs, hM)
    case True{}:
      +L = Pk.lenn(pre)
      +nr = Ustar.slen(Ustar.pax_record(name), 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.padding(nr))
      +X : Nat = 1n+Pk.lenn(xs)
      +P4 = Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n)
      +e = Equal.trans(Nat, P4, Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)), Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), A4(L, NR, PD), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.add(Nat.add(1024n, NR), PD), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Nat.add(Nat.add(1024n, NR), PD), EV(name, hb))))
      +hM2 = Equal.trans(Bool, Nat.is_lt(P4, X), Nat.is_lt(Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, X), P4, Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), e), hM)
      HX.HDRX(d, hd, h2, xs, hl, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hc, hb, hne, hp, hM2)

# The next member
# ---------------

# next_off from the member's own header: past its data and padding
def XNO(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +o: U32, +P2: Nat, +hst: {U32.to_nat((o + 512 : U32)) == P2 : Nat}, +sz: U32, +ld: Nat, +hsz: {U32.to_nat(sz) == ld : Nat}, +lp: Nat, +hlp: {U32.to_nat(Ustar.padding(sz)) == lp : Nat}, +hB: {Nat.is_lt(Nat.add(Nat.add(P2, ld), lp), Lk.Bd(d)) == True{} : Bool})
    -> {U32.to_nat(Tar.next_off(o, sz)) == Nat.add(Nat.add(P2, ld), lp) : Nat}:
  +b1 = Arr.V.Lt.mono(Nat.add(P2, ld), lp, Lk.Bd(d), hB)
  +u2 = T5.uadd(d, h2, (o + 512 : U32), sz, P2, ld, hst, hsz, b1)
  T5.uadd(d, h2, (o + 512 + sz : U32), Ustar.padding(sz), Nat.add(P2, ld), lp, u2, hlp, hB)

# the next quarter offset
def XQ(+Q: Nat, +L: Nat, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +sz: U32, +ld: Nat, +hsz: {U32.to_nat(sz) == ld : Nat}, +lp: Nat, +hlp: {U32.to_nat(Ustar.padding(sz)) == lp : Nat})
    -> {Nat.double(Nat.double(Nat.add(Nat.add(Q, qE(Ustar.needs_pax(name), name)), Pk.q4(Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz))))))) == Nat.add(Nat.add(Nat.add(L, U32.to_nat(Ustar.entry_len(name))), ld), lp) : Nat}:
  +q = qE(Ustar.needs_pax(name), name)
  +E = U32.to_nat(Ustar.entry_len(name))
  +Xp = Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz)))
  +e1 = Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, q))), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(q))), Nat.add(L, E), T2.DDA(Q, q),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(q))), Nat.add(L, Nat.double(Nat.double(q))), Nat.add(L, E), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(q))), Nat.double(Nat.double(Q)), L, hQ), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(q)), E, XQE(Ustar.needs_pax(name), name, hb))))
  +e2 = Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Xp))), Xp, Nat.add(ld, lp), T5.PADq(sz), T5.uaeq(sz, Ustar.padding(sz), ld, lp, hsz, hlp))
  Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Nat.add(Q, q), Pk.q4(Xp)))), Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(Nat.add(L, E), ld), lp), T2.DDA(Nat.add(Q, q), Pk.q4(Xp)),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Nat.add(Nat.add(Nat.add(L, E), ld), lp),
      Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Pk.q4(Xp)))), Nat.double(Nat.double(Nat.add(Q, q))), Nat.add(L, E), e1), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, E), z), Nat.double(Nat.double(Pk.q4(Xp))), Nat.add(ld, lp), e2)),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.add(L, E), ld), lp), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Arr.C4.Nat.add_assoc(Nat.add(L, E), ld, lp))))

# a member is at least 512 bytes: the fuel left bounds the rest
def XF(+name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +p: Nat, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.app(T.xmember_bytes(name, data), Rt)), Nat.add(512n, Nat.mul(p, 512n))) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(Rt), Nat.mul(p, 512n)) == True{} : Bool}:
  +MB = T.xmember_bytes(name, data)
  +E = U32.to_nat(Ustar.entry_len(name))
  +lr = Pk.lenn(Rt)
  +lp = Pk.lenn(T.zeros(U32.to_nat(Ustar.padding(R.len(data)))))
  +Y = Nat.add(Pk.lenn(data), lp)
  +eM = Equal.trans(Nat, Pk.lenn(MB), Nat.add(Nat.add(Nat.add(0n, E), Pk.lenn(data)), lp), Nat.add(E, Y), XLP([], name, data, hc, hb), Arr.C4.Nat.add_assoc(E, Pk.lenn(data), lp))
  +h1 = C2.le.trans(512n, E, Pk.lenn(MB), C2.nlt.le(512n, E, XEL(Ustar.needs_pax(name), name, hb)), Equal.trans(Bool, Nat.is_lt(E, 1n+Pk.lenn(MB)), Nat.is_lt(E, 1n+Nat.add(E, Y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, 1n+z), Pk.lenn(MB), Nat.add(E, Y), eM), C2.le.addr(E, Y)))
  +h2 = C2.add.le.l(512n, Pk.lenn(MB), lr, h1)
  +hf2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(MB), lr), Nat.add(512n, Nat.mul(p, 512n))), Nat.is_lt(Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Nat.mul(p, 512n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(512n, Nat.mul(p, 512n))), Nat.add(Pk.lenn(MB), lr), Pk.lenn(T.app(MB, Rt)), Equal.sym(Nat, Pk.lenn(T.app(MB, Rt)), Nat.add(Pk.lenn(MB), lr), T1.lenn.app(MB, Rt))), hf)
  T5.lt.addl.inv(512n, lr, Nat.mul(p, 512n), C2.lelt(Nat.add(512n, lr), Nat.add(Pk.lenn(MB), lr), Nat.add(512n, Nat.mul(p, 512n)), h2, hf2))

# a head is below 10240 bytes (a pax head at most 9726)
def XEU(b: Bool, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.entry_len_if(b, name)), 10240n) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +r = Ustar.pax_record(name)
      +nr = Ustar.slen(r, 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.padding(nr))
      +X = Nat.add(Nat.add(1024n, NR), PD)
      +hr = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(r), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(r), 0n), String.length(r), Arr.C4.Nat.add_zero(String.length(r))), PX.REC.el(name, hb))
      +hk = Equal.trans(Nat, NR, Nat.add(String.length(r), 0n), String.length(r), PX.SLN(r, 0, 0n, {==}, hr), Arr.C4.Nat.add_zero(String.length(r)))
      +h8 = Equal.trans(Bool, Nat.is_lt(NR, Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), NR, String.length(r), hk), PX.REC.el(name, hb))
      +g1 = C2.add.le(1024n, NR, 1024n, 8191n, C2.le.refl(1024n), h8)
      +g2 = C2.add.le(Nat.add(1024n, NR), PD, 9215n, 511n, g1, HX.PDL(nr))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), 10240n), Nat.is_lt(X, 10240n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 10240n), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), X, EV(name, hb)), T5.ltB(X, 9726n, 10240n, g2, {==}))
