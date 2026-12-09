# conforms, part 3: the tool's archive (T.xarchive) is a SPEC.bend
# Archive of the members, as regular files. A member with no pax block is
# an Entry (ENT); one with a pax block is a PaxX whose one record names it,
# then its Entry (PAX); STEP picks by needs_pax; TAR walks the members;
# IBX: the bytes are bytes. Bounds: the archive plus 1023 is below Bd(K)
# (1 GiB, BL.large, below 2^31), so every length in it is counted without
# wrapping, pax_record's slen included: a name of 4 GiB or more is past it.
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./tar5.bend as T5
import ./sl.bend as SL
import ./px.bend as PX
import ./hx.bend as HX
import ./head.bend as Hd
import ./rc.bend as RC
import ./cf1.bend as CF1
import ./cf2.bend as CF2

# LAWS.bend's ents (PROOF.bend shows them equal)
def ents(ms: List<&1, T.Member>) -> List<&2, U.Ent>:
  match ms:
    case Nil{}:
      []
    case Con{T.Member{name, data}, t}:
      U.Ent{48, BL.str_bytes(name), data} <> ents(t)

# Lengths
# -------

def LE.l(+a: List<&2, U32>, +b: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(a), 1n+Pk.lenn(BL.app(a, b))) == True{} : Bool}:
  Nt.le.rwr(Pk.lenn(BL.app(a, b)), Nat.add(Pk.lenn(a), Pk.lenn(b)), Pk.lenn(a), Lk.lenn.app(a, b), Nt.le.addr(Pk.lenn(a), Pk.lenn(b)))

def LE.r(+a: List<&2, U32>, +b: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(b), 1n+Pk.lenn(BL.app(a, b))) == True{} : Bool}:
  Nt.le.rwr(Pk.lenn(BL.app(a, b)), Nat.add(Pk.lenn(a), Pk.lenn(b)), Pk.lenn(b), Lk.lenn.app(a, b), Lk.le.addl(Pk.lenn(a), Pk.lenn(b)))

def LS.l(+s1: String, +s2: String) -> {Nat.is_lt(Pk.lenn(BL.str_bytes(s1)), 1n+Pk.lenn(BL.str_bytes(String.append(s1, s2)))) == True{} : Bool}:
  Nt.le.rwr(Pk.lenn(BL.str_bytes(String.append(s1, s2))), Pk.lenn(BL.app(BL.str_bytes(s1), BL.str_bytes(s2))), Pk.lenn(BL.str_bytes(s1)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.str_bytes(String.append(s1, s2)), BL.app(BL.str_bytes(s1), BL.str_bytes(s2)), Lk.sb.app(s1, s2)), LE.l(BL.str_bytes(s1), BL.str_bytes(s2)))

def LS.r(+s1: String, +s2: String) -> {Nat.is_lt(Pk.lenn(BL.str_bytes(s2)), 1n+Pk.lenn(BL.str_bytes(String.append(s1, s2)))) == True{} : Bool}:
  Nt.le.rwr(Pk.lenn(BL.str_bytes(String.append(s1, s2))), Pk.lenn(BL.app(BL.str_bytes(s1), BL.str_bytes(s2))), Pk.lenn(BL.str_bytes(s2)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.str_bytes(String.append(s1, s2)), BL.app(BL.str_bytes(s1), BL.str_bytes(s2)), Lk.sb.app(s1, s2)), LE.r(BL.str_bytes(s1), BL.str_bytes(s2)))

# X at most Y, Y + 1023 below B: X + 1023 below B
def BX(+X: Nat, +Y: Nat, +B: Nat, +h1: {Nat.is_lt(X, 1n+Y) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(Y, 1023n), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, 1023n), B) == True{} : Bool}:
  Nt.ltB(Nat.add(X, 1023n), Nat.add(Y, 1023n), B, Nt.add.le.l(X, Y, 1023n, h1), h2)

def BV(+X: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(X, 1023n), B) == True{} : Bool}) -> {Nat.is_lt(X, B) == True{} : Bool}:
  Nt.ltB(X, Nat.add(X, 1023n), B, Nt.le.addr(X, 1023n), h)

def B18(+X: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(X, 1023n), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, 18n), B) == True{} : Bool}:
  Nt.ltB(Nat.add(X, 18n), Nat.add(X, 1023n), B, Nt.lt.le1(Nat.add(X, 18n), Nat.add(X, 1023n), Nt.lt.addl(X, 18n, 1023n, {==})), h)

# Names
# -----

def NCUT(m: Nat, s: String, +h: {T.nchars_ok(s) == True{} : Bool}) -> {T.nchars_ok(Ustar.cut(m, s)) == True{} : Bool}:
  match m, s:
    case 0n, r:
      {==}
    case 1n+p, SNil{}:
      {==}
    case 1n+(+p), SCon{Chr{+c}, +t}:
      Arr.BP.and.mk(Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256)), T.nchars_ok(Ustar.cut(p, t)), Arr.BP.and.l(Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256)), T.nchars_ok(t), h), NCUT(p, t, Arr.BP.and.r(Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256)), T.nchars_ok(t), h)))

# a name that needs a pax block has bytes
def NEP(name: String, +hp: {Ustar.needs_pax(name) == True{} : Bool}) -> {List.is_empty(&2, U32, BL.str_bytes(name)) == False{} : Bool}:
  match name:
    case SNil{}:
      Arr.C1.Bool.clash.ft({List.is_empty(&2, U32, BL.str_bytes(SNil{})) == False{} : Bool}, hp)
    case SCon{Chr{c}, t}:
      {==}

# Byte lists
# ----------

def LA3(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>) -> {List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))) == BL.app(a, BL.app(b, BL.app(c, d))) : List<&2, U32>}:
  +e2 = Equal.trans(List<&2, U32>, List.append(&2, U32, b, List.append(&2, U32, c, d)), List.append(&2, U32, b, BL.app(c, d)), BL.app(b, BL.app(c, d)), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, b, l), List.append(&2, U32, c, d), BL.app(c, d), SL.LA(c, d)), SL.LA(b, BL.app(c, d)))
  Equal.trans(List<&2, U32>, List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))), List.append(&2, U32, a, BL.app(b, BL.app(c, d))), BL.app(a, BL.app(b, BL.app(c, d))), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, a, l), List.append(&2, U32, b, List.append(&2, U32, c, d)), BL.app(b, BL.app(c, d)), e2), SL.LA(a, BL.app(b, BL.app(c, d))))

# a string that is a ++ b, before X
def J(+s: String, +a: String, +b: String, +X: List<&2, U32>, +e: {s == String.append(a, b) : String}) -> {BL.app(BL.str_bytes(s), X) == BL.app(BL.str_bytes(a), BL.app(BL.str_bytes(b), X)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(s), X), BL.app(BL.str_bytes(String.append(a, b)), X), BL.app(BL.str_bytes(a), BL.app(BL.str_bytes(b), X)), Equal.cong(String, List<&2, U32>, z => BL.app(BL.str_bytes(z), X), s, String.append(a, b), e), HX.SB(a, b, X))

# Entries
# -------

# a header for name, the data, its padding, then an archive's rest
def ENT(+ov: U.Ov, +name: String, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +P: List<&2, U32>, +hP: {U.pick_path(ov, BL.str_bytes(name)) == P : List<&2, U32>}, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hd: {U32.to_nat(BL.len(data)) == Pk.lenn(data) : Nat}) -> U.Tar<ov, BL.app(BL.str_bytes(Ustar.header(name, BL.len(data))), BL.app(data, BL.app(BL.zeros(U32.to_nat(Ustar.padding(BL.len(data)))), R))), U.Ent{48, P, data} <> es1>:
  +sz = BL.len(data)
  +H = BL.str_bytes(Ustar.header(name, sz))
  +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +h = CF1.HDRT(48, name, sz, hl, hn, {==}, 512n, {==}, 15n, {==}, {==}, {==})
  +hb = Equal.sym(List<&2, U32>, List.append(&2, U32, H, List.append(&2, U32, data, List.append(&2, U32, Z, R))), BL.app(H, BL.app(data, BL.app(Z, R))), LA3(H, data, Z, R))
  +hd2 = Equal.trans(Nat, List.length(&2, U32, data), Pk.lenn(data), U32.to_nat(sz), SL.LEN(data), Equal.sym(Nat, U32.to_nat(sz), Pk.lenn(data), hd))
  +hp = Equal.trans(Nat, List.length(&2, U32, Z), Pk.lenn(Z), U.pad512(U32.to_nat(sz)), SL.LEN(Z), Equal.trans(Nat, Pk.lenn(Z), U32.to_nat(Ustar.padding(sz)), U.pad512(U32.to_nat(sz)), Lk.lenn.zeros(U32.to_nat(Ustar.padding(sz))), CF2.PADN(sz)))
  +he = Equal.cong(List<&2, U32>, List<&2, U.Ent>, p => U.Ent{48, p, data} <> es1, P, U.pick_path(ov, BL.str_bytes(name)), Equal.sym(List<&2, U32>, U.pick_path(ov, BL.str_bytes(name)), P, hP))
  U.Entry{H, 48, BL.str_bytes(name), U32.to_nat(sz), h, {==}, data, Z, R, hb, hd2, hp, es1, r, he}

# a pax block naming the member, then its entry
def PAX(+name: String, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +hp: {Ustar.needs_pax(name) == True{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hd: {U32.to_nat(BL.len(data)) == Pk.lenn(data) : Nat}, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(String.length(name), 18n), Lk.Bd(K)) == True{} : Bool}, +hr: {Nat.is_lt(String.length(Ustar.pax_record(name)), Lk.Bd(K)) == True{} : Bool}) -> U.Tar<U.NoPax{}, BL.app(BL.str_bytes(Ustar.header_t("x", "PaxHeader", Ustar.slen(Ustar.pax_record(name), 0))), BL.app(BL.str_bytes(Ustar.pax_record(name)), BL.app(BL.str_bytes(Ustar.sfill(U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0))), 0, SNil{})), BL.app(BL.str_bytes(Ustar.header(Ustar.cut(100n, name), BL.len(data))), BL.app(data, BL.app(BL.zeros(U32.to_nat(Ustar.padding(BL.len(data)))), R)))))), U.Ent{48, BL.str_bytes(name), data} <> es1>:
  +rc = Ustar.pax_record(name)
  +nr = Ustar.slen(rc, 0)
  +L = String.length(rc)
  +k = U32.to_nat(Ustar.padding(nr))
  +Hx = BL.str_bytes(Ustar.header_t("x", "PaxHeader", nr))
  +Pd = BL.str_bytes(Ustar.sfill(k, 0, SNil{}))
  +nm = Ustar.cut(100n, name)
  +sz = BL.len(data)
  +W = BL.app(BL.str_bytes(Ustar.header(nm, sz)), BL.app(data, BL.app(BL.zeros(U32.to_nat(Ustar.padding(sz))), R)))
  +kvs = {[U.Kv{[112, 97, 116, 104], BL.str_bytes(name)}] : List<&2, U.Kv>}
  +hs = HX.CUT100(name, hn)
  +hP = Equal.cong(Bool, List<&2, U32>, b => Maybe.default(&2, List<&2, U32>, U.nonempty.if(BL.str_bytes(name), b), BL.str_bytes(nm)), List.is_empty(&2, U32, BL.str_bytes(name)), False{}, NEP(name, hp))
  +inner = ENT(U.PaxPath{U.pax_path(kvs)}, nm, data, R, es1, r, BL.str_bytes(name), hP, T1.name.len(nm, hs), NCUT(100n, name, hn), hd)
  +hX = CF1.HDRT(120, "PaxHeader", nr, {==}, {==}, {==}, 512n, {==}, 15n, {==}, {==}, {==})
  +el = PX.SLNd(K, h2, rc, 0, 0n, {==}, Nt.lt.sub(Nat.add(L, 0n), L, Lk.Bd(K), Arr.C4.Nat.add_zero(L), hr))
  +hd2 = Equal.trans(Nat, List.length(&2, U32, BL.str_bytes(rc)), Pk.lenn(BL.str_bytes(rc)), U32.to_nat(nr), SL.LEN(BL.str_bytes(rc)),
    Equal.trans(Nat, Pk.lenn(BL.str_bytes(rc)), L, U32.to_nat(nr), Lk.lenn.sb(rc),
      Equal.trans(Nat, L, Nat.add(L, 0n), U32.to_nat(nr), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), Equal.sym(Nat, U32.to_nat(nr), Nat.add(L, 0n), el))))
  +hp2 = Equal.trans(Nat, List.length(&2, U32, Pd), Pk.lenn(Pd), U.pad512(U32.to_nat(nr)), SL.LEN(Pd),
    Equal.trans(Nat, Pk.lenn(Pd), String.length(Ustar.sfill(k, 0, SNil{})), U.pad512(U32.to_nat(nr)), Lk.lenn.sb(Ustar.sfill(k, 0, SNil{})),
      Equal.trans(Nat, String.length(Ustar.sfill(k, 0, SNil{})), Nat.add(k, 0n), U.pad512(U32.to_nat(nr)), T1.sfill.len(k, 0, SNil{}),
        Equal.trans(Nat, Nat.add(k, 0n), k, U.pad512(U32.to_nat(nr)), Arr.C4.Nat.add_zero(k), CF2.PADN(nr)))))
  +hb = Equal.sym(List<&2, U32>, List.append(&2, U32, Hx, List.append(&2, U32, BL.str_bytes(rc), List.append(&2, U32, Pd, W))), BL.app(Hx, BL.app(BL.str_bytes(rc), BL.app(Pd, W))), LA3(Hx, BL.str_bytes(rc), Pd, W))
  U.PaxX{{==}, Hx, BL.str_bytes("PaxHeader"), U32.to_nat(nr), hX, BL.str_bytes(rc), Pd, W, hb, hd2, hp2, kvs, RC.REC(name, K, h2, hB), inner}

# A member
# --------

# the member's bytes before R, by needs_pax; its length plus 1023 below
# Bd(K) bounds the name, the record and the data
def STEP(b: Bool, +name: String, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +hp: {Ustar.needs_pax(name) == b : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hd: {U32.to_nat(BL.len(data)) == Pk.lenn(data) : Nat}, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hX: {Nat.is_lt(Nat.add(Pk.lenn(T.xmember_bytes(name, data)), 1023n), Lk.Bd(K)) == True{} : Bool}) -> U.Tar<U.NoPax{}, BL.app(T.xmember_bytes(name, data), R), U.Ent{48, BL.str_bytes(name), data} <> es1>:
  match b:
    case False{}:
      +sz = BL.len(data)
      +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
      +H = BL.str_bytes(Ustar.header(name, sz))
      +eE = Equal.trans(String, Ustar.entry_head(name, sz), Ustar.entry_if(Ustar.needs_pax(name), name, sz), Ustar.header(name, sz), HX.EH0(name, sz), Equal.cong(Bool, String, z => Ustar.entry_if(z, name, sz), Ustar.needs_pax(name), False{}, hp))
      +eH = Equal.trans(List<&2, U32>, BL.app(T.xmember_bytes(name, data), R), BL.app(BL.app(H, BL.app(data, Z)), R), BL.app(H, BL.app(data, BL.app(Z, R))),
        Equal.cong(String, List<&2, U32>, s => BL.app(BL.app(BL.str_bytes(s), BL.app(data, Z)), R), Ustar.entry_head(name, sz), Ustar.header(name, sz), eE),
        HX.AS2(H, data, Z, R))
      %Equal.sym(List<&2, U32>, BL.app(T.xmember_bytes(name, data), R), BL.app(H, BL.app(data, BL.app(Z, R))), eH) : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
      ENT(U.NoPax{}, name, data, R, es1, r, BL.str_bytes(name), {==}, T1.NPLc(name, hp), hn, hd)
    case True{}:
      +sz = BL.len(data)
      +B = Lk.Bd(K)
      +rc = Ustar.pax_record(name)
      +nr = Ustar.slen(rc, 0)
      +hx = Ustar.header_t("x", "PaxHeader", nr)
      +Ps = Ustar.sfill(U32.to_nat(Ustar.padding(nr)), 0, SNil{})
      +Pd = BL.str_bytes(Ustar.sfill(U32.to_nat(Ustar.padding(nr)), 0, SNil{}))
      +nm = Ustar.cut(100n, name)
      +hl2 = T1.name.len(nm, HX.CUT100(name, hn))
      +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
      +V = BL.app(data, BL.app(Z, R))
      +F = Ustar.field(100, "PaxHeader")
      +HTx = T1.HTt(120, F, nr)
      +F2 = Ustar.field(100, nm)
      +HT2 = T1.HT(F2, sz)
      +e1 = J(hx, F, HTx, BL.app(BL.str_bytes(rc), BL.app(Pd, BL.app(BL.str_bytes(Ustar.header(nm, sz)), V))), T1.HEQ.t(120, "PaxHeader", nr, {==}))
      +e2 = Equal.cong(List<&2, U32>, List<&2, U32>, w => BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(rc), BL.app(Pd, w)))), BL.app(BL.str_bytes(Ustar.header(nm, sz)), V), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), V)), J(Ustar.header(nm, sz), F2, HT2, V, T1.HEQ(nm, sz, hl2)))
      +e3 = Equal.sym(List<&2, U32>, BL.app(T.xmember_bytes(name, data), R), BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(rc), BL.app(Pd, BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), V)))))), HX.MB(name, data, R, hp, hl2))
      +eB = Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(hx), BL.app(BL.str_bytes(rc), BL.app(Pd, BL.app(BL.str_bytes(Ustar.header(nm, sz)), V)))), BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(rc), BL.app(Pd, BL.app(BL.str_bytes(Ustar.header(nm, sz)), V))))), BL.app(T.xmember_bytes(name, data), R), e1,
        Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(rc), BL.app(Pd, BL.app(BL.str_bytes(Ustar.header(nm, sz)), V))))), BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(rc), BL.app(Pd, BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), V)))))), BL.app(T.xmember_bytes(name, data), R), e2, e3))
      +EHf = String.append(String.append(hx, String.append(rc, Ps)), Ustar.header(nm, sz))
      +eE = Equal.trans(String, Ustar.entry_head(name, sz), Ustar.entry_if(Ustar.needs_pax(name), name, sz), EHf, HX.EH0(name, sz), Equal.trans(String, Ustar.entry_if(Ustar.needs_pax(name), name, sz), Ustar.entry_if(True{}, name, sz), EHf, Equal.cong(Bool, String, z => Ustar.entry_if(z, name, sz), Ustar.needs_pax(name), True{}, hp), HX.EIT(name, sz)))
      +Y = Pk.lenn(T.xmember_bytes(name, data))
      +eY = Equal.cong(String, Nat, s => Pk.lenn(BL.app(BL.str_bytes(s), BL.app(data, Z))), Ustar.entry_head(name, sz), EHf, eE)
      +l4 = Nt.le.rwr(Y, Pk.lenn(BL.app(BL.str_bytes(EHf), BL.app(data, Z))), Pk.lenn(BL.str_bytes(EHf)), eY, LE.l(BL.str_bytes(EHf), BL.app(data, Z)))
      +l3 = Nt.le.trans(Pk.lenn(BL.str_bytes(String.append(hx, String.append(rc, Ps)))), Pk.lenn(BL.str_bytes(EHf)), Y, LS.l(String.append(hx, String.append(rc, Ps)), Ustar.header(nm, sz)), l4)
      +l2 = Nt.le.trans(Pk.lenn(BL.str_bytes(String.append(rc, Ps))), Pk.lenn(BL.str_bytes(String.append(hx, String.append(rc, Ps)))), Y, LS.r(hx, String.append(rc, Ps)), l3)
      +lr = Nt.le.trans(Pk.lenn(BL.str_bytes(rc)), Pk.lenn(BL.str_bytes(String.append(rc, Ps))), Y, LS.l(rc, Ps), l2)
      +hrB = BX(Pk.lenn(BL.str_bytes(rc)), Y, B, lr, hX)
      +hr = Nt.lt.sub(String.length(rc), Pk.lenn(BL.str_bytes(rc)), B, Equal.sym(Nat, Pk.lenn(BL.str_bytes(rc)), String.length(rc), Lk.lenn.sb(rc)), BV(Pk.lenn(BL.str_bytes(rc)), B, hrB))
      +Xd = Ustar.dec(Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32)), SNil{})
      +n1 = LS.l(name, "\n")
      +n2 = Nt.le.trans(Pk.lenn(BL.str_bytes(name)), Pk.lenn(BL.str_bytes(String.append(name, "\n"))), Pk.lenn(BL.str_bytes(String.append(" path=", String.append(name, "\n")))), n1, LS.r(" path=", String.append(name, "\n")))
      +n3 = Nt.le.trans(Pk.lenn(BL.str_bytes(name)), Pk.lenn(BL.str_bytes(String.append(" path=", String.append(name, "\n")))), Pk.lenn(BL.str_bytes(rc)), n2, LS.r(Xd, String.append(" path=", String.append(name, "\n"))))
      +n4 = Nt.le.trans(Pk.lenn(BL.str_bytes(name)), Pk.lenn(BL.str_bytes(rc)), Y, n3, lr)
      +hN = BX(Pk.lenn(BL.str_bytes(name)), Y, B, n4, hX)
      +hB = Nt.lt.sub(Nat.add(String.length(name), 18n), Nat.add(Pk.lenn(BL.str_bytes(name)), 18n), B, Equal.cong(Nat, Nat, z => Nat.add(z, 18n), String.length(name), Pk.lenn(BL.str_bytes(name)), Equal.sym(Nat, Pk.lenn(BL.str_bytes(name)), String.length(name), Lk.lenn.sb(name))), B18(Pk.lenn(BL.str_bytes(name)), B, hN))
      %eB : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
      PAX(name, data, R, es1, r, hp, hn, hd, K, h2, hB, hr)

# The archive
# -----------

def TAR(c: List<&2, T5.Md>, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hX: {Nat.is_lt(Nat.add(Pk.lenn(T.xarchive(T5.mup(c))), 1023n), Lk.Bd(K)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}) -> U.Tar<U.NoPax{}, T.xarchive(T5.mup(c)), ents(T5.mup(c))>:
  match c:
    case Nil{}:
      U.End{{==}, 2n, {==}, {==}, {==}}
    case Con{T5.Md{+name, +data}, +t}:
      +sz = BL.len(data)
      +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
      +XM = T.xmember_bytes(name, data)
      +Rt = T.xarchive(T5.mup(t))
      +B = Lk.Bd(K)
      +ok1 = Arr.BP.and.l(Bool.and(T.nchars_ok(name), BL.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
      +hn = Arr.BP.and.l(T.nchars_ok(name), BL.bytes_ok(data), ok1)
      +okt = Arr.BP.and.r(Bool.and(T.nchars_ok(name), BL.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
      +hXM = BX(Pk.lenn(XM), Pk.lenn(BL.app(XM, Rt)), B, LE.l(XM, Rt), hX)
      +hXt = BX(Pk.lenn(Rt), Pk.lenn(BL.app(XM, Rt)), B, LE.r(XM, Rt), hX)
      +hdl = Nt.le.trans(Pk.lenn(data), Pk.lenn(BL.app(data, Z)), Pk.lenn(XM), LE.l(data, Z), LE.r(BL.str_bytes(Ustar.entry_head(name, sz)), BL.app(data, Z)))
      +hd = Lk.len.vd(data, K, h2, BV(Pk.lenn(data), B, BX(Pk.lenn(data), Pk.lenn(XM), B, hdl, hXM)))
      STEP(Ustar.needs_pax(name), name, data, Rt, ents(T5.mup(t)), TAR(t, K, h2, hXt, okt), {==}, hn, hd, K, h2, hXM)

# The bytes
# ---------

def NPSn(+name: String, +hc: {T.nchars_ok(name) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool}) -> {T.str_ok(name, 0) == True{} : Bool}:
  Equal.trans(Bool, T.str_ok(name, 0), T.str_ok(Ustar.cut(100n, name), 0), True{}, Equal.cong(String, Bool, s => T.str_ok(s, 0), name, Ustar.cut(100n, name), Equal.sym(String, Ustar.cut(100n, name), name, Hd.CUTID(100n, name, T1.NPLc(name, hp)))), HX.CUT100(name, hc))

# head.bend's ECOK.b, for a name of any length
def ECn.b(b: Bool, +name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == b : Bool}) -> {BL.chars_ok(Ustar.entry_if(b, name, sz)) == True{} : Bool}:
  match b:
    case False{}:
      Hd.HCOK(name, sz, NPSn(name, hc, hp))
    case True{}:
      +r = Ustar.pax_record(name)
      +nr = Ustar.slen(r, 0)
      +F = Ustar.field(100, "PaxHeader")
      +Pd = Ustar.sfill(U32.to_nat(Ustar.padding(nr)), 0, SNil{})
      +nm = Ustar.cut(100n, name)
      +hph = Equal.trans(Bool, BL.chars_ok(Ustar.header_t("x", "PaxHeader", nr)), BL.chars_ok(String.append(F, T1.HTt(120, F, nr))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Ustar.header_t("x", "PaxHeader", nr), String.append(F, T1.HTt(120, F, nr)), T1.HEQ.t(120, "PaxHeader", nr, {==})), Lk.chars_ok.app(F, T1.HTt(120, F, nr), {==}, Hd.cok.HTx(F, nr)))
      +hrp = Lk.chars_ok.app(r, Pd, HX.REC.cok(name, HX.COKN(name, hc)), T2.cok.sfill(U32.to_nat(Ustar.padding(nr)), SNil{}, {==}))
      +hpb = Lk.chars_ok.app(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd), hph, hrp)
      Lk.chars_ok.app(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz), hpb, Hd.HCOK(nm, sz, HX.CUT100(name, hc)))

def IBX(c: List<&2, T5.Md>, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}) -> {U.is_bytes(T.xarchive(T5.mup(c))) == True{} : Bool}:
  match c:
    case Nil{}:
      CF2.IB.zeros(1024n)
    case Con{T5.Md{+name, +data}, +t}:
      +sz = BL.len(data)
      +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
      +ok1 = Arr.BP.and.l(Bool.and(T.nchars_ok(name), BL.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
      +hn = Arr.BP.and.l(T.nchars_ok(name), BL.bytes_ok(data), ok1)
      +hbd = Arr.BP.and.r(T.nchars_ok(name), BL.bytes_ok(data), ok1)
      +okt = Arr.BP.and.r(Bool.and(T.nchars_ok(name), BL.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
      +hE = ECn.b(Ustar.needs_pax(name), name, sz, hn, {==})
      +hM = CF2.IB.app(BL.str_bytes(Ustar.entry_head(name, sz)), BL.app(data, Z), CF2.IB.sb(Ustar.entry_head(name, sz), hE), CF2.IB.app(data, Z, CF2.IB.ok(data, hbd), CF2.IB.zeros(U32.to_nat(Ustar.padding(sz)))))
      CF2.IB.app(T.xmember_bytes(name, data), T.xarchive(T5.mup(t)), hM, IBX(t, okt))

# The law
# -------

def CONFd(+c: List<&2, T5.Md>, +K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +big: {BL.large(T.xarchive(T5.mup(c))) == True{} : Bool}) -> U.Archive<T.xarchive(T5.mup(c)), ents(T5.mup(c))>:
  +xs = T.xarchive(T5.mup(c))
  +M = Pk.lenn(xs)
  +hM0 = Lk.M1024(K, M, Lk.large.bd(K, hK1, hq, hK2, xs, big), h1023)
  +hX = Nt.lt.sub(1n+Nat.add(M, 1023n), Nat.add(M, 1024n), 1n+Lk.Bd(K), Equal.sym(Nat, Nat.add(M, 1024n), 1n+Nat.add(M, 1023n), Arr.C4.Nat.add_succ(M, 1023n)), hM0)
  U.Archive{IBX(c, ok), TAR(c, K, hK2, hX, ok)}

def CONFu(c: List<&2, T5.Md>, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +big: {BL.large(T.xarchive(T5.mup(c))) == True{} : Bool}) -> U.Archive<T.xarchive(T5.mup(c)), ents(T5.mup(c))>:
  CONFd(c, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), ok, big)
