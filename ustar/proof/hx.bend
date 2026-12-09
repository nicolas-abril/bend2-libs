# tar x's pax-aware header read (Ustar.header_at_x) on the tool's
# archive (T.xmember_bytes). A member with a short name has its header
# alone, read as before (HXN). A member whose name needs a pax block
# (Ustar.needs_pax: over 100 bytes, or gzip's magic first) has the 'x'
# header, its record, the padding, then its own header with the name's
# first 100 bytes: header_at_x reads the 'x' header (HDRM.t at kind
# 120), the record back as the name (px.bend's REC.path), and the
# member's header (HDRM), renamed (HDRX).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ./tar1.bend as T1
import ./tar3.bend as T3
import ./tar4.bend as T4
import ./tar5.bend as T5
import ../tar.bend as T
import ../ustar.bend as Ustar
import ./px.bend as PX
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# Names
# -----

def COKN(s: String, +h: {T.nchars_ok(s) == True{} : Bool}) -> {BL.chars_ok(s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +A = Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256))
      +ha = Arr.BP.and.l(A, T.nchars_ok(t), h)
      Arr.BP.and.mk(U32.is_lt(c, 256), BL.chars_ok(t), Arr.BP.and.r(U32.is_lt(0, c), U32.is_lt(c, 256), ha), COKN(t, Arr.BP.and.r(A, T.nchars_ok(t), h)))

# the first m bytes from position K (K + m at most 100) pass str_ok
def CUTOK(m: Nat, s: String, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +hm: {Nat.is_lt(Nat.add(K, m), 101n) == True{} : Bool}, +h: {T.nchars_ok(s) == True{} : Bool}) -> {T.str_ok(Ustar.cut(m, s), k) == True{} : Bool}:
  match m, s:
    case 0n, r:
      {==}
    case 1n+(+p), SNil{}:
      {==}
    case 1n+(+p), SCon{Chr{+c}, +t}:
      +A = Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256))
      +ha = Arr.BP.and.l(A, T.nchars_ok(t), h)
      +hm1 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(K, p), 101n), Nat.is_lt(Nat.add(K, 1n+p), 101n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 101n), 1n+Nat.add(K, p), Nat.add(K, 1n+p), Equal.sym(Nat, Nat.add(K, 1n+p), 1n+Nat.add(K, p), Arr.C4.Nat.add_succ(K, p))), hm)
      +hK = Arr.V.Lt.mono(K, p, 100n, hm1)
      +hk100 = Equal.trans(Bool, U32.is_lt(k, 100), Nat.is_lt(K, 100n), True{}, Equal.trans(Bool, U32.is_lt(k, 100), Nat.is_lt(U32.to_nat(k), U32.to_nat(100)), Nat.is_lt(K, 100n), Arr.AR.u32.lt(k, 100), Equal.cong(Nat, Bool, z => Nat.is_lt(z, 100n), U32.to_nat(k), K, hk)), hK)
      +ih = CUTOK(p, t, (k + 1 : U32), 1n+K, T1.u.inc(k, K, hk, hK), hm1, Arr.BP.and.r(A, T.nchars_ok(t), h))
      Arr.BP.and.mk(Bool.and(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256)), T.str_ok(Ustar.cut(p, t), (k + 1 : U32)),
        Arr.BP.and.mk(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256),
          Arr.BP.and.mk(U32.is_lt(k, 100), U32.is_lt(0, c), hk100, Arr.BP.and.l(U32.is_lt(0, c), U32.is_lt(c, 256), ha)),
          Arr.BP.and.r(U32.is_lt(0, c), U32.is_lt(c, 256), ha)),
        ih)

def CUT100(+name: String, +h: {T.nchars_ok(name) == True{} : Bool}) -> {T.str_ok(Ustar.cut(100n, name), 0) == True{} : Bool}:
  CUTOK(100n, name, 0, 0n, {==}, {==}, h)

# Reading bytes back
# ------------------

# the bytes [j, j + |S|) of the packed archive are S
def RDS(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +S: String, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(BL.str_bytes(S), post)) : List<&2, U32>}, +j: U32, +hj: {U32.to_nat(j) == Pk.lenn(pre2) : Nat}, +k: U32, +hk: {U32.to_nat(k) == String.length(S) : Nat}, +hc: {BL.chars_ok(S) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), String.length(S)), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), j, k) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), S) : Array<U32> & String}:
  +L = Pk.lenn(pre2)
  +N = String.length(S)
  +Z = BL.app(BL.str_bytes(S), post)
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, N, L, SNil{}, j, hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, L, SNil{}), Ustar.srev(S, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), N, L, SNil{}), xs, BL.app(pre2, Z), hx2),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, Nat.add(L, 0n), SNil{}), Ustar.srev(S, SNil{}),
      Equal.cong(Nat, String, P => T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, P, SNil{}), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, Nat.add(L, 0n), SNil{}), T3.RSi(Z, N, 0n, SNil{}), Ustar.srev(S, SNil{}), T3.RSE(pre2, Z, N, 0n, SNil{}), T3.RSs(S, post, SNil{}, hc))))
  +e3 = Equal.trans(Ustar.Hs2, Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(S, SNil{})}, e1, Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{}), Ustar.srev(S, SNil{}), e2))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(U32.to_nat(k), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j)), Ustar.hs_of(Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), S),
    Equal.cong(Nat, Array<U32> & String, z => Ustar.hs_of(Ustar.hs_loop(z, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j)), U32.to_nat(k), N, hk),
    Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j)), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(S, SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), S),
      Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(S, SNil{})}, e3),
      Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(S, SNil{}), SNil{}), S, T3.srev2(S))))

# not(x) from x == False, over any x: no conversion unfolds x itself
def NOTF(+x: Bool, +e: {x == False{} : Bool}) -> {Bool.not(x) == True{} : Bool}:
  %Equal.sym(Bool, x, False{}, e) : {Bool.not(_) == True{} : Bool}
  {==}

# a record length below Bd(11) is at most 8 KiB
def LE8(+nr: U32, +h: {Nat.is_lt(U32.to_nat(nr), Lk.Bd(11n)) == True{} : Bool}) -> {U32.is_le(nr, 8192) == True{} : Bool}:
  +e = Arr.V.Lt.asym(U32.to_nat(nr), U32.to_nat(8192), PX.lt.le(U32.to_nat(nr), Lk.Bd(11n), U32.to_nat(8192), h, {==}))
  Equal.trans(Bool, U32.is_le(nr, 8192), Bool.not(Nat.is_lt(U32.to_nat(8192), U32.to_nat(nr))), True{}, Arr.BP.U.le(nr, 8192), NOTF(Nat.is_lt(U32.to_nat(8192), U32.to_nat(nr)), e))

def REC.cok(+name: String, +hc: {BL.chars_ok(name) == True{} : Bool}) -> {BL.chars_ok(Ustar.pax_record(name)) == True{} : Bool}:
  +l = Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))
  +X = Ustar.decw(U32.to_nat(Ustar.ndigits(l)), l, SNil{})
  Lk.chars_ok.app(X, String.append(" path=", String.append(name, "\n")), PX.cok.w(U32.to_nat(Ustar.ndigits(l)), l, SNil{}, {==}), Lk.chars_ok.app(" path=", String.append(name, "\n"), {==}, Lk.chars_ok.app(name, "\n", hc, {==})))

# Byte lists
# ----------

def AS(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {BL.app(BL.app(a, b), c) == BL.app(a, BL.app(b, c)) : List<&2, U32>}:
  Lk.app.assoc(a, b, c)

# a prefix of two parts
def AS2(+p: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +Z: List<&2, U32>) -> {BL.app(BL.app(p, BL.app(a, b)), Z) == BL.app(p, BL.app(a, BL.app(b, Z))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.app(BL.app(p, BL.app(a, b)), Z), BL.app(p, BL.app(BL.app(a, b), Z)), BL.app(p, BL.app(a, BL.app(b, Z))), AS(p, BL.app(a, b), Z), Equal.cong(List<&2, U32>, List<&2, U32>, w => BL.app(p, w), BL.app(BL.app(a, b), Z), BL.app(a, BL.app(b, Z)), AS(a, b, Z)))

# a prefix of four parts
def AS4(+p: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +e: List<&2, U32>, +Z: List<&2, U32>) -> {BL.app(BL.app(p, BL.app(a, BL.app(b, BL.app(c, e)))), Z) == BL.app(p, BL.app(a, BL.app(b, BL.app(c, BL.app(e, Z))))) : List<&2, U32>}:
  +e1 = AS(p, BL.app(a, BL.app(b, BL.app(c, e))), Z)
  +e2 = AS(a, BL.app(b, BL.app(c, e)), Z)
  +e3 = AS(b, BL.app(c, e), Z)
  +e4 = AS(c, e, Z)
  Equal.trans(List<&2, U32>, BL.app(BL.app(p, BL.app(a, BL.app(b, BL.app(c, e)))), Z), BL.app(p, BL.app(BL.app(a, BL.app(b, BL.app(c, e))), Z)), BL.app(p, BL.app(a, BL.app(b, BL.app(c, BL.app(e, Z))))), e1,
    Equal.cong(List<&2, U32>, List<&2, U32>, w => BL.app(p, w), BL.app(BL.app(a, BL.app(b, BL.app(c, e))), Z), BL.app(a, BL.app(b, BL.app(c, BL.app(e, Z)))),
      Equal.trans(List<&2, U32>, BL.app(BL.app(a, BL.app(b, BL.app(c, e))), Z), BL.app(a, BL.app(BL.app(b, BL.app(c, e)), Z)), BL.app(a, BL.app(b, BL.app(c, BL.app(e, Z)))), e2,
        Equal.cong(List<&2, U32>, List<&2, U32>, w => BL.app(a, w), BL.app(BL.app(b, BL.app(c, e)), Z), BL.app(b, BL.app(c, BL.app(e, Z))),
          Equal.trans(List<&2, U32>, BL.app(BL.app(b, BL.app(c, e)), Z), BL.app(b, BL.app(BL.app(c, e), Z)), BL.app(b, BL.app(c, BL.app(e, Z))), e3,
            Equal.cong(List<&2, U32>, List<&2, U32>, w => BL.app(b, w), BL.app(BL.app(c, e), Z), BL.app(c, BL.app(e, Z)), e4))))))

def SB(+s1: String, +s2: String, +W: List<&2, U32>) -> {BL.app(BL.str_bytes(String.append(s1, s2)), W) == BL.app(BL.str_bytes(s1), BL.app(BL.str_bytes(s2), W)) : List<&2, U32>}:
  T5.app.sb(s1, s2, W)

# six strings flattened
def FL6(+s1: String, +s2: String, +s3: String, +s4: String, +s5: String, +s6: String, +W: List<&2, U32>) -> {BL.app(BL.str_bytes(String.append(String.append(String.append(s1, s2), String.append(s3, s4)), String.append(s5, s6))), W) == BL.app(BL.str_bytes(s1), BL.app(BL.str_bytes(s2), BL.app(BL.str_bytes(s3), BL.app(BL.str_bytes(s4), BL.app(BL.str_bytes(s5), BL.app(BL.str_bytes(s6), W)))))) : List<&2, U32>}:
  +X = String.append(String.append(s1, s2), String.append(s3, s4))
  +Y = String.append(s5, s6)
  +V = BL.app(BL.str_bytes(s5), BL.app(BL.str_bytes(s6), W))
  +eY = SB(s5, s6, W)
  +e1 = Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(X, Y)), W), BL.app(BL.str_bytes(X), BL.app(BL.str_bytes(Y), W)), BL.app(BL.str_bytes(X), V), SB(X, Y, W), Equal.cong(List<&2, U32>, List<&2, U32>, w => BL.app(BL.str_bytes(X), w), BL.app(BL.str_bytes(Y), W), V, eY))
  +e2 = SB(String.append(s1, s2), String.append(s3, s4), V)
  +e3 = SB(s1, s2, BL.app(BL.str_bytes(String.append(s3, s4)), V))
  +e4 = SB(s3, s4, V)
  Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(X, Y)), W), BL.app(BL.str_bytes(X), V), BL.app(BL.str_bytes(s1), BL.app(BL.str_bytes(s2), BL.app(BL.str_bytes(s3), BL.app(BL.str_bytes(s4), V)))), e1,
    Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(X), V), BL.app(BL.str_bytes(String.append(s1, s2)), BL.app(BL.str_bytes(String.append(s3, s4)), V)), BL.app(BL.str_bytes(s1), BL.app(BL.str_bytes(s2), BL.app(BL.str_bytes(s3), BL.app(BL.str_bytes(s4), V)))), e2,
      Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(s1, s2)), BL.app(BL.str_bytes(String.append(s3, s4)), V)), BL.app(BL.str_bytes(s1), BL.app(BL.str_bytes(s2), BL.app(BL.str_bytes(String.append(s3, s4)), V))), BL.app(BL.str_bytes(s1), BL.app(BL.str_bytes(s2), BL.app(BL.str_bytes(s3), BL.app(BL.str_bytes(s4), V)))), e3,
        Equal.cong(List<&2, U32>, List<&2, U32>, w => BL.app(BL.str_bytes(s1), BL.app(BL.str_bytes(s2), w)), BL.app(BL.str_bytes(String.append(s3, s4)), V), BL.app(BL.str_bytes(s3), BL.app(BL.str_bytes(s4), V)), e4))))

# the pax member's bytes: the 'x' header (field F, tail HTx), the record
# r, its padding Pd, the member's header (F2, HT2), the data, its padding
# entry_if's pax branch unfolded once (header_t is evaluated here only);
# entry_head and xmember_bytes on variables (cheap: needs_pax is stuck)
def EIT(+name: String, +sz: U32) -> {Ustar.entry_if(True{}, name, sz) == String.append(String.append(Ustar.header_t("x", "PaxHeader", Ustar.slen(Ustar.pax_record(name), 0)), String.append(Ustar.pax_record(name), Ustar.sfill(U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0))), 0, SNil{}))), Ustar.header(Ustar.cut(100n, name), sz)) : String}:
  {==}

def EH0(+name: String, +sz: U32) -> {Ustar.entry_head(name, sz) == Ustar.entry_if(Ustar.needs_pax(name), name, sz) : String}:
  {==}

def XMB(+name: String, +data: List<&2, U32>) -> {T.xmember_bytes(name, data) == BL.app(BL.str_bytes(Ustar.entry_head(name, BL.len(data))), BL.app(data, BL.zeros(U32.to_nat(Ustar.padding(BL.len(data)))))) : List<&2, U32>}:
  {==}

def ELT(+name: String) -> {U32.to_nat(Ustar.entry_len_if(True{}, name)) == U32.to_nat((1024 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)) : U32)) : Nat}:
  {==}

def MB(+name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +hp: {Ustar.needs_pax(name) == True{} : Bool}, +hl: {Nat.is_lt(String.length(Ustar.cut(100n, name)), 101n) == True{} : Bool}) -> {BL.app(T.xmember_bytes(name, data), Rt) == BL.app(BL.str_bytes(Ustar.field(100, "PaxHeader")), BL.app(BL.str_bytes(T1.HTt(120, Ustar.field(100, "PaxHeader"), Ustar.slen(Ustar.pax_record(name), 0))), BL.app(BL.str_bytes(Ustar.pax_record(name)), BL.app(BL.str_bytes(Ustar.sfill(U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0))), 0, SNil{})), BL.app(BL.str_bytes(Ustar.field(100, Ustar.cut(100n, name))), BL.app(BL.str_bytes(T1.HT(Ustar.field(100, Ustar.cut(100n, name)), BL.len(data))), BL.app(data, BL.app(BL.zeros(U32.to_nat(Ustar.padding(BL.len(data)))), Rt)))))))) : List<&2, U32>}:
  +sz = BL.len(data)
  +r = Ustar.pax_record(name)
  +nr = Ustar.slen(r, 0)
  +F = Ustar.field(100, "PaxHeader")
  +HTx = T1.HTt(120, F, nr)
  +Pd = Ustar.sfill(U32.to_nat(Ustar.padding(nr)), 0, SNil{})
  +nm = Ustar.cut(100n, name)
  +F2 = Ustar.field(100, nm)
  +HT2 = T1.HT(F2, sz)
  +Zd = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +EH = String.append(String.append(String.append(F, HTx), String.append(r, Pd)), String.append(F2, HT2))
  +eH = Equal.trans(String, Ustar.entry_head(name, sz), Ustar.entry_if(Ustar.needs_pax(name), name, sz), EH, EH0(name, sz),
    Equal.trans(String, Ustar.entry_if(Ustar.needs_pax(name), name, sz), Ustar.entry_if(True{}, name, sz), EH,
    Equal.cong(Bool, String, b => Ustar.entry_if(b, name, sz), Ustar.needs_pax(name), True{}, hp),
    Equal.trans(String, Ustar.entry_if(True{}, name, sz), String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz)), EH, EIT(name, sz),
    Equal.trans(String, String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz)), String.append(String.append(String.append(F, HTx), String.append(r, Pd)), Ustar.header(nm, sz)), EH,
      Equal.cong(String, String, z => String.append(String.append(z, String.append(r, Pd)), Ustar.header(nm, sz)), Ustar.header_t("x", "PaxHeader", nr), String.append(F, HTx), T1.HEQ.t(120, "PaxHeader", nr, {==})),
      Equal.cong(String, String, z => String.append(String.append(String.append(F, HTx), String.append(r, Pd)), z), Ustar.header(nm, sz), String.append(F2, HT2), T1.HEQ(nm, sz, hl))))))
  +W = BL.app(data, BL.app(Zd, Rt))
  Equal.trans(List<&2, U32>, BL.app(T.xmember_bytes(name, data), Rt), BL.app(BL.app(BL.str_bytes(Ustar.entry_head(name, sz)), BL.app(data, Zd)), Rt), BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(r), BL.app(BL.str_bytes(Pd), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W)))))),
  Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, Rt), T.xmember_bytes(name, data), BL.app(BL.str_bytes(Ustar.entry_head(name, sz)), BL.app(data, Zd)), XMB(name, data)),
  Equal.trans(List<&2, U32>, BL.app(BL.app(BL.str_bytes(Ustar.entry_head(name, sz)), BL.app(data, Zd)), Rt), BL.app(BL.str_bytes(Ustar.entry_head(name, sz)), W), BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(r), BL.app(BL.str_bytes(Pd), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W)))))),
    AS2(BL.str_bytes(Ustar.entry_head(name, sz)), data, Zd, Rt),
    Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(Ustar.entry_head(name, sz)), W), BL.app(BL.str_bytes(EH), W), BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(r), BL.app(BL.str_bytes(Pd), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W)))))),
      Equal.cong(String, List<&2, U32>, z => BL.app(BL.str_bytes(z), W), Ustar.entry_head(name, sz), EH, eH),
      FL6(F, HTx, r, Pd, F2, HT2, W))))

# a U32 at most another, from their values
def ULE(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(A, 1n+B) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), True{}, Arr.BP.U.le(a, b),
    Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(Nat.is_lt(B, A)), True{},
      Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(Nat.is_lt(B, U32.to_nat(a))), Bool.not(Nat.is_lt(B, A)), Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(z, U32.to_nat(a))), U32.to_nat(b), B, hb), Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(B, z)), U32.to_nat(a), A, ha)),
      Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(B, A), False{}, Nt.le.flip(A, B, h))))

# header_at_x on a short-named member: header_at's read, as it is
def HXN(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HT(Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, off, False{}} : Ustar.Hdr}:
  Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_go(h, n), Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, off, False{}}, T5.HDRM(d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, Q, hQ, n, hn, hN, hs, hM))

# header_at_x on a pax member: the member's own header, at its own
# offset, under its whole name
def HDRX(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), Rt)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hne: {String.eq(name, SNil{}) == False{} : Bool}, +hp: {Ustar.needs_pax(name) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(pre), 512n), U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0))), U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)))), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, BL.len(data), 48, (off + 512 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)) : U32), False{}} : Ustar.Hdr}:
  +sz = BL.len(data)
  +r = Ustar.pax_record(name)
  +nr = Ustar.slen(Ustar.pax_record(name), 0)
  +F = Ustar.field(100, "PaxHeader")
  +HTx = T1.HTt(120, F, nr)
  +Pd = Ustar.sfill(U32.to_nat(Ustar.padding(nr)), 0, SNil{})
  +nm = Ustar.cut(100n, name)
  +F2 = Ustar.field(100, nm)
  +HT2 = T1.HT(F2, sz)
  +Zd = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +W3 = BL.app(data, BL.app(Zd, Rt))
  +L = Pk.lenn(pre)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.padding(nr))
  +sbF = BL.str_bytes(F)
  +sbH = BL.str_bytes(HTx)
  +sbr = BL.str_bytes(r)
  +sbP = BL.str_bytes(Pd)
  +REST2 = BL.app(sbP, BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W3)))
  +hok = CUT100(name, hc)
  +hl2 = T1.name.len(nm, hok)
  +hxL = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(T.xmember_bytes(name, data), Rt)), BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, z => BL.app(pre, z), BL.app(T.xmember_bytes(name, data), Rt), BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2))), MB(name, data, Rt, hp, hl2)))
  +hr = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(r), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(r), 0n), String.length(r), Arr.C4.Nat.add_zero(String.length(r))), PX.REC.el(name, hb))
  +hk = Equal.trans(Nat, NR, Nat.add(String.length(r), 0n), String.length(r), PX.SLN(r, 0, 0n, {==}, hr), Arr.C4.Nat.add_zero(String.length(r)))
  +eLr = Equal.trans(Nat, Pk.lenn(sbr), String.length(r), NR, Lk.lenn.sb(r), Equal.sym(Nat, NR, String.length(r), hk))
  +eLP = Equal.trans(Nat, Pk.lenn(sbP), String.length(Pd), PD, Lk.lenn.sb(Pd), Equal.trans(Nat, String.length(Pd), Nat.add(PD, 0n), PD, T1.sfill.len(PD, 0, SNil{}), Arr.C4.Nat.add_zero(PD)))
  +eLF = T5.lsbF("PaxHeader", {==})
  +eLH = T1.HT.len.t(120, F, nr)
  +eR2 = Equal.trans(Nat, Pk.lenn(BL.app(sbr, sbP)), Nat.add(Pk.lenn(sbr), Pk.lenn(sbP)), Nat.add(NR, PD), Lk.lenn.app(sbr, sbP), Equal.trans(Nat, Nat.add(Pk.lenn(sbr), Pk.lenn(sbP)), Nat.add(NR, Pk.lenn(sbP)), Nat.add(NR, PD), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(sbP)), Pk.lenn(sbr), NR, eLr), Equal.cong(Nat, Nat, z => Nat.add(NR, z), Pk.lenn(sbP), PD, eLP)))
  +eR3 = Equal.trans(Nat, Pk.lenn(BL.app(sbH, BL.app(sbr, sbP))), Nat.add(Pk.lenn(sbH), Pk.lenn(BL.app(sbr, sbP))), Nat.add(412n, Nat.add(NR, PD)), Lk.lenn.app(sbH, BL.app(sbr, sbP)), Equal.trans(Nat, Nat.add(Pk.lenn(sbH), Pk.lenn(BL.app(sbr, sbP))), Nat.add(412n, Pk.lenn(BL.app(sbr, sbP))), Nat.add(412n, Nat.add(NR, PD)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.app(sbr, sbP))), Pk.lenn(sbH), 412n, eLH), Equal.cong(Nat, Nat, z => Nat.add(412n, z), Pk.lenn(BL.app(sbr, sbP)), Nat.add(NR, PD), eR2)))
  +eY4 = Equal.trans(Nat, Pk.lenn(BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(Pk.lenn(sbF), Pk.lenn(BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(512n, Nat.add(NR, PD)), Lk.lenn.app(sbF, BL.app(sbH, BL.app(sbr, sbP))), Equal.trans(Nat, Nat.add(Pk.lenn(sbF), Pk.lenn(BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(100n, Pk.lenn(BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(512n, Nat.add(NR, PD)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.app(sbH, BL.app(sbr, sbP)))), Pk.lenn(sbF), 100n, eLF), Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(BL.app(sbH, BL.app(sbr, sbP))), Nat.add(412n, Nat.add(NR, PD)), eR3)))
  +P3 = Nat.add(Nat.add(Nat.add(L, 512n), NR), PD)
  +eAS = Equal.trans(Nat, Nat.add(L, Nat.add(512n, Nat.add(NR, PD))), Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), P3, Equal.sym(Nat, Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Nat.add(L, Nat.add(512n, Nat.add(NR, PD))), Arr.C4.Nat.add_assoc(L, 512n, Nat.add(NR, PD))), Equal.sym(Nat, P3, Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Arr.C4.Nat.add_assoc(Nat.add(L, 512n), NR, PD)))
  +eP3 = Equal.trans(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), Nat.add(L, Pk.lenn(BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), P3, Lk.lenn.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), Equal.trans(Nat, Nat.add(L, Pk.lenn(BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), Nat.add(L, Nat.add(512n, Nat.add(NR, PD))), P3, Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(512n, Nat.add(NR, PD)), eY4), eAS))
  +eP2 = Equal.trans(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), Nat.add(L, Pk.lenn(BL.app(sbF, sbH))), Nat.add(L, 512n), Lk.lenn.app(pre, BL.app(sbF, sbH)), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(BL.app(sbF, sbH)), 512n, Equal.trans(Nat, Pk.lenn(BL.app(sbF, sbH)), Nat.add(Pk.lenn(sbF), Pk.lenn(sbH)), 512n, Lk.lenn.app(sbF, sbH), Equal.trans(Nat, Nat.add(Pk.lenn(sbF), Pk.lenn(sbH)), Nat.add(100n, Pk.lenn(sbH)), 512n, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(sbH)), Pk.lenn(sbF), 100n, eLF), Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(sbH), 412n, eLH)))))
  +hfull = Arr.BP.lt.trans(Nat.add(P3, 512n), 1n+Pk.lenn(xs), Lk.Bd(d), hM, hN)
  +b3 = Arr.V.Lt.mono(P3, 512n, Lk.Bd(d), hfull)
  +b2 = Arr.V.Lt.mono(Nat.add(Nat.add(L, 512n), NR), PD, Lk.Bd(d), b3)
  +b1 = Arr.V.Lt.mono(Nat.add(L, 512n), NR, Lk.Bd(d), b2)
  +m3 = Arr.V.Lt.mono(P3, 512n, 1n+Pk.lenn(xs), hM)
  +m2 = Arr.V.Lt.mono(Nat.add(Nat.add(L, 512n), NR), PD, 1n+Pk.lenn(xs), m3)
  +hM1 = Arr.V.Lt.mono(Nat.add(L, 512n), NR, 1n+Pk.lenn(xs), m2)
  +e512 = Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, b1)
  +e2 = Lk.uadd(d, h2, (off + 512 : U32), nr, Nat.add(L, 512n), NR, e512, {==}, b2)
  +eNx = Lk.uadd(d, h2, (off + 512 + nr : U32), Ustar.padding(nr), Nat.add(Nat.add(L, 512n), NR), PD, e2, {==}, b3)
  +hoff3 = Equal.trans(Nat, U32.to_nat((off + 512 + nr + Ustar.padding(nr) : U32)), P3, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), eNx, Equal.sym(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), P3, eP3))
  +Q3 = Nat.add(Nat.add(Q, 128n), Pk.q4(Nat.add(NR, PD)))
  +eQa = Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(Nat.double(Nat.double(Q)), 512n), Nat.add(L, 512n), Nt.DDA(Q, 128n), Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.double(Nat.double(Q)), L, hQ))
  +eQ3 = Equal.trans(Nat, Nat.double(Nat.double(Q3)), Nat.add(Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD))))), Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Nt.DDA(Nat.add(Q, 128n), Pk.q4(Nat.add(NR, PD))),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD))))), Nat.add(Nat.add(L, 512n), Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD))))), Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD))))), Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(L, 512n), eQa), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, 512n), z), Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD)))), Nat.add(NR, PD), T5.PADq(nr))))
  +hQ3 = Equal.trans(Nat, Nat.double(Nat.double(Q3)), P3, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), Equal.trans(Nat, Nat.double(Nat.double(Q3)), Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), P3, eQ3, Equal.sym(Nat, P3, Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Arr.C4.Nat.add_assoc(Nat.add(L, 512n), NR, PD))), Equal.sym(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), P3, eP3))
  +hM3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), 512n), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(P3, 512n), 1n+Pk.lenn(xs)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 512n), 1n+Pk.lenn(xs)), Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), P3, eP3), hM)
  +hx3 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), BL.app(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W3))), hxL, Equal.sym(List<&2, U32>, BL.app(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W3))), BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), AS4(pre, sbF, sbH, sbr, sbP, BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W3)))))
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), BL.app(BL.app(pre, BL.app(sbF, sbH)), BL.app(sbr, REST2)), hxL, Equal.sym(List<&2, U32>, BL.app(BL.app(pre, BL.app(sbF, sbH)), BL.app(sbr, REST2)), BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), AS2(pre, sbF, sbH, BL.app(sbr, REST2))))
  +hj = Equal.trans(Nat, U32.to_nat((off + 512 : U32)), Nat.add(L, 512n), Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), e512, Equal.sym(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), Nat.add(L, 512n), eP2))
  +hbr = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), String.length(r)), Lk.Bd(d)), Nat.is_lt(Nat.add(Nat.add(L, 512n), NR), Lk.Bd(d)), True{}, Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), String.length(r)), Lk.Bd(d)), Nat.is_lt(Nat.add(Nat.add(L, 512n), String.length(r)), Lk.Bd(d)), Nat.is_lt(Nat.add(Nat.add(L, 512n), NR), Lk.Bd(d)), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, String.length(r)), Lk.Bd(d)), Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), Nat.add(L, 512n), eP2), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(L, 512n), z), Lk.Bd(d)), String.length(r), NR, Equal.sym(Nat, NR, String.length(r), hk))), b2)
  +eA = T5.HDRM.t(120, d, hd, h2, xs, hl, pre, "PaxHeader", nr, BL.app(sbr, REST2), hxL, off, hoff, Q, hQ, n, hn, hN, {==}, hM1, {==})
  +eC = RDS(d, hd, h2, xs, hl, BL.app(pre, BL.app(sbF, sbH)), r, REST2, hx2, (off + 512 : U32), hj, nr, hk, REC.cok(name, COKN(name, hc)), hbr)
  +eE = T5.HDRM(d, hd, h2, xs, hl, BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), nm, sz, W3, hx3, (off + 512 + nr + Ustar.padding(nr) : U32), hoff3, Q3, hQ3, n, hn, hN, hok, hM3)
  Equal.trans(Ustar.Hdr, Ustar.hx_go(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), n), Ustar.hx_go(Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), "PaxHeader", nr, U32.and(120, 255), off, False{}}, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, (off + 512 + nr + Ustar.padding(nr) : U32), False{}},
    Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_go(h, n), Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), "PaxHeader", nr, U32.and(120, 255), off, False{}}, eA),
    Equal.trans(Ustar.Hdr, Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 : U32), Ustar.pick(U32.is_le(nr, n), nr, 0)), (off + 512 + nr + Ustar.padding(nr) : U32), n), Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 : U32), nr), (off + 512 + nr + Ustar.padding(nr) : U32), n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, (off + 512 + nr + Ustar.padding(nr) : U32), False{}},
      Equal.cong(Bool, Ustar.Hdr, b => Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 : U32), Ustar.pick(b, nr, 0)), (off + 512 + nr + Ustar.padding(nr) : U32), n), U32.is_le(nr, n), True{}, ULE(nr, n, NR, Pk.lenn(xs), {==}, hn, Nt.lt.addr(Nat.add(L, 512n), NR, 1n+Pk.lenn(xs), m2))),
      Equal.trans(Ustar.Hdr, Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 : U32), nr), (off + 512 + nr + Ustar.padding(nr) : U32), n), Ustar.hx_name((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), r), (off + 512 + nr + Ustar.padding(nr) : U32), n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, (off + 512 + nr + Ustar.padding(nr) : U32), False{}},
        Equal.cong(Array<U32> & String, Ustar.Hdr, p => Ustar.hx_name(p, (off + 512 + nr + Ustar.padding(nr) : U32), n), Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 : U32), nr), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), r), eC),
        Equal.trans(Ustar.Hdr, Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 + nr + Ustar.padding(nr) : U32), n)), Ustar.hx_rename(name, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 + nr + Ustar.padding(nr) : U32), n)), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, (off + 512 + nr + Ustar.padding(nr) : U32), False{}},
          Equal.cong(String, Ustar.Hdr, p => Ustar.hx_rename(p, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 + nr + Ustar.padding(nr) : U32), n)), Ustar.pax_path(String.length(r), r, SNil{}), name, PX.REC.path(name, hb)),
          Equal.trans(Ustar.Hdr, Ustar.hx_rename(name, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 + nr + Ustar.padding(nr) : U32), n)), Ustar.hx_rename(name, Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), nm, sz, 48, (off + 512 + nr + Ustar.padding(nr) : U32), False{}}), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, (off + 512 + nr + Ustar.padding(nr) : U32), False{}},
            Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_rename(name, h), Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 + nr + Ustar.padding(nr) : U32), n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), nm, sz, 48, (off + 512 + nr + Ustar.padding(nr) : U32), False{}}, eE),
            Equal.cong(Bool, Ustar.Hdr, b => Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.pick_s(b, nm, name), sz, 48, (off + 512 + nr + Ustar.padding(nr) : U32), False{}}, String.eq(name, SNil{}), False{}, hne))))))

# The head's length
# -----------------

# a string's bytes, of two parts
def L2v(+a: String, +b: String, +x: Nat, +y: Nat, +ha: {Pk.lenn(BL.str_bytes(a)) == x : Nat}, +hb: {Pk.lenn(BL.str_bytes(b)) == y : Nat}) -> {Pk.lenn(BL.str_bytes(String.append(a, b))) == Nat.add(x, y) : Nat}:
  Equal.trans(Nat, Pk.lenn(BL.str_bytes(String.append(a, b))), Nat.add(Pk.lenn(BL.str_bytes(a)), Pk.lenn(BL.str_bytes(b))), Nat.add(x, y),
    Equal.trans(Nat, Pk.lenn(BL.str_bytes(String.append(a, b))), Pk.lenn(BL.app(BL.str_bytes(a), BL.str_bytes(b))), Nat.add(Pk.lenn(BL.str_bytes(a)), Pk.lenn(BL.str_bytes(b))), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.str_bytes(String.append(a, b)), BL.app(BL.str_bytes(a), BL.str_bytes(b)), Lk.sb.app(a, b)), Lk.lenn.app(BL.str_bytes(a), BL.str_bytes(b))),
    Equal.trans(Nat, Nat.add(Pk.lenn(BL.str_bytes(a)), Pk.lenn(BL.str_bytes(b))), Nat.add(x, Pk.lenn(BL.str_bytes(b))), Nat.add(x, y), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.str_bytes(b))), Pk.lenn(BL.str_bytes(a)), x, ha), Equal.cong(Nat, Nat, z => Nat.add(x, z), Pk.lenn(BL.str_bytes(b)), y, hb)))

# a padding is below 512
def PDL(+n: U32) -> {Nat.is_lt(U32.to_nat(Ustar.padding(n)), 512n) == True{} : Bool}:
  Nt.d512.lt((512 - n % 512 : U32))

# a name of at most 4096 bytes is counted right
def NLN(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(name, 0)) == String.length(name) : Nat}:
  +L = String.length(name)
  +h1 = Arr.BP.lt.trans(L, 4097n, Lk.Bd(11n), hb, {==})
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), Lk.Bd(11n)), Nat.is_lt(L, Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), h1)
  Equal.trans(Nat, U32.to_nat(Ustar.slen(name, 0)), Nat.add(L, 0n), L, PX.SLN(name, 0, 0n, {==}, h2), Arr.C4.Nat.add_zero(L))

# the head's bytes are entry_len, either way
# L2v closing a small sum (x + y is z): no conversion meets the strings
def L2c(+a: String, +b: String, +x: Nat, +y: Nat, +z: Nat, +ha: {Pk.lenn(BL.str_bytes(a)) == x : Nat}, +hb: {Pk.lenn(BL.str_bytes(b)) == y : Nat}, +hz: {Nat.add(x, y) == z : Nat}) -> {Pk.lenn(BL.str_bytes(String.append(a, b))) == z : Nat}:
  Equal.trans(Nat, Pk.lenn(BL.str_bytes(String.append(a, b))), Nat.add(x, y), z, L2v(a, b, x, y, ha, hb), hz)

def EHL.b(b: Bool, +name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == b : Bool})
    -> {Pk.lenn(BL.str_bytes(Ustar.entry_if(b, name, sz))) == U32.to_nat(Ustar.entry_len_if(b, name)) : Nat}:
  match b:
    case False{}:
      +L = String.length(name)
      +a = Nt.ORL(U32.is_lt(100, Ustar.slen(name, 0)), Ustar.starts_magic(name), hp)
      +a2 = Equal.trans(Bool, Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), U32.is_lt(100, Ustar.slen(name, 0)), False{}, Equal.sym(Bool, U32.is_lt(100, Ustar.slen(name, 0)), Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), Arr.AR.u32.lt(100, Ustar.slen(name, 0))), a)
      +a3 = Equal.trans(Bool, Nat.is_lt(100n, L), Nat.is_lt(100n, U32.to_nat(Ustar.slen(name, 0))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(100n, z), L, U32.to_nat(Ustar.slen(name, 0)), Equal.sym(Nat, U32.to_nat(Ustar.slen(name, 0)), L, NLN(name, hb))), a2)
      T5.LHB(name, sz, Nt.nlt.le(L, 100n, a3))
    case True{}:
      +r = Ustar.pax_record(name)
      +nr = Ustar.slen(r, 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.padding(nr))
      +F = Ustar.field(100, "PaxHeader")
      +HTx = T1.HTt(120, F, nr)
      +Pd = Ustar.sfill(U32.to_nat(Ustar.padding(nr)), 0, SNil{})
      +nm = Ustar.cut(100n, name)
      +F2 = Ustar.field(100, nm)
      +HT2 = T1.HT(F2, sz)
      +hl2 = T1.name.len(nm, CUT100(name, hc))
      +EH = String.append(String.append(String.append(F, HTx), String.append(r, Pd)), String.append(F2, HT2))
      +eH = Equal.trans(String, String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz)), String.append(String.append(String.append(F, HTx), String.append(r, Pd)), Ustar.header(nm, sz)), EH,
        Equal.cong(String, String, z => String.append(String.append(z, String.append(r, Pd)), Ustar.header(nm, sz)), Ustar.header_t("x", "PaxHeader", nr), String.append(F, HTx), T1.HEQ.t(120, "PaxHeader", nr, {==})),
        Equal.cong(String, String, z => String.append(String.append(String.append(F, HTx), String.append(r, Pd)), z), Ustar.header(nm, sz), String.append(F2, HT2), T1.HEQ(nm, sz, hl2)))
      +hr = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(r), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(r), 0n), String.length(r), Arr.C4.Nat.add_zero(String.length(r))), PX.REC.el(name, hb))
      +hk = Equal.trans(Nat, NR, Nat.add(String.length(r), 0n), String.length(r), PX.SLN(r, 0, 0n, {==}, hr), Arr.C4.Nat.add_zero(String.length(r)))
      +eLr = Equal.trans(Nat, Pk.lenn(BL.str_bytes(r)), String.length(r), NR, Lk.lenn.sb(r), Equal.sym(Nat, NR, String.length(r), hk))
      +eLP = Equal.trans(Nat, Pk.lenn(BL.str_bytes(Pd)), String.length(Pd), PD, Lk.lenn.sb(Pd), Equal.trans(Nat, String.length(Pd), Nat.add(PD, 0n), PD, T1.sfill.len(PD, 0, SNil{}), Arr.C4.Nat.add_zero(PD)))
      +eA1 = L2v(String.append(F, HTx), String.append(r, Pd), 512n, Nat.add(NR, PD), L2c(F, HTx, 100n, 412n, 512n, T5.lsbF("PaxHeader", {==}), T1.HT.len.t(120, F, nr), {==}), L2v(r, Pd, NR, PD, eLr, eLP))
      +eA2 = L2c(F2, HT2, 100n, 412n, 512n, T5.lsbF(nm, hl2), T1.HT.len(F2, sz), {==})
      +X = Nat.add(512n, Nat.add(NR, PD))
      +eEH = L2v(String.append(String.append(F, HTx), String.append(r, Pd)), String.append(F2, HT2), X, 512n, eA1, eA2)
      +h8 = Equal.trans(Bool, Nat.is_lt(NR, Lk.Bd(11n)), Nat.is_lt(String.length(r), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), NR, String.length(r), hk), PX.REC.el(name, hb))
      +g1 = Nt.add.le(1024n, NR, 1024n, 8191n, Nt.le.refl(1024n), h8)
      +g2 = Nt.add.le(Nat.add(1024n, NR), PD, 9215n, 511n, g1, PDL(nr))
      +b2 = Nt.ltB(Nat.add(Nat.add(1024n, NR), PD), 9726n, Lk.Bd(12n), g2, {==})
      +b1 = Nt.ltB(Nat.add(1024n, NR), Nat.add(Nat.add(1024n, NR), PD), Lk.Bd(12n), Nt.le.addr(Nat.add(1024n, NR), PD), b2)
      +u1 = Lk.uadd(12n, {==}, 1024, nr, 1024n, NR, {==}, {==}, b1)
      +u2 = Lk.uadd(12n, {==}, (1024 + nr : U32), Ustar.padding(nr), Nat.add(1024n, NR), PD, u1, {==}, b2)
      Equal.trans(Nat, Pk.lenn(BL.str_bytes(Ustar.entry_if(True{}, name, sz))), Pk.lenn(BL.str_bytes(String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz)))), U32.to_nat(Ustar.entry_len_if(True{}, name)),
      Equal.cong(String, Nat, s => Pk.lenn(BL.str_bytes(s)), Ustar.entry_if(True{}, name, sz), String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz)), EIT(name, sz)),
      Equal.trans(Nat, Pk.lenn(BL.str_bytes(String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz)))), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), U32.to_nat(Ustar.entry_len_if(True{}, name)),
      Equal.trans(Nat, Pk.lenn(BL.str_bytes(String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz)))), Pk.lenn(BL.str_bytes(EH)), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)),
        Equal.cong(String, Nat, s => Pk.lenn(BL.str_bytes(s)), String.append(String.append(Ustar.header_t("x", "PaxHeader", nr), String.append(r, Pd)), Ustar.header(nm, sz)), EH, eH),
        Equal.trans(Nat, Pk.lenn(BL.str_bytes(EH)), Nat.add(X, 512n), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), eEH,
          Equal.trans(Nat, Nat.add(X, 512n), Nat.add(512n, X), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Arr.C4.Nat.add_comm(X, 512n), Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Nat.add(512n, X), u2)))),
      Equal.sym(Nat, U32.to_nat(Ustar.entry_len_if(True{}, name)), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), ELT(name))))

def EHL(+name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Pk.lenn(BL.str_bytes(Ustar.entry_head(name, sz))) == U32.to_nat(Ustar.entry_len(name)) : Nat}:
  EHL.b(Ustar.needs_pax(name), name, sz, hc, hb, {==})
