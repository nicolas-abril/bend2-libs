# head_spec, records part 5 (proof/br5): the whole record list. For a
# header whose strings are below NMAX (Lens), Hd.recs is SPEC's bsd_recs
# of spec_of (RECSl), given the path's pax condition as SPEC's (pp:
# Hd.path_pax(path) == U.path_pax(bytes), from the names' split). Record by record
# (PRC: the condition and value as SPEC's), hdrcharset first (BIN: the
# four UTF-8 checks), the mtime record's need regrouped as SPEC's tree
# (OR9s, TC).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./br1.bend as R1
import ./br2.bend as R2
import ./br3.bend as R3
import ./br4.bend as R4

# Booleans
# --------

# the code's chain (|| nests to the left)
def R9(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, h: Bool, i: Bool) -> Bool:
  Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(a, b), c), d), e), f), g), h), i)

# SPEC's tree (bsd_need)
def T9(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, h: Bool, i: Bool) -> Bool:
  Bool.or(Bool.or(Bool.or(a, b), Bool.or(c, d)), Bool.or(Bool.or(e, f), Bool.or(Bool.or(g, h), i)))

def OR9s(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, +h: Bool, +i: Bool) -> {R9(a, b, c, d, e, f, g, h, i) == T9(a, b, c, d, e, f, g, h, i) : Bool}:
  match a, b, c, d, e, f, g:
    case True{}, b1, c1, d1, e1, f1, g1:
      {==}
    case False{}, True{}, c1, d1, e1, f1, g1:
      {==}
    case False{}, False{}, True{}, d1, e1, f1, g1:
      {==}
    case False{}, False{}, False{}, True{}, e1, f1, g1:
      {==}
    case False{}, False{}, False{}, False{}, True{}, f1, g1:
      {==}
    case False{}, False{}, False{}, False{}, False{}, True{}, g1:
      {==}
    case False{}, False{}, False{}, False{}, False{}, False{}, True{}:
      {==}
    case False{}, False{}, False{}, False{}, False{}, False{}, False{}:
      {==}

def TC(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +h: Bool, +i: Bool, +a2: Bool, +b2: Bool, +c2: Bool, +d2: Bool, +e2: Bool, +f2: Bool, +g2: Bool, +h2: Bool, +i2: Bool, +ea: {a == a2 : Bool}, +eb: {b == b2 : Bool}, +ec: {c == c2 : Bool}, +ed: {d == d2 : Bool}, +ee: {e == e2 : Bool}, +ef: {f == f2 : Bool}, +eg: {g == g2 : Bool}, +eh: {h == h2 : Bool}, +ei: {i == i2 : Bool}) -> {T9(a, b, c, d, e, f, g, h, i) == T9(a2, b2, c2, d2, e2, f2, g2, h2, i2) : Bool}:
  %ea : {T9(a, b, c, d, e, f, g, h, i) == T9(_, b2, c2, d2, e2, f2, g2, h2, i2) : Bool}
  %eb : {T9(a, b, c, d, e, f, g, h, i) == T9(a, _, c2, d2, e2, f2, g2, h2, i2) : Bool}
  %ec : {T9(a, b, c, d, e, f, g, h, i) == T9(a, b, _, d2, e2, f2, g2, h2, i2) : Bool}
  %ed : {T9(a, b, c, d, e, f, g, h, i) == T9(a, b, c, _, e2, f2, g2, h2, i2) : Bool}
  %ee : {T9(a, b, c, d, e, f, g, h, i) == T9(a, b, c, d, _, f2, g2, h2, i2) : Bool}
  %ef : {T9(a, b, c, d, e, f, g, h, i) == T9(a, b, c, d, e, _, g2, h2, i2) : Bool}
  %eg : {T9(a, b, c, d, e, f, g, h, i) == T9(a, b, c, d, e, f, _, h2, i2) : Bool}
  %eh : {T9(a, b, c, d, e, f, g, h, i) == T9(a, b, c, d, e, f, g, _, i2) : Bool}
  %ei : {T9(a, b, c, d, e, f, g, h, i) == T9(a, b, c, d, e, f, g, h, _) : Bool}
  {==}

# && nests to the left
def AND3L(x: Bool, +c: Bool, +d: Bool) -> {Bool.and(Bool.and(x, c), d) == Bool.and(x, Bool.and(c, d)) : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def AND2(+x: Bool, +y: Bool, +x2: Bool, +y2: Bool, +ex: {x == x2 : Bool}, +ey: {y == y2 : Bool}) -> {Bool.and(x, y) == Bool.and(x2, y2) : Bool}:
  %ex : {Bool.and(x, y) == Bool.and(_, y2) : Bool}
  %ey : {Bool.and(x, y) == Bool.and(x, _) : Bool}
  {==}

def OR2(+x: Bool, +y: Bool, +x2: Bool, +y2: Bool, +ex: {x == x2 : Bool}, +ey: {y == y2 : Bool}) -> {Bool.or(x, y) == Bool.or(x2, y2) : Bool}:
  %ex : {Bool.or(x, y) == Bool.or(_, y2) : Bool}
  %ey : {Bool.or(x, y) == Bool.or(x, _) : Bool}
  {==}

def NOT1(+x: Bool, +x2: Bool, +ex: {x == x2 : Bool}) -> {Bool.not(x) == Bool.not(x2) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(z), x, x2, ex)

# Records
# -------

# a record with the condition and the value as SPEC's
def PRC(+c: Bool, +c2: Bool, +ec: {c == c2 : Bool}, +k: String, +v: String, +V: List<&2, U32>, +ev: {BL.str_bytes(v) == V : List<&2, U32>}, +hK: {Nat.is_lt(Nat.add(String.length(k), 14n), 128n) == True{} : Bool}, +hV: {Nat.is_lt(String.length(v), 1n+Lk.Bd(14n)) == True{} : Bool}) -> {BL.str_bytes(Hd.pick_s(c, Hd.rec(k, v), "")) == U.rec_if(c2, BL.str_bytes(k), V) : List<&2, U32>}:
  %ec : {BL.str_bytes(Hd.pick_s(c, Hd.rec(k, v), "")) == U.rec_if(_, BL.str_bytes(k), V) : List<&2, U32>}
  R4.PRX(c, k, v, V, ev, 2n+14n, {==}, R4.RECB(14n, String.length(k), String.length(v), R4.VB(Nat.add(String.length(k), 14n), hK), hV))

# the record list of a header's fields, path, uname, gname and link
# below NMAX
def RECSm(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +lp: {Nat.is_lt(String.length(path), 1n+Lk.Bd(14n)) == True{} : Bool}, +lu: {Nat.is_lt(String.length(uname), 1n+Lk.Bd(14n)) == True{} : Bool}, +lg: {Nat.is_lt(String.length(gname), 1n+Lk.Bd(14n)) == True{} : Bool}, +ll: {Nat.is_lt(String.length(link), 1n+Lk.Bd(14n)) == True{} : Bool}, +pp: {Hd.path_pax(path) == U.path_pax(BL.str_bytes(path)) : Bool}) -> {BL.str_bytes(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == U.bsd_recs(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) : List<&2, U32>}:
  +bp = BL.str_bytes(path)
  +bu = BL.str_bytes(uname)
  +bg = BL.str_bytes(gname)
  +bl = BL.str_bytes(link)
  +GID = U32.to_nat(gid)
  +UID = U32.to_nat(uid)
  +MAJ = U32.to_nat(maj)
  +MIN = U32.to_nat(min)
  +SIZE = U64.to_nat(size)
  +NS = U32.to_nat(ns)
  +neg = T.mt_neg(mtime)
  +sec = T.mt_mag(neg, mtime)
  +dv = Hd.is_dev(kind)
  # the code's conditions
  +c1 = Hd.path_pax(path)
  +c2 = Hd.link_pax(link)
  +c3 = U32.is_le(262144, gid)
  +c4 = Hd.name_pax(gname)
  +c5 = U32.is_le(262144, uid)
  +c6 = Hd.name_pax(uname)
  +c7 = Bool.and(dv, U32.is_le(262144, maj))
  +c8 = Bool.and(dv, U32.is_le(262144, min))
  +c9 = Hd.mt_out(mtime)
  +cm = Bool.and(R9(c1, c2, c3, c4, c5, c6, c7, c8, c9), Bool.or(c9, Bool.not(U32.is_eq(ns, 0))))
  +cz = Hd.size_big(size)
  # SPEC's
  +s1 = U.path_pax(bp)
  +s2 = U.link_pax(bl)
  +s3 = U.big6(GID)
  +s4 = U.name_pax(bg)
  +s5 = U.big6(UID)
  +s6 = U.name_pax(bu)
  +s7 = Bool.and(U.is_dev(kind), U.big6(MAJ))
  +s8 = Bool.and(U.is_dev(kind), U.big6(MIN))
  +s9 = U.mt_out(neg, sec)
  +sm = Bool.and(T9(s1, s2, s3, s4, s5, s6, s7, s8, s9), Bool.or(s9, Bool.not(Nat.is_eq(NS, 0n))))
  +sz = Bool.not(U.ofits(11n, SIZE))
  # the equalities
  +e1 = pp
  +e2 = R4.LP(link, R4.LB1(14n, String.length(link), ll))
  +e3 = R4.BIG6(gid)
  +e4 = R4.NP(gname, R4.LB1(14n, String.length(gname), lg))
  +e5 = R4.BIG6(uid)
  +e6 = R4.NP(uname, R4.LB1(14n, String.length(uname), lu))
  +e7 = AND2(dv, U32.is_le(262144, maj), U.is_dev(kind), U.big6(MAJ), {==}, R4.BIG6(maj))
  +e8 = AND2(dv, U32.is_le(262144, min), U.is_dev(kind), U.big6(MIN), {==}, R4.BIG6(min))
  +e9 = R4.MTO(mtime)
  +eN = Equal.trans(Bool, R9(c1, c2, c3, c4, c5, c6, c7, c8, c9), T9(c1, c2, c3, c4, c5, c6, c7, c8, c9), T9(s1, s2, s3, s4, s5, s6, s7, s8, s9), OR9s(c1, c2, c3, c4, c5, c6, c7, c8, c9), TC(c1, c2, c3, c4, c5, c6, c7, c8, c9, s1, s2, s3, s4, s5, s6, s7, s8, s9, e1, e2, e3, e4, e5, e6, e7, e8, e9))
  +eM = AND2(R9(c1, c2, c3, c4, c5, c6, c7, c8, c9), Bool.or(c9, Bool.not(U32.is_eq(ns, 0))), T9(s1, s2, s3, s4, s5, s6, s7, s8, s9), Bool.or(s9, Bool.not(Nat.is_eq(NS, 0n))), eN, OR2(c9, Bool.not(U32.is_eq(ns, 0)), s9, Bool.not(Nat.is_eq(NS, 0n)), e9, NOT1(U32.is_eq(ns, 0), Nat.is_eq(NS, 0n), R1.UEQN(ns, 0))))
  +eZ = R4.SZB(size)
  # the records
  +A1 = Hd.pick_s(c1, Hd.rec("path", path), "")
  +A2 = Hd.pick_s(c2, Hd.rec("linkpath", link), "")
  +A3 = Hd.pick_s(c3, Hd.rec("gid", Ustar.dec(gid, "")), "")
  +A4 = Hd.pick_s(c4, Hd.rec("gname", gname), "")
  +A5 = Hd.pick_s(c5, Hd.rec("uid", Ustar.dec(uid, "")), "")
  +A6 = Hd.pick_s(c6, Hd.rec("uname", uname), "")
  +A7 = Hd.pick_s(c7, Hd.rec("SCHILY.devmajor", Ustar.dec(maj, "")), "")
  +A8 = Hd.pick_s(c8, Hd.rec("SCHILY.devminor", Ustar.dec(min, "")), "")
  +A9 = Hd.pick_s(cm, Hd.rec("mtime", String.append(Hd.dec_s(mtime), Hd.frac(ns))), "")
  +A10 = Hd.pick_s(cz, Hd.rec("size", Ustar.dec64(size)), "")
  +MV = List.append(&2, U32, U.bpick(neg, [45], []), List.append(&2, U32, U.decs(sec), U.frac(NS)))
  +Q1 = U.rec_if(s1, U.KPATH(), bp)
  +Q2 = U.rec_if(s2, U.KLINK(), bl)
  +Q3 = U.rec_if(s3, U.KGID(), U.decs(GID))
  +Q4 = U.rec_if(s4, U.KGNAME(), bg)
  +Q5 = U.rec_if(s5, U.KUID(), U.decs(UID))
  +Q6 = U.rec_if(s6, U.KUNAME(), bu)
  +Q7 = U.rec_if(s7, U.KMAJ(), U.decs(MAJ))
  +Q8 = U.rec_if(s8, U.KMIN(), U.decs(MIN))
  +Q9 = U.rec_if(sm, U.KMTIME(), MV)
  +Q10 = U.rec_if(sz, U.KSIZE(), U.decs(SIZE))
  +p1 = PRC(c1, s1, e1, "path", path, bp, {==}, {==}, lp)
  +p2 = PRC(c2, s2, e2, "linkpath", link, bl, {==}, {==}, ll)
  +p3 = PRC(c3, s3, e3, "gid", Ustar.dec(gid, ""), U.decs(GID), R1.DEC0(gid), {==}, R4.VB(String.length(Ustar.dec(gid, "")), R4.DLB(gid)))
  +p4 = PRC(c4, s4, e4, "gname", gname, bg, {==}, {==}, lg)
  +p5 = PRC(c5, s5, e5, "uid", Ustar.dec(uid, ""), U.decs(UID), R1.DEC0(uid), {==}, R4.VB(String.length(Ustar.dec(uid, "")), R4.DLB(uid)))
  +p6 = PRC(c6, s6, e6, "uname", uname, bu, {==}, {==}, lu)
  +p7 = PRC(c7, s7, e7, "SCHILY.devmajor", Ustar.dec(maj, ""), U.decs(MAJ), R1.DEC0(maj), {==}, R4.VB(String.length(Ustar.dec(maj, "")), R4.DLB(maj)))
  +p8 = PRC(c8, s8, e8, "SCHILY.devminor", Ustar.dec(min, ""), U.decs(MIN), R1.DEC0(min), {==}, R4.VB(String.length(Ustar.dec(min, "")), R4.DLB(min)))
  +p9 = PRC(cm, sm, eM, "mtime", String.append(Hd.dec_s(mtime), Hd.frac(ns)), MV, R2.MT(mtime, ns), {==}, R4.VB(String.length(String.append(Hd.dec_s(mtime), Hd.frac(ns))), R4.MTB(mtime, ns)))
  +p10 = PRC(cz, sz, eZ, "size", Ustar.dec64(size), U.decs(SIZE), R1.DEC64(size), {==}, R4.VB(String.length(Ustar.dec64(size)), Nt.lt.le(65n, String.length(Ustar.dec64(size)), 128n, R4.D64B(size), {==})))
  +j9 = R4.APP2(A9, A10, Q9, Q10, p9, p10)
  +j8 = R4.APP2(A8, String.append(A9, A10), Q8, List.append(&2, U32, Q9, Q10), p8, j9)
  +X8 = String.append(A8, String.append(A9, A10))
  +Y8 = List.append(&2, U32, Q8, List.append(&2, U32, Q9, Q10))
  +j7 = R4.APP2(A7, X8, Q7, Y8, p7, j8)
  +X7 = String.append(A7, X8)
  +Y7 = List.append(&2, U32, Q7, Y8)
  +j6 = R4.APP2(A6, X7, Q6, Y7, p6, j7)
  +X6 = String.append(A6, X7)
  +Y6 = List.append(&2, U32, Q6, Y7)
  +j5 = R4.APP2(A5, X6, Q5, Y6, p5, j6)
  +X5 = String.append(A5, X6)
  +Y5 = List.append(&2, U32, Q5, Y6)
  +j4 = R4.APP2(A4, X5, Q4, Y5, p4, j5)
  +X4 = String.append(A4, X5)
  +Y4 = List.append(&2, U32, Q4, Y5)
  +j3 = R4.APP2(A3, X4, Q3, Y4, p3, j4)
  +X3 = String.append(A3, X4)
  +Y3 = List.append(&2, U32, Q3, Y4)
  +j2 = R4.APP2(A2, X3, Q2, Y3, p2, j3)
  +X2 = String.append(A2, X3)
  +Y2 = List.append(&2, U32, Q2, Y3)
  +j1 = R4.APP2(A1, X2, Q1, Y2, p1, j2)
  +X1 = String.append(A1, X2)
  +Y1 = List.append(&2, U32, Q1, Y2)
  # hdrcharset
  +bin = Hd.binary(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})
  +sbin = Bool.not(Bool.and(Bool.and(U.utf8(bp), U.utf8(bl)), Bool.and(U.utf8(bu), U.utf8(bg))))
  +ua = Bool.and(Hd.utf8_ok(path), Hd.utf8_ok(link))
  +sa = Bool.and(U.utf8(bp), U.utf8(bl))
  +eB = NOT1(Bool.and(Bool.and(ua, Hd.utf8_ok(uname)), Hd.utf8_ok(gname)), Bool.and(sa, Bool.and(U.utf8(bu), U.utf8(bg))),
    Equal.trans(Bool, Bool.and(Bool.and(ua, Hd.utf8_ok(uname)), Hd.utf8_ok(gname)), Bool.and(ua, Bool.and(Hd.utf8_ok(uname), Hd.utf8_ok(gname))), Bool.and(sa, Bool.and(U.utf8(bu), U.utf8(bg))),
      AND3L(ua, Hd.utf8_ok(uname), Hd.utf8_ok(gname)),
      AND2(ua, Bool.and(Hd.utf8_ok(uname), Hd.utf8_ok(gname)), sa, Bool.and(U.utf8(bu), U.utf8(bg)),
        AND2(Hd.utf8_ok(path), Hd.utf8_ok(link), U.utf8(bp), U.utf8(bl), R3.UTF8(path), R3.UTF8(link)),
        AND2(Hd.utf8_ok(uname), Hd.utf8_ok(gname), U.utf8(bu), U.utf8(bg), R3.UTF8(uname), R3.UTF8(gname)))))
  +p0 = PRC(bin, sbin, eB, "hdrcharset", "BINARY", U.BINARY(), {==}, {==}, R4.VB(6n, {==}))
  R4.APP2(Hd.pick_s(bin, Hd.rec("hdrcharset", "BINARY"), ""), X1, U.rec_if(sbin, U.KHDRCHARSET(), U.BINARY()), Y1, p0, j1)

# a header's strings below NMAX (h_ok's s_ok)
type Lens<-p: String, -u: String, -g: String, -l: String> is Data:
  Lens{hp: {Nat.is_lt(String.length(p), 1n+Lk.Bd(14n)) == True{} : Bool}, hu: {Nat.is_lt(String.length(u), 1n+Lk.Bd(14n)) == True{} : Bool}, hg: {Nat.is_lt(String.length(g), 1n+Lk.Bd(14n)) == True{} : Bool}, hl: {Nat.is_lt(String.length(l), 1n+Lk.Bd(14n)) == True{} : Bool}}

# Hd.recs is SPEC's bsd_recs of spec_of, for a header whose path, uname,
# gname and link are below NMAX (Lens; h_ok's s_ok gives them, but see the
# note in the state file: the stock checker overflows unfolding NMAX())
def RECSl(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, ls: Lens<path, uname, gname, link>, +pp: {Hd.path_pax(path) == U.path_pax(BL.str_bytes(path)) : Bool}) -> {BL.str_bytes(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == U.bsd_recs(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) : List<&2, U32>}:
  match ls:
    case Lens{+hp, +hu, +hg, +hl}:
      RECSm(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, hp, hu, hg, hl, pp)
