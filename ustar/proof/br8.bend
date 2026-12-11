# head_spec, records part 8 (proof/br8): the record list's length, for the
# 'x' header's size field (bs6's XSZ wants it below 2^32). Each optional
# record is below Bd(15) (PCE: br7's RLL and RLB; keys below 16 bytes,
# values below 1 + Bd(14): h_okn's strings, numbers' decimals below 128);
# the eleven records' concatenation is below Bd(25) (ST: an append of a
# piece below Bd(15) and a rest below Bd(15 + e) is below Bd(16 + e)), so
# below 2^32 (RLEN, RLEN32).
import Base
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./br4.bend as R4
import ./br5.bend as R5
import ./br6.bend as R6
import ./br7.bend as R7

# below Bd(15): below Bd(15 + e)
def LIFT(e: Nat, +L: Nat, +h: {Nat.is_lt(L, Lk.Bd(15n)) == True{} : Bool}) -> {Nat.is_lt(L, Lk.Bd(15n+e)) == True{} : Bool}:
  match e:
    case 0n:
      h
    case 1n+(+f):
      R4.LB1(15n+f, L, Nt.lt.le1(L, Lk.Bd(15n+f), LIFT(f, L, h)))

# a piece below Bd(15) and a rest below Bd(15 + e): below Bd(16 + e)
def ST(+e: Nat, +a: String, +b: String, +ha: {Nat.is_lt(String.length(a), Lk.Bd(15n)) == True{} : Bool}, +hb: {Nat.is_lt(String.length(b), Lk.Bd(15n+e)) == True{} : Bool}) -> {Nat.is_lt(String.length(String.append(a, b)), Lk.Bd(15n+(1n+e))) == True{} : Bool}:
  +B = Lk.Bd(15n+e)
  +h = Nt.addlt(String.length(a), String.length(b), B, Nt.lt.le1(String.length(a), B, LIFT(e, String.length(a), ha)), hb)
  Nt.lt.sub(String.length(String.append(a, b)), Nat.add(String.length(a), String.length(b)), Nat.double(B), R4.SLA(a, b), h)

# a record: below Bd(15)
def RCB(+k: String, +v: String, +hk: {Nat.is_lt(String.length(k), 16n) == True{} : Bool}, +hv: {Nat.is_lt(String.length(v), 1n+Lk.Bd(14n)) == True{} : Bool}) -> {Nat.is_lt(String.length(Hd.rec(k, v)), Lk.Bd(15n)) == True{} : Bool}:
  +l = Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))
  +T = Nat.add(String.length(Ustar.dec(l, "")), 1n+Nat.add(String.length(k), 1n+Nat.add(String.length(v), 1n)))
  +hT : {Nat.is_lt(T, Lk.Bd(15n)) == True{} : Bool} = R7.RLB(14n, String.length(Ustar.dec(l, "")), String.length(k), String.length(v), R4.DLB(l), hk, hv, R7.B256(8n))
  Nt.lt.sub(String.length(Hd.rec(k, v)), T, Lk.Bd(15n), R7.RLL(k, v), hT)

# an optional record: below B when the record is (B symbolic: the stock
# checker would evaluate is_lt(0n, Bd(15n)) comparing the empty case)
def PCEg(c: Bool, +r: String, +B: Nat, +hr: {Nat.is_lt(String.length(r), B) == True{} : Bool}, +h0: {Nat.is_lt(0n, B) == True{} : Bool}) -> {Nat.is_lt(String.length(Hd.pick_s(c, r, "")), B) == True{} : Bool}:
  match c:
    case True{}:
      hr
    case False{}:
      h0

# an optional record: below Bd(15)
def PCE(c: Bool, +k: String, +v: String, +hk: {Nat.is_lt(String.length(k), 16n) == True{} : Bool}, +hv: {Nat.is_lt(String.length(v), 1n+Lk.Bd(14n)) == True{} : Bool}) -> {Nat.is_lt(String.length(Hd.pick_s(c, Hd.rec(k, v), "")), Lk.Bd(15n)) == True{} : Bool}:
  PCEg(c, Hd.rec(k, v), Lk.Bd(15n), RCB(k, v, hk, hv), R4.BDP(15n))

# a decimal's length: at most Bd(14)
def DV(+v: U32) -> {Nat.is_lt(String.length(Ustar.dec(v, "")), 1n+Lk.Bd(14n)) == True{} : Bool}:
  R4.VB(String.length(Ustar.dec(v, "")), R4.DLB(v))

# a bound X is a bound Y = X
def TRB(+L: Nat, +X: Nat, +Y: Nat, +e: {X == Y : Nat}, +h: {Nat.is_lt(L, X) == True{} : Bool}) -> {Nat.is_lt(L, Y) == True{} : Bool}:
  %e : {Nat.is_lt(L, _) == True{} : Bool}
  h

# the records' length, given the four strings' bounds
def RLENm(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +lp: {Nat.is_lt(String.length(path), 1n+Lk.Bd(14n)) == True{} : Bool}, +lu: {Nat.is_lt(String.length(uname), 1n+Lk.Bd(14n)) == True{} : Bool}, +lg: {Nat.is_lt(String.length(gname), 1n+Lk.Bd(14n)) == True{} : Bool}, +ll: {Nat.is_lt(String.length(link), 1n+Lk.Bd(14n)) == True{} : Bool}, +B: Nat, +eB: {Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))) == B : Nat}) -> {Nat.is_lt(String.length(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), B) == True{} : Bool}:
  +dv = Hd.is_dev(kind)
  +c1 = Hd.path_pax(path)
  +c2 = Hd.link_pax(link)
  +c3 = U32.is_le(262144, gid)
  +c4 = Hd.name_pax(gname)
  +c5 = U32.is_le(262144, uid)
  +c6 = Hd.name_pax(uname)
  +c7 = Bool.and(dv, U32.is_le(262144, maj))
  +c8 = Bool.and(dv, U32.is_le(262144, min))
  +c9 = Hd.mt_out(mtime)
  +cm = Bool.and(R5.R9(c1, c2, c3, c4, c5, c6, c7, c8, c9), Bool.or(c9, Bool.not(U32.is_eq(ns, 0))))
  +cz = Hd.size_big(size)
  +p0 = Hd.pick_s(Hd.binary(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), Hd.rec("hdrcharset", "BINARY"), "")
  +h0 = PCE(Hd.binary(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), "hdrcharset", "BINARY", {==}, R4.VB(String.length("BINARY"), {==}))
  +p1 = Hd.pick_s(c1, Hd.rec("path", path), "")
  +h1 = PCE(c1, "path", path, {==}, lp)
  +p2 = Hd.pick_s(c2, Hd.rec("linkpath", link), "")
  +h2 = PCE(c2, "linkpath", link, {==}, ll)
  +p3 = Hd.pick_s(c3, Hd.rec("gid", Ustar.dec(gid, "")), "")
  +h3 = PCE(c3, "gid", Ustar.dec(gid, ""), {==}, DV(gid))
  +p4 = Hd.pick_s(c4, Hd.rec("gname", gname), "")
  +h4 = PCE(c4, "gname", gname, {==}, lg)
  +p5 = Hd.pick_s(c5, Hd.rec("uid", Ustar.dec(uid, "")), "")
  +h5 = PCE(c5, "uid", Ustar.dec(uid, ""), {==}, DV(uid))
  +p6 = Hd.pick_s(c6, Hd.rec("uname", uname), "")
  +h6 = PCE(c6, "uname", uname, {==}, lu)
  +p7 = Hd.pick_s(c7, Hd.rec("SCHILY.devmajor", Ustar.dec(maj, "")), "")
  +h7 = PCE(c7, "SCHILY.devmajor", Ustar.dec(maj, ""), {==}, DV(maj))
  +p8 = Hd.pick_s(c8, Hd.rec("SCHILY.devminor", Ustar.dec(min, "")), "")
  +h8 = PCE(c8, "SCHILY.devminor", Ustar.dec(min, ""), {==}, DV(min))
  +p9 = Hd.pick_s(cm, Hd.rec("mtime", String.append(Hd.dec_s(mtime), Hd.frac(ns))), "")
  +h9 = PCE(cm, "mtime", String.append(Hd.dec_s(mtime), Hd.frac(ns)), {==}, R4.VB(String.length(String.append(Hd.dec_s(mtime), Hd.frac(ns))), R4.MTB(mtime, ns)))
  +p10 = Hd.pick_s(cz, Hd.rec("size", Ustar.dec64(size)), "")
  +h10 = PCE(cz, "size", Ustar.dec64(size), {==}, R4.VB(String.length(Ustar.dec64(size)), Nt.lelt(String.length(Ustar.dec64(size)), 64n, 128n, R4.D64B(size), {==})))
  +r10 = p10
  +g10 = LIFT(0n, String.length(r10), h10)
  +r9 = String.append(p9, r10)
  +g9 = ST(0n, p9, r10, h9, g10)
  +r8 = String.append(p8, r9)
  +g8 = ST(1n+0n, p8, r9, h8, g9)
  +r7 = String.append(p7, r8)
  +g7 = ST(1n+(1n+0n), p7, r8, h7, g8)
  +r6 = String.append(p6, r7)
  +g6 = ST(1n+(1n+(1n+0n)), p6, r7, h6, g7)
  +r5 = String.append(p5, r6)
  +g5 = ST(1n+(1n+(1n+(1n+0n))), p5, r6, h5, g6)
  +r4 = String.append(p4, r5)
  +g4 = ST(1n+(1n+(1n+(1n+(1n+0n)))), p4, r5, h4, g5)
  +r3 = String.append(p3, r4)
  +g3 = ST(1n+(1n+(1n+(1n+(1n+(1n+0n))))), p3, r4, h3, g4)
  +r2 = String.append(p2, r3)
  +g2 = ST(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))), p2, r3, h2, g3)
  +r1 = String.append(p1, r2)
  +g1 = ST(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))), p1, r2, h1, g2)
  +r0 = String.append(p0, r1)
  +g0 = ST(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))))), p0, r1, h0, g1)
  TRB(String.length(r0), Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))), B, eB, g0)

# the same from br5's Lens
def RLENl(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, ls: R5.Lens<path, uname, gname, link>) -> {Nat.is_lt(String.length(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))))))))) == True{} : Bool}:
  match ls:
    case R5.Lens{+hp, +hu, +hg, +hl}:
      RLENm(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, hp, hu, hg, hl, Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))), {==})

# the records' length, for any header h_okn accepts
def RLEN(h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool}) -> {Nat.is_lt(String.length(Hd.recs(h)), Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))))))))) == True{} : Bool}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      RLENl(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, R6.OKL(N, eN, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, ok))

# ... below 2^32
def RLEN32(+h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool}) -> {Nat.is_lt(String.length(Hd.recs(h)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lelt(String.length(Hd.recs(h)), Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))), Arr.C4.Nat.up(32n, 1n), Nt.lt.le1(String.length(Hd.recs(h)), Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))), RLEN(h, N, eN, ok)), Lk.Bd.lt(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))))))), {==}))
