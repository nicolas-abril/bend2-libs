# Multi-member gzip, part 13: the decoder's answer on a whole Gzip, as the
# laws state it (PROOF-PLAN.md in gralha-deflate, "Multi-member gzip").
# UTL: gzwc's UT with the bounds that BL.large(out) gives. CMP: the list
# form (gunzip_verified: pack_sized's array, the bytes read back from the
# packed output, which a Gzip's members' outputs are). VAT: verified_at's
# array form for the bytes BL.bytes(xs) of any xs, read as xs's own (packr
# keeps a byte of each element).
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../roundtrip.bend as GR
import ../../deflate/roundtrip.bend as R
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/cs11.bend as C11
import ../../deflate/proof/cs12.bend as C12
import ../../deflate/proof/cs14.bend as Cs
import ./gch2.bend as H2
import ./gzd2.bend as G2
import ./gzd3.bend as G3
import ./gzw9.bend as W9
import ./gzwc.bend as Wc
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# Bounds from BL.large
# --------------------

def UTL.hbe(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(out, [])), Lk.Bd(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)))) == True{} : Bool}:
  +B = Lk.Bd(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(out, [])), B), Nat.is_lt(Pk.lenn(out), B), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, B), Pk.lenn(Lk.rev_onto(out, [])), Pk.lenn(out), Lk.ro.len0(out)),
    Pk.lt.pred(Pk.lenn(out), B, Lk.OUT.room(out, ok)))

def UTL.h30(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(out, [])), 1n+Arr.AR.P2(30n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(out, [])), 1n+Arr.AR.P2(30n)), Nat.is_lt(Pk.lenn(out), 1n+Arr.AR.P2(1n+29n)), True{},
    Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(out, [])), 1n+Arr.AR.P2(30n)), Nat.is_lt(Pk.lenn(out), 1n+Arr.AR.P2(30n)), Nat.is_lt(Pk.lenn(out), 1n+Arr.AR.P2(1n+29n)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+Arr.AR.P2(30n)), Pk.lenn(Lk.rev_onto(out, [])), Pk.lenn(out), Lk.ro.len0(out)),
      Equal.cong(Nat, Bool, k => Nat.is_lt(Pk.lenn(out), 1n+Arr.AR.P2(k)), 30n, 1n+29n, {==})),
    Lk.large.bd(29n, {==}, {==}, {==}, out, ok))

def UTL.hlo(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}) -> {U32.to_nat(BL.len(out)) == Pk.lenn(Lk.rev_onto(out, [])) : Nat}:
  Equal.trans(Nat, U32.to_nat(BL.len(out)), Pk.lenn(out), Pk.lenn(Lk.rev_onto(out, [])), Lk.OUT.n(out, ok), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(out, [])), Pk.lenn(out), Lk.ro.len0(out)))

# Exported: decode_verified on a Gzip<z, out>, out large
def UTL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +v: G.Gzip<z, out>) -> {Gz.decode_verified(H2.AZ(d, z), n) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out)} : Gz.Gv}:
  Wc.UT(d, hd, h2, z, hL, n, hn, 4294966271, {==}, S.p2(15n), {==}, out, Lk.OUT.e(out, ok), Lk.OUT.e2(out, ok), UTL.hbe(out, ok), UTL.h30(out, ok), UTL.hlo(out, ok), v)

# A Gzip's output is bytes
# -----------------------

def MB.i(+rest: List<&2, U32>, +o: List<&2, U32>, +after: List<&2, U32>, inf: Sp.Inflate<rest, o, after>) -> {Sp.is_bytes(o) == True{} : Bool}:
  match inf:
    case Sp.Inflate{+ni, +hbi, +pad, +bl, +hp, +hti}:
      C12.blocks.ib(1n+C11.bsz([], Sp.bits_of(List.take(&2, U32, rest, ni)), o, pad, bl), [], Sp.bits_of(List.take(&2, U32, rest, ni)), o, pad, bl, Nt.lt.self(C11.bsz([], Sp.bits_of(List.take(&2, U32, rest, ni)), o, pad, bl)), {==})

def MB(+Y: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, v: G.Member<Y, o, tl>) -> {Sp.is_bytes(o) == True{} : Bool}:
  match v:
    case G.Member{+flg, +hf, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +c16, +h16, +rest, +hb, +after, +inf, +ht}:
      MB.i(rest, o, after, inf)

def GZB(+f: Nat, +Y: List<&2, U32>, +o: List<&2, U32>, +hf: {Nat.is_lt(Pk.lenn(Y), f) == True{} : Bool}, v: G.Gzip<Y, o>) -> {Sp.is_bytes(o) == True{} : Bool}:
  match f:
    case 0n:
      Nt.lt0.no({Sp.is_bytes(o) == True{} : Bool}, Pk.lenn(Y), hf)
    case 1n+f1:
      match v:
        case G.One{+m}:
          MB(Y, o, [], m)
        case G.Many{+o1, +rest, +m, +o2, +k, +ho}:
          Equal.trans(Bool, Sp.is_bytes(o), Sp.is_bytes(List.append(&2, U32, o1, o2)), True{},
            Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), o, List.append(&2, U32, o1, o2), ho),
            C12.isb.app(o1, o2, MB(Y, o1, rest, m), GZB(f1, rest, o2, Nt.lt.le(Pk.lenn(Y), Pk.lenn(rest), f1, W9.MSZ(Y, o1, rest, m), hf), k)))

# the packed output read back
def IL(+out: List<&2, U32>, +ob: {Sp.is_bytes(out) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}) -> {R.inf_list((Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out))) == out : List<&2, U32>}:
  +E = Words.depth_for(((BL.len(out) >> 2n) + 3 : U32))
  +RS = Lk.rev_onto(out, [])
  +hl = Pk.lt.pred(Pk.lenn(out), Lk.Bd(E), Lk.OUT.room(out, ok))
  +hk = Arr.V.Lt.succ(Pk.lenn(out), Lk.Bd(E), hl)
  +hlr = UTL.hbe(out, ok)
  Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(Pk.packr(E, RS)), BL.len(out)), Lk.UL(E, Pk.packr(E, RS), Pk.lenn(out), []), out,
    Lk.unpack.ok(E, Lk.OUT.e(out, ok), Pk.packr(E, RS), Pk.packr.perf(E, RS), BL.len(out), Pk.lenn(out), Lk.OUT.n(out, ok), hk),
    Equal.trans(List<&2, U32>, Lk.UL(E, Pk.packr(E, RS), Pk.lenn(out), []), Lk.SL(RS, Pk.lenn(out), []), out,
      Lk.US(E, RS, Pk.lenn(out), [], hk, hlr),
      Equal.trans(List<&2, U32>, Lk.SL(RS, Pk.lenn(out), []), Lk.SL(RS, Pk.lenn(RS), []), out,
        Equal.cong(Nat, List<&2, U32>, k => Lk.SL(RS, k, []), Pk.lenn(out), Pk.lenn(RS), Equal.sym(Nat, Pk.lenn(RS), Pk.lenn(out), Lk.ro.len0(out))),
        Equal.trans(List<&2, U32>, Lk.SL(RS, Pk.lenn(RS), []), Lk.RM(RS, []), out, Lk.SR(RS, []),
          Equal.trans(List<&2, U32>, Lk.RM(RS, []), Lk.bytes_onto(out, []), out, Lk.RO(out, [], []),
            Equal.trans(List<&2, U32>, Lk.bytes_onto(out, []), BL.bytes(out), out, Lk.bo(out), C12.bytes.id(out, ob)))))))

# Exported: the list form, z with room in pack_sized's array
def CMP(+z: List<&2, U32>, +out: List<&2, U32>, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(29n)) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}, +v: G.Gzip<z, out>) -> {GR.gunzip_verified(z) == (True{}, out) : Bool & List<&2, U32>}:
  -P = Bool & List<&2, U32>
  +dz = Lk.DZ(z)
  +hd = Lk.DZ.e(z, 29n, {==}, hB)
  +h2 = Lk.DZ.e2(z, 29n, {==}, hB)
  +hR = Lk.DZ.room(z, 29n, {==}, hB)
  +hL = G2.R16(z, dz, hR)
  +hl = Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(z, [])), 16n, Lk.Bd(dz), hR)
  +hn = Equal.trans(Nat, U32.to_nat(Lk.posn(z, 0)), Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.posn.ok(dz, h2, z, [], 0, {==}, hl), Lk.ro.len0(z))
  Equal.trans(P, GR.gzv_list(BL.pack_sized(z)), GR.gzv_list(Words.Sink{H2.AZ(dz, z), U32.shln(1, dz), Lk.posn(z, 0)}), (True{}, out),
    Equal.cong(Words.Sink, P, s => GR.gzv_list(s), BL.pack_sized(z), Words.Sink{H2.AZ(dz, z), U32.shln(1, dz), Lk.posn(z, 0)}, Lk.PS.eq(z, 29n, {==}, hB)),
    Equal.trans(P, GR.gv_list(Gz.decode_verified(H2.AZ(dz, z), Lk.posn(z, 0))), GR.gv_list(Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out)}), (True{}, out),
      Equal.cong(Gz.Gv, P, g => GR.gv_list(g), Gz.decode_verified(H2.AZ(dz, z), Lk.posn(z, 0)), Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out)}, UTL(dz, hd, h2, z, hL, Lk.posn(z, 0), hn, out, ok, v)),
      Equal.cong(List<&2, U32>, P, l => (True{}, l), R.inf_list((Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out))), out, IL(out, GZB(1n+Pk.lenn(z), z, out, Nt.lt.self(Pk.lenn(z)), v), ok))))

# bytes(xs) is xs, read a byte at a time
# --------------------------------------

def LGB(xs: List<&2, U32>, +n: U32) -> {BL.large_go(BL.bytes(xs), n) == BL.large_go(xs, n) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Bool, Bool, b => Bool.and(U32.is_lt(n, BL.pow2(30n)), b), BL.large_go(BL.bytes(t), (n + 1 : U32)), BL.large_go(t, (n + 1 : U32)), LGB(t, (n + 1 : U32)))

def LNB(xs: List<&2, U32>, +n: U32) -> {BL.len_go(BL.bytes(xs), n) == BL.len_go(xs, n) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      LNB(t, (n + 1 : U32))

def PKB(xs: List<&2, U32>, +e: Nat, +acc: List<&2, U32>, +acc2: List<&2, U32>, +hP: {Pk.packr(e, acc) == Pk.packr(e, acc2) : Arr.D.BT}, +hl: {Pk.lenn(acc) == Pk.lenn(acc2) : Nat}) -> {Pk.packr(e, Lk.rev_onto(BL.bytes(xs), acc)) == Pk.packr(e, Lk.rev_onto(xs, acc2)) : Arr.D.BT}:
  match xs:
    case Nil{}:
      hP
    case Con{+h, +t}:
      +hP2 = Equal.trans(Arr.D.BT, Pk.M.put(e, Pk.packr(e, acc), Pk.lenn(acc), U32.and(BL.byte(h), 255)), Pk.M.put(e, Pk.packr(e, acc2), Pk.lenn(acc2), U32.and(BL.byte(h), 255)), Pk.M.put(e, Pk.packr(e, acc2), Pk.lenn(acc2), U32.and(h, 255)),
        Equal.trans(Arr.D.BT, Pk.M.put(e, Pk.packr(e, acc), Pk.lenn(acc), U32.and(BL.byte(h), 255)), Pk.M.put(e, Pk.packr(e, acc2), Pk.lenn(acc), U32.and(BL.byte(h), 255)), Pk.M.put(e, Pk.packr(e, acc2), Pk.lenn(acc2), U32.and(BL.byte(h), 255)),
          Equal.cong(Arr.D.BT, Arr.D.BT, x => Pk.M.put(e, x, Pk.lenn(acc), U32.and(BL.byte(h), 255)), Pk.packr(e, acc), Pk.packr(e, acc2), hP),
          Equal.cong(Nat, Arr.D.BT, k => Pk.M.put(e, Pk.packr(e, acc2), k, U32.and(BL.byte(h), 255)), Pk.lenn(acc), Pk.lenn(acc2), hl)),
        Equal.cong(U32, Arr.D.BT, b => Pk.M.put(e, Pk.packr(e, acc2), Pk.lenn(acc2), b), U32.and(U32.and(h, 255), 255), U32.and(h, 255), G3.and.idem(h)))
      PKB(t, e, Con{BL.byte(h), acc}, Con{h, acc2}, hP2, Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(acc), Pk.lenn(acc2), hl))

# Exported: verified_at's form for bytes(xs) at its decoder's output depth
def VAT(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}, +v: G.Gzip<z, BL.bytes(xs)>) -> {Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), BL.len(z)) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), Lk.rev_onto(xs, []))), BL.len(xs)} : Gz.Gv}:
  +bo = BL.bytes(xs)
  +eL = LNB(xs, 0)
  +ok = Equal.trans(Bool, BL.large(bo), BL.large(xs), True{}, LGB(xs, 0), big)
  +hd = Nt.lt.addr(2n, d, 32n, h2)
  +hn = Lk.len.vd(z, d, h2, Arr.V.Lt.mono(Pk.lenn(z), 8n, Lk.Bd(d), room))
  +E = Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32))
  Equal.trans(Gz.Gv, Gz.decode_verified(H2.AZ(d, z), BL.len(z)), Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(bo) >> 2n) + 3 : U32)), Lk.rev_onto(bo, []))), BL.len(bo)}, Gz.GzOk{Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(xs, []))), BL.len(xs)},
    UTL(d, hd, h2, z, room, BL.len(z), hn, bo, ok, v),
    Equal.trans(Gz.Gv, Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(bo) >> 2n) + 3 : U32)), Lk.rev_onto(bo, []))), BL.len(bo)}, Gz.GzOk{Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(bo, []))), BL.len(xs)}, Gz.GzOk{Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(xs, []))), BL.len(xs)},
      Equal.cong(U32, Gz.Gv, u => Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((u >> 2n) + 3 : U32)), Lk.rev_onto(bo, []))), u}, BL.len(bo), BL.len(xs), eL),
      Equal.cong(Arr.D.BT, Gz.Gv, t => Gz.GzOk{Arr.AR.toArr(t), BL.len(xs)}, Pk.packr(E, Lk.rev_onto(bo, [])), Pk.packr(E, Lk.rev_onto(xs, [])), PKB(xs, E, [], [], {==}, {==}))))
