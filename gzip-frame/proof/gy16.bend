# Multi-member gzip, part 13: the decoder's answer on a whole Gzip, as the
# laws state it (PROOF-PLAN.md in gralha-deflate, "Multi-member gzip"),
# moved here from gzwd with decode_verified on the streaming reader.
# UTL: gy15's. CMP: the list form (gunzip_verified: pack_sized's array,
# the bytes read back from the packed output, which a Gzip's members'
# outputs are). VAT: verified_at's array form for the bytes BL.bytes(xs) of
# any xs, read as xs's own (packr keeps a byte of each element).
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../roundtrip.bend as GR
import ../../deflate/roundtrip.bend as R
import ../../deflate/proof/cs12.bend as C12
import ./gch2.bend as H2
import ./gzd2.bend as G2
import ./gzd3.bend as G3
import ./gzwd.bend as Wd
import ./gy15.bend as Y15
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

def UTL.hbe(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(out, [])), Lk.Bd(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)))) == True{} : Bool}:
  +B = Lk.Bd(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(out, [])), B), Nat.is_lt(Pk.lenn(out), B), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, B), Pk.lenn(Lk.rev_onto(out, [])), Pk.lenn(out), Lk.ro.len0(out)),
    Pk.lt.pred(Pk.lenn(out), B, Lk.OUT.room(out, ok)))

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
      Equal.cong(Gz.Gv, P, g => GR.gv_list(g), Gz.decode_verified(H2.AZ(dz, z), Lk.posn(z, 0)), Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out)}, Y15.UTL(dz, hd, h2, z, hL, Lk.posn(z, 0), hn, out, ok, v)),
      Equal.cong(List<&2, U32>, P, l => (True{}, l), R.inf_list((Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out))), out, IL(out, Wd.GZB(1n+Pk.lenn(z), z, out, Nt.lt.self(Pk.lenn(z)), v), ok))))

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
    Y15.UTL(d, hd, h2, z, room, BL.len(z), hn, bo, ok, v),
    Equal.trans(Gz.Gv, Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(bo) >> 2n) + 3 : U32)), Lk.rev_onto(bo, []))), BL.len(bo)}, Gz.GzOk{Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(bo, []))), BL.len(xs)}, Gz.GzOk{Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(xs, []))), BL.len(xs)},
      Equal.cong(U32, Gz.Gv, u => Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((u >> 2n) + 3 : U32)), Lk.rev_onto(bo, []))), u}, BL.len(bo), BL.len(xs), eL),
      Equal.cong(Arr.D.BT, Gz.Gv, t => Gz.GzOk{Arr.AR.toArr(t), BL.len(xs)}, Pk.packr(E, Lk.rev_onto(bo, [])), Pk.packr(E, Lk.rev_onto(xs, [])), PKB(xs, E, [], [], {==}, {==}))))
