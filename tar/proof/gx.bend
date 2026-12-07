# tar x -z of tar's gzip stream gives the world back. RXF.gz is
# run_extract's body for gz = True at any fuel F; GXW is the exported law,
# at run_extract's fuel 2^32. The way down: wb_go packs the stream
# (it fits, gx2's GZL), the magic test leaves the array as it is, -z
# decodes whatever the magic says and checks the trailer (gxk's DKZ:
# the CRC is the fold over the archive, crcb's EXT), and the walk over the
# decoded archive is wk2's GZF.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/stl4.bend as B4
import ../../deflate/proof/stl6.bend as B6
import ../../deflate/proof/tar5.bend as T5
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../byte-words/words.bend as Words
import ../../gzip-frame/gzip.bend as Gz
import ../core.bend as Tar
import ../world.bend as Wo
import ./sk1.bend as S1
import ./wk1.bend as W1
import ./wk2.bend as W2
import ./aw.bend as Aw
import ./xm.bend as XM
import ./gzd2.bend as G2
import ./gzd3.bend as G3
import ./gzd4.bend as G4
import ./gx2.bend as GX2
import ./gxk.bend as K
import ./crcb.bend as CB
import ../../crc32/crc32.bend as Crc32

# run_extract's body for gz = True, at any fuel F
def RXF.gz(+xv: Bool, F: Nat, +xs: List<&2, U32>) -> List<&2, Tar.Wf>:
  +n = Tar.llen(xs, 0)
  Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((n >> 2n) + 4 : U32)), 0), 0), n)}), []))

# the magic test hands back the packed array as it is
def ISM(+t: Arr.D.BT) -> {Gz.is_gzip(Arr.AR.toArr(t)) == (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)) : Array<U32> & Bool}:
  +G0 = Arr.D.bt.get(t, 0)
  +G1 = Arr.D.bt.get(t, 1)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_lo(r, 0, 0)), Array.get(U32, Arr.AR.toArr(t), 0), (Arr.AR.toArr(t), G0), S1.GG(t, 0))
  +e2 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_hi(r, G0, 0)), Array.get(U32, Arr.AR.toArr(t), 1), (Arr.AR.toArr(t), G1), S1.GG(t, 1))
  Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_lo(Array.get(U32, Arr.AR.toArr(t), 0), 0, 0)), Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615)), e1, e2)

# tar x -z of a stream Z that fits (hB) and gzip-decodes as run_extract
# decodes it to the bytes A of the world's archive (hG, hA), at any fuel
# F = 2^32
def GXZ(+xv: Bool, +W: List<&2, Tar.Wf>, +Z: List<&2, U32>, +A: List<&2, U32>,
    +hB: {Nat.is_lt(Nat.add(Pk.lenn(Z), 20n), 1n+Lk.Bd(29n)) == True{} : Bool},
    +K: U32, +hK: {Gz.decode_checked(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(Z, 0) >> 2n) + 4 : U32)), Lk.rev_onto(Z, []))), Tar.llen(Z, 0)) == Gz.Dc{Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), R.len(A), K, R.len(A)} : Gz.Dc},
    +hKC: {K == U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295) : U32},
    +hA: {A == T.xarchive(Wo.members(W)) : List<&2, U32>},
    +mok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool},
    +big: {R.large(T.xarchive(Wo.members(W))) == True{} : Bool},
    +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool},
    +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool},
    +F: Nat, +hU: {F == Arr.C4.Nat.up(32n, 1n) : Nat})
  -> {RXF.gz(xv, F, Z) == W : List<&2, Tar.Wf>}:
  -L = List<&2, Tar.Wf>
  -M = List<&1, T.Member>
  +n = Tar.llen(Z, 0)
  +D = Words.depth_for(((n >> 2n) + 4 : U32))
  +XS = T.xarchive(Wo.members(W))
  +hd = G2.D4.e(Z, 29n, {==}, hB)
  +h2 = G2.D4.e2(Z, 29n, {==}, hB)
  +hl = G2.D4.lt(Z, 29n, {==}, hB)
  +t = Pk.packr(D, Lk.rev_onto(Z, []))
  +MB = U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)
  +cm = XM.md(W)
  +mu = XM.MU(W)
  +Y = T.xarchive(T5.mup(cm))
  +hAY = Equal.trans(List<&2, U32>, A, XS, Y, hA, Equal.cong(M, List<&2, U32>, z => T.xarchive(z), Wo.members(W), T5.mup(cm), Equal.sym(M, T5.mup(cm), Wo.members(W), mu)))
  +okY = Equal.trans(Bool, T.xmembers_ok(T5.mup(cm)), T.xmembers_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => T.xmembers_ok(z), T5.mup(cm), Wo.members(W), mu), mok)
  +snY = Equal.trans(Bool, W1.nm_ok(T5.mup(cm)), W1.nm_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => W1.nm_ok(z), T5.mup(cm), Wo.members(W), mu), sn)
  +nlY = Equal.trans(Bool, Wo.nl_ok(T5.mup(cm)), Wo.nl_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => Wo.nl_ok(z), T5.mup(cm), Wo.members(W), mu), nl)
  +bigY = Equal.trans(Bool, R.large(Y), R.large(XS), True{}, Equal.cong(M, Bool, z => R.large(T.xarchive(z)), T5.mup(cm), Wo.members(W), mu), big)
  +E = Words.depth_for(((R.len(Y) >> 2n) + 3 : U32))
  +X1 = Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(Tar.wb_go(Z, Array.new(U32, D, 0), 0), n)}), []))
  +X2 = Tar.xt_go(F, Tar.xt_turn(Tar.walk_peek(Gz.is_gzip(Arr.AR.toArr(t)), n, True{}, True{}, xv), []))
  +X3 = Tar.xt_go(F, Tar.xt_turn(Tar.walk_check(Gz.decode_checked(Arr.AR.toArr(t), n), True{}, xv), []))
  +X3b = Tar.xt_go(F, Tar.xt_turn(Tar.walk_check(Gz.Dc{Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), R.len(A), K, R.len(A)}, True{}, xv), []))
  +X3c = Tar.xt_go(F, Tar.xt_turn(Tar.walk_crc((Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295)), R.len(A), K, R.len(A), True{}, xv), []))
  +X3d = Tar.xt_go(F, Tar.xt_turn(Tar.walk_ok(True{}, U32.is_eq(R.len(A), R.len(A)), Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), R.len(A), True{}, xv), []))
  +X4 = Tar.xt_go(F, Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), R.len(A)), True{}, xv), []))
  +X5 = Tar.xt_go(F, Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(Y, []))), R.len(Y)), True{}, xv), []))
  +X6 = W1.wfs(T5.mup(cm))
  +X7 = W1.wfs(Wo.members(W))
  +e1 = Equal.cong(Array<U32>, L, a => Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(a, n)}), [])), Tar.wb_go(Z, Array.new(U32, D, 0), 0), Arr.AR.toArr(t), Aw.wb.new(D, hd, h2, Z, hl))
  +e2 = Equal.cong(Array<U32> & Bool, L, r => Tar.xt_go(F, Tar.xt_turn(Tar.walk_peek(r, n, True{}, True{}, xv), [])), Gz.is_gzip(Arr.AR.toArr(t)), (Arr.AR.toArr(t), MB), ISM(t))
  +bigA = Equal.trans(Bool, R.large(A), R.large(Y), True{}, Equal.cong(List<&2, U32>, Bool, l => R.large(l), A, Y, hAY), bigY)
  +e3 = Equal.cong(Gz.Dc, L, dd => Tar.xt_go(F, Tar.xt_turn(Tar.walk_check(dd, True{}, xv), [])), Gz.decode_checked(Arr.AR.toArr(t), n), Gz.Dc{Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), R.len(A), K, R.len(A)}, hK)
  +e3b = Equal.cong(Array<U32> & U32, L, r => Tar.xt_go(F, Tar.xt_turn(Tar.walk_crc(r, R.len(A), K, R.len(A), True{}, xv), [])), Crc32.fast(Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), 0, R.len(A), 0), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295)), CB.EXT(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), G3.OUT.e(A, bigA), G3.OUT.e2(A, bigA), A, R.len(A), G3.OUT.n(A, bigA), Pk.lt.pred(Pk.lenn(A), Lk.Bd(Words.depth_for(((R.len(A) >> 2n) + 3 : U32))), G3.OUT.room(A, bigA))))
  +e3c = Equal.cong(Bool, L, z => Tar.xt_go(F, Tar.xt_turn(Tar.walk_ok(z, U32.is_eq(R.len(A), R.len(A)), Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), R.len(A), True{}, xv), [])), U32.is_eq(U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295), K), True{}, Equal.trans(Bool, U32.is_eq(U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295), K), U32.is_eq(U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295), U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295)), True{}, Equal.cong(U32, Bool, k => U32.is_eq(U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295), k), K, U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295), hKC), T5.ueqr(U32.xor(CB.clm(U32.xor(0, 4294967295), A), 4294967295))))
  +e3d = Equal.cong(Bool, L, z => Tar.xt_go(F, Tar.xt_turn(Tar.walk_ok(True{}, z, Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), R.len(A), True{}, xv), [])), U32.is_eq(R.len(A), R.len(A)), True{}, T5.ueqr(R.len(A)))
  +e4 = Equal.cong(List<&2, U32>, L, l => Tar.xt_go(F, Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(l) >> 2n) + 3 : U32)), Lk.rev_onto(l, []))), R.len(l)), True{}, xv), [])), A, Y, hAY)
  +e5 = W2.GZF(xv, cm, E, G3.OUT.e(Y, bigY), G3.OUT.e2(Y, bigY), G3.OUT.room(Y, bigY), okY, snY, nlY, F, hU)
  +e6 = Equal.cong(M, L, z => W1.wfs(z), T5.mup(cm), Wo.members(W), mu)
  Equal.trans(L, X1, X2, W, e1,
    Equal.trans(L, X2, X3, W, e2,
      Equal.trans(L, X3, X3b, W, e3,
      Equal.trans(L, X3b, X3c, W, e3b,
      Equal.trans(L, X3c, X3d, W, e3c,
      Equal.trans(L, X3d, X4, W, e3d,
        Equal.trans(L, X4, X5, W, e4,
          Equal.trans(L, X5, X6, W, e5,
            Equal.trans(L, X6, X7, W, e6, XM.WM(W))))))))))

# the batches bs through a Data copy c (stl4's DUP)
def GXC(+xv: Bool, +W: List<&2, Tar.Wf>, +level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {B4.up(c) == bs : List<&1, List<&2, U32>>}>,
    +hc: {crc == U32.xor(CB.clm(U32.xor(0, 4294967295), T.xarchive(Wo.members(W))), 4294967295) : U32},
    +same: {R.all_bytes(bs) == T.xarchive(Wo.members(W)) : List<&2, U32>},
    +ok: {R.batches_ok(bs) == True{} : Bool},
    +mok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool},
    +big: {R.large(T.xarchive(Wo.members(W))) == True{} : Bool},
    +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool},
    +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool})
  -> {RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), R.gz_stream(level, crc, bs, R.len(T.xarchive(Wo.members(W))))) == W : List<&2, Tar.Wf>}:
  match r:
    case (+c, +ec):
      -L = List<&2, Tar.Wf>
      -BL = List<&1, List<&2, U32>>
      +XS = T.xarchive(Wo.members(W))
      +hA = Equal.trans(List<&2, U32>, R.all_bytes(B4.up(c)), R.all_bytes(bs), XS, Equal.cong(BL, List<&2, U32>, l => R.all_bytes(l), B4.up(c), bs, ec), same)
      +okc = B6.OKc(bs, c, ec, ok)
      +bigA = Equal.trans(Bool, R.large(R.all_bytes(B4.up(c))), R.large(XS), True{}, Equal.cong(List<&2, U32>, Bool, l => R.large(l), R.all_bytes(B4.up(c)), XS, hA), big)
      +g = GXZ(xv, W, R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), R.all_bytes(B4.up(c)), GX2.GZL(level, crc, c, okc, bigA), crc, K.DKZ(level, crc, c, okc, bigA), Equal.trans(U32, crc, U32.xor(CB.clm(U32.xor(0, 4294967295), XS), 4294967295), U32.xor(CB.clm(U32.xor(0, 4294967295), R.all_bytes(B4.up(c))), 4294967295), hc, Equal.cong(List<&2, U32>, U32, x => U32.xor(CB.clm(U32.xor(0, 4294967295), x), 4294967295), XS, R.all_bytes(B4.up(c)), Equal.sym(List<&2, U32>, R.all_bytes(B4.up(c)), XS, hA))), hA, mok, big, sn, nl, Arr.C4.Nat.up(32n, 1n), {==})
      +e1 = Equal.cong(BL, L, l => RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), R.gz_stream(level, crc, l, R.len(XS))), bs, B4.up(c), Equal.sym(BL, B4.up(c), bs, ec))
      +e2 = Equal.cong(List<&2, U32>, L, l => RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), R.gz_stream(level, crc, B4.up(c), R.len(l))), XS, R.all_bytes(B4.up(c)), Equal.sym(List<&2, U32>, R.all_bytes(B4.up(c)), XS, hA))
      Equal.trans(L, RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), R.gz_stream(level, crc, bs, R.len(XS))), RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), R.gz_stream(level, crc, B4.up(c), R.len(XS))), W, e1,
        Equal.trans(L, RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), R.gz_stream(level, crc, B4.up(c), R.len(XS))), RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c))))), W, e2, g))

# Exported: tar x -z of tar's gzip stream gives the world back. For any
# level and crc and batches bs whose bytes are the world's archive
# (batches_ok, the members well formed, the archive at most 2^30 bytes),
# run_extract's body at its fuel, over gz_stream(level, crc, bs, len), is W
def GXW(+xv: Bool, +W: List<&2, Tar.Wf>, +level: U32, +crc: U32, bs: List<&1, List<&2, U32>>,
    +hc: {crc == U32.xor(CB.clm(U32.xor(0, 4294967295), T.xarchive(Wo.members(W))), 4294967295) : U32},
    +same: {R.all_bytes(bs) == T.xarchive(Wo.members(W)) : List<&2, U32>},
    +ok: {R.batches_ok(bs) == True{} : Bool},
    +mok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool},
    +big: {R.large(T.xarchive(Wo.members(W))) == True{} : Bool},
    +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool},
    +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool})
  -> {RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), R.gz_stream(level, crc, bs, R.len(T.xarchive(Wo.members(W))))) == W : List<&2, Tar.Wf>}:
  GXC(xv, W, level, crc, bs, B4.DUP(bs), hc, same, ok, mok, big, sn, nl)
