# The header scanner's CRC over the window (reader.bend's sc_end; laws
# source_complete / source_rejected). A scan from p (after W) through Y,
# in the window zw = W ++ Y ++ R packed at depth d, from a valid phase h
# (ghs hv): sc_end runs Gzh.hc_run over [p, q) (q = p + |Y|), first the
# bytes before the CRC16 into the CRC, then the CRC16's bytes read
# checked. HR: that run is ghs's model hcs of Y (through ghs SPLIT: Y =
# Yh ++ Yc; ghc SEGP for Yh, CHKL for Yc; CRS: crcs is crc32's list). SE /
# SE.w: sc_end there is sc_hc of hcs's CRC and check. Hand-written.
import Base
import ../../deflate/SPEC.bend as Sp
import ../reader.bend as Rr
import ../head.bend as Gzh
import ./gsv.bend as Gv
import ./ghs.bend as Gs
import ./ghc.bend as Hc
import ./gch2.bend as H2
import ../../crc32/crc32.bend as Crc32
import ../../crc32/proof/crcp.bend as Cp
import ../../crc32/proof/crcf.bend as F
import ../../deflate/proof/wfill.bend as Wf
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# the run's result from a CRC and a check
def hcz(a: Array<U32>, r: U32 & U32) -> Gzh.Hc:
  match r:
    case (+c, +b):
      Gzh.Hc{a, c, b}

# Exported: ghs's crcs is crc32's list
def CRS(Y: List<&2, U32>, +c: U32) -> {Gs.crcs(Y, c) == Crc32.list(c, Y) : U32}:
  match Y:
    case Nil{}:
      Equal.sym(U32, U32.xor(U32.xor(c, 4294967295), 4294967295), c, Cp.XX(c))
    case Con{+b, +t}:
      +c1 = Gs.cr1(c, b)
      +y = Crc32.byte(U32.xor(c, 4294967295), U32.and(b, 255))
      Equal.trans(U32, Gs.crcs(t, c1), Crc32.list(c1, t), Crc32.list(c, Con{b, t}), CRS(t, c1),
        Equal.cong(U32, U32, v => U32.xor(Crc32.list_go(t, v), 4294967295), U32.xor(c1, 4294967295), y, Cp.XX(y)))

# Exported: hc_chk over the CRC16 bytes Yc (bytes) at s, after V, from
# index j: ghs's chk
def CHKL(Yc: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +Z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(Z), 8n), Lk.Bd(d)) == True{} : Bool}, +V: List<&2, U32>, +R: List<&2, U32>, +hz: {Z == BL.app(V, BL.app(Yc, R)) : List<&2, U32>}, +s: U32, +hs: {U32.to_nat(s) == Pk.lenn(V) : Nat}, +hby: {Sp.is_bytes(Yc) == True{} : Bool}, +j: U32, +C: U32, +bad: U32)
    -> {Gzh.hc_chk(Pk.lenn(Yc), Gzh.Hc{H2.AZ(d, Z), C, bad}, s, j) == Gzh.Hc{H2.AZ(d, Z), C, Gs.chk(Yc, j, C, bad)} : Gzh.Hc}:
  match Yc:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      -T = Gzh.Hc
      -P = Array<U32> & U32
      -A = H2.AZ(d, Z)
      +Bd = Lk.Bd(d)
      +LV = Pk.lenn(V)
      +V1 = BL.app(V, [c])
      +hz1 = Equal.trans(List<&2, U32>, Z, BL.app(V, Con{c, BL.app(t, R)}), BL.app(V1, BL.app(t, R)), hz, Equal.sym(List<&2, U32>, BL.app(V1, BL.app(t, R)), BL.app(V, Con{c, BL.app(t, R)}), Lk.app.assoc(V, [c], BL.app(t, R))))
      +r0 = H2.RD(d, hd, h2, Z, hL, V, Con{c, BL.app(t, R)}, hz, s, hs)
      +hb0 = Arr.BP.and.l(U32.is_lt(c, 256), Sp.is_bytes(t), hby)
      +hbt = Arr.BP.and.r(U32.is_lt(c, 256), Sp.is_bytes(t), hby)
      +em = Nt.M255(c, hb0)
      +eV1 = Equal.trans(Nat, Pk.lenn(V1), Nat.add(LV, 1n), 1n+LV, Lk.lenn.app(V, [c]), Equal.trans(Nat, Nat.add(LV, 1n), 1n+Nat.add(LV, 0n), 1n+LV, F.ADDS(LV, 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(LV, 0n), LV, F.ADD0(LV))))
      +h1b = Equal.trans(Bool, Nat.is_lt(1n+LV, Bd), Nat.is_lt(Pk.lenn(V1), Bd), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Bd), 1n+LV, Pk.lenn(V1), Equal.sym(Nat, Pk.lenn(V1), 1n+LV, eV1)), H2.PL(d, Z, V1, BL.app(t, R), hz1, hL))
      +hs1 = Equal.trans(Nat, U32.to_nat((s + 1 : U32)), 1n+LV, Pk.lenn(V1), Lk.succ.ok(d, h2, s, LV, hs, h1b), Equal.sym(Nat, Pk.lenn(V1), 1n+LV, eV1))
      +bad1 = Gzh.pick(Gzh.hc_ne(c, j, C), 1, bad)
      Equal.trans(T, Gzh.hc_chk(Pk.lenn(t), Gzh.hc_byte(Words.byte_at(A, s), j, C, bad), (s + 1 : U32), (j + 1 : U32)), Gzh.hc_chk(Pk.lenn(t), Gzh.hc_byte((A, c), j, C, bad), (s + 1 : U32), (j + 1 : U32)), Gzh.Hc{A, C, Gs.chk(t, (j + 1 : U32), C, bad1)},
        Equal.cong(P, T, r => Gzh.hc_chk(Pk.lenn(t), Gzh.hc_byte(r, j, C, bad), (s + 1 : U32), (j + 1 : U32)), Words.byte_at(A, s), (A, c),
          Equal.trans(P, Words.byte_at(A, s), (A, U32.and(c, 255)), (A, c), r0, Equal.cong(U32, P, v => (A, v), U32.and(c, 255), c, em))),
        CHKL(t, d, hd, h2, Z, hL, V1, R, hz1, (s + 1 : U32), hs1, hbt, (j + 1 : U32), C, bad1))

# the run over a split Y = Yh ++ Yc (ghs SPLIT's parts)
def HR.go(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +Y: List<&2, U32>, +R: List<&2, U32>, +hz: {zw == BL.app(W, BL.app(Y, R)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hby: {Sp.is_bytes(Y) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +crc: U32, +bad: U32, sp: Gs.SPL(Y, flg, h, crc, bad))
    -> {Gzh.hc_run(H2.AZ(d, zw), p, ((Lk.posn(Y, p) - p : U32) - (Rr.hc_got(flg, Gv.hkh(Y, flg, h)) - Rr.hc_got(flg, h) : U32) : U32), Rr.hc_got(flg, h), Rr.hc_got(flg, Gv.hkh(Y, flg, h)), crc, bad) == hcz(H2.AZ(d, zw), Gs.hcs(Y, flg, h, (crc, bad))) : Gzh.Hc}:
  match sp:
    case (+Yh, r0):
      match r0:
        case (+Yc, r1):
          match r1:
            case (+eY, r2):
              match r2:
                case (+lY, +eH):
                  -T = Gzh.Hc
                  -P = Array<U32> & U32
                  -A = H2.AZ(d, zw)
                  +Bd = Lk.Bd(d)
                  +g0 = Rr.hc_got(flg, h)
                  +g1 = Rr.hc_got(flg, Gv.hkh(Y, flg, h))
                  +q = Lk.posn(Y, p)
                  +LW = Pk.lenn(W)
                  +LY = Pk.lenn(Y)
                  +LYh = Pk.lenn(Yh)
                  +LYc = Pk.lenn(Yc)
                  +eLY = Equal.trans(Nat, LY, Pk.lenn(BL.app(Yh, Yc)), Nat.add(LYh, LYc), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Y, BL.app(Yh, Yc), eY), Lk.lenn.app(Yh, Yc))
                  +hzWY = Equal.trans(List<&2, U32>, zw, BL.app(W, BL.app(Y, R)), BL.app(BL.app(W, Y), R), hz, Equal.sym(List<&2, U32>, BL.app(BL.app(W, Y), R), BL.app(W, BL.app(Y, R)), Lk.app.assoc(W, Y, R)))
                  +hq = Equal.trans(Nat, U32.to_nat(q), Pk.lenn(BL.app(W, Y)), Nat.add(LW, LY), H2.PO(d, h2, Y, W, p, hp, H2.PL(d, zw, BL.app(W, Y), R, hzWY, hL)), Lk.lenn.app(W, Y))
                  +hge = Nt.le.nlt(LW, Nat.add(LW, LY), Nt.le.addr(LW, LY))
                  +eqp = Equal.trans(Nat, U32.to_nat((q - p : U32)), Nat.sub(Nat.add(LW, LY), LW), LY, Wf.USUB(q, p, Nat.add(LW, LY), LW, hq, hp, hge), Gv.SUBADD(LW, LY))
                  +egg = Equal.sym(Nat, LYc, U32.to_nat((g1 - g0 : U32)), lY)
                  +hge2 = Wf.RWL(LY, Nat.add(LYh, LYc), LYc, False{}, eLY, Nt.le.nlt(LYc, Nat.add(LYh, LYc), Nt.le.addl(LYh, LYc)))
                  +hbv = ((q - p : U32) - (g1 - g0 : U32) : U32)
                  +ehb = Equal.trans(Nat, U32.to_nat(hbv), Nat.sub(LY, LYc), LYh, Wf.USUB((q - p : U32), (g1 - g0 : U32), LY, LYc, eqp, egg, hge2),
                    Equal.trans(Nat, Nat.sub(LY, LYc), Nat.sub(Nat.add(LYh, LYc), LYc), LYh, Equal.cong(Nat, Nat, x => Nat.sub(x, LYc), LY, Nat.add(LYh, LYc), eLY),
                      Equal.trans(Nat, Nat.sub(Nat.add(LYh, LYc), LYc), Nat.sub(Nat.add(LYc, LYh), LYc), LYh, Equal.cong(Nat, Nat, x => Nat.sub(x, LYc), Nat.add(LYh, LYc), Nat.add(LYc, LYh), Nt.add.comm(LYh, LYc)), Gv.SUBADD(LYc, LYh))))
                  +B = BL.app(Yc, R)
                  +Y2 = BL.app(Yh, B)
                  +acc = Lk.rev_onto(W, [])
                  -A2 = Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(Y2, acc)))
                  +eYR = Equal.trans(List<&2, U32>, BL.app(Y, R), BL.app(BL.app(Yh, Yc), R), Y2, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, R), Y, BL.app(Yh, Yc), eY), Lk.app.assoc(Yh, Yc, R))
                  +hz2 = Equal.trans(List<&2, U32>, zw, BL.app(W, BL.app(Y, R)), BL.app(W, Y2), hz, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(W, l), BL.app(Y, R), Y2, eYR))
                  +eL = Equal.trans(List<&2, U32>, Lk.rev_onto(zw, []), Lk.rev_onto(BL.app(W, Y2), []), Lk.rev_onto(Y2, acc), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, []), zw, BL.app(W, Y2), hz2), Lk.ro.app(W, Y2, []))
                  +eA = Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(d, l)), Lk.rev_onto(zw, []), Lk.rev_onto(Y2, acc), eL)
                  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(Y2, acc)), Bd), Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Bd), True{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(l), Bd), Lk.rev_onto(Y2, acc), Lk.rev_onto(zw, []), Equal.sym(List<&2, U32>, Lk.rev_onto(zw, []), Lk.rev_onto(Y2, acc), eL)), H2.RL(d, zw, hL))
                  +WH = BL.app(W, Yh)
                  +hz3 = Equal.trans(List<&2, U32>, zw, BL.app(W, Y2), BL.app(WH, B), hz2, Equal.sym(List<&2, U32>, BL.app(WH, B), BL.app(W, Y2), Lk.app.assoc(W, Yh, B)))
                  +eWH = Lk.lenn.app(W, Yh)
                  +eacc = Lk.ro.len0(W)
                  +hWH = H2.PL(d, zw, WH, B, hz3, hL)
                  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(acc), LYh), Bd), Nat.is_lt(Pk.lenn(WH), Bd), True{},
                    Equal.cong(Nat, Bool, x => Nat.is_lt(x, Bd), Nat.add(Pk.lenn(acc), LYh), Pk.lenn(WH),
                      Equal.trans(Nat, Nat.add(Pk.lenn(acc), LYh), Nat.add(LW, LYh), Pk.lenn(WH), Equal.cong(Nat, Nat, x => Nat.add(x, LYh), Pk.lenn(acc), LW, eacc), Equal.sym(Nat, Pk.lenn(WH), Nat.add(LW, LYh), eWH))),
                    hWH)
                  +hsw = Equal.trans(Nat, U32.to_nat(p), LW, Pk.lenn(acc), hp, Equal.sym(Nat, Pk.lenn(acc), LW, eacc))
                  +seg = Hc.SEGP(d, hd, h2, acc, Yh, B, hb, hl, p, hsw, hbv, ehb, crc)
                  +L = Crc32.list(crc, Yh)
                  +eF = Equal.trans(P, Crc32.fast(A, p, hbv, crc), Crc32.fast(A2, p, hbv, crc), (A, L),
                    Equal.cong(Array<U32>, P, a => Crc32.fast(a, p, hbv, crc), A, A2, eA),
                    Equal.trans(P, Crc32.fast(A2, p, hbv, crc), (A2, L), (A, L), seg,
                      Equal.cong(Array<U32>, P, a => (a, L), A2, A, Equal.sym(Array<U32>, A, A2, eA))))
                  +S2 = (p + hbv : U32)
                  +hlt = Equal.trans(Bool, Nat.is_lt(Nat.add(LW, LYh), Bd), Nat.is_lt(Pk.lenn(WH), Bd), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Bd), Nat.add(LW, LYh), Pk.lenn(WH), Equal.sym(Nat, Pk.lenn(WH), Nat.add(LW, LYh), eWH)), hWH)
                  +hS2 = Equal.trans(Nat, U32.to_nat(S2), Nat.add(LW, LYh), Pk.lenn(WH), Lk.uadd(d, h2, p, hbv, LW, LYh, hp, ehb, hlt), Equal.sym(Nat, Pk.lenn(WH), Nat.add(LW, LYh), eWH))
                  +hby2 = Equal.trans(Bool, Sp.is_bytes(BL.app(Yh, Yc)), Sp.is_bytes(Y), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), BL.app(Yh, Yc), Y, Equal.sym(List<&2, U32>, Y, BL.app(Yh, Yc), eY)), hby)
                  +chkl = CHKL(Yc, d, hd, h2, zw, hL, WH, R, hz3, S2, hS2, Gv.IBR(Yh, Yc, hby2), g0, L, bad)
                  +C = Gs.crcs(Yh, crc)
                  +ec = CRS(Yh, crc)
                  Equal.trans(T, Gzh.hc_crc(Crc32.fast(A, p, hbv, crc), S2, g0, g1, bad), Gzh.hc_crc((A, L), S2, g0, g1, bad), hcz(A, Gs.hcs(Y, flg, h, (crc, bad))),
                    Equal.cong(P, T, r => Gzh.hc_crc(r, S2, g0, g1, bad), Crc32.fast(A, p, hbv, crc), (A, L), eF),
                    Equal.trans(T, Gzh.hc_chk(U32.to_nat((g1 - g0 : U32)), Gzh.Hc{A, L, bad}, S2, g0), Gzh.hc_chk(LYc, Gzh.Hc{A, L, bad}, S2, g0), hcz(A, Gs.hcs(Y, flg, h, (crc, bad))),
                      Equal.cong(Nat, T, k => Gzh.hc_chk(k, Gzh.Hc{A, L, bad}, S2, g0), U32.to_nat((g1 - g0 : U32)), LYc, egg),
                      Equal.trans(T, Gzh.hc_chk(LYc, Gzh.Hc{A, L, bad}, S2, g0), Gzh.Hc{A, L, Gs.chk(Yc, g0, L, bad)}, hcz(A, Gs.hcs(Y, flg, h, (crc, bad))), chkl,
                        Equal.trans(T, Gzh.Hc{A, L, Gs.chk(Yc, g0, L, bad)}, Gzh.Hc{A, C, Gs.chk(Yc, g0, C, bad)}, hcz(A, Gs.hcs(Y, flg, h, (crc, bad))),
                          Equal.cong(U32, T, x => Gzh.Hc{A, x, Gs.chk(Yc, g0, x, bad)}, L, C, Equal.sym(U32, C, L, ec)),
                          Equal.cong(U32 & U32, T, r => hcz(A, r), (C, Gs.chk(Yc, g0, C, bad)), Gs.hcs(Y, flg, h, (crc, bad)), Equal.sym(U32 & U32, Gs.hcs(Y, flg, h, (crc, bad)), (C, Gs.chk(Yc, g0, C, bad)), eH))))))

# Exported: the run sc_end makes over Y (after W in the window, from the
# valid phase h) is hcs's
def HR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +Y: List<&2, U32>, +R: List<&2, U32>, +hz: {zw == BL.app(W, BL.app(Y, R)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hby: {Sp.is_bytes(Y) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +crc: U32, +bad: U32, +hg: {Gv.gor(Y, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hvh: {Gs.hv(flg, h) == True{} : Bool})
    -> {Gzh.hc_run(H2.AZ(d, zw), p, ((Lk.posn(Y, p) - p : U32) - (Rr.hc_got(flg, Gv.hkh(Y, flg, h)) - Rr.hc_got(flg, h) : U32) : U32), Rr.hc_got(flg, h), Rr.hc_got(flg, Gv.hkh(Y, flg, h)), crc, bad) == hcz(H2.AZ(d, zw), Gs.hcs(Y, flg, h, (crc, bad))) : Gzh.Hc}:
  HR.go(d, hd, h2, zw, hL, W, Y, R, hz, p, hp, hby, flg, h, crc, bad, Gs.SPLIT(Y, flg, h, crc, bad, hg, hvh))

# Exported: sc_end after a scan of Y: sc_hc of hcs's CRC and check
def SE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +Y: List<&2, U32>, +R: List<&2, U32>, +hz: {zw == BL.app(W, BL.app(Y, R)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hby: {Sp.is_bytes(Y) == True{} : Bool}, -out: Array<U32>, +pos: U32, +n: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +bad: U32, +total: U32, +eof: Bool, +hg: {Gv.gor(Y, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hvh: {Gs.hv(flg, h) == True{} : Bool})
    -> {Rr.sc_end(Gv.hzw(H2.AZ(d, zw), (Lk.posn(Y, p), Gv.hkh(Y, flg, h))), out, p, h, crc, bad, pos, n, flg, total, eof) == Rr.sc_hc(hcz(H2.AZ(d, zw), Gs.hcs(Y, flg, h, (crc, bad))), out, Lk.posn(Y, p), Gv.hkh(Y, flg, h), pos, n, flg, total, eof) : Rr.Rd}:
  +q = Lk.posn(Y, p)
  +h1 = Gv.hkh(Y, flg, h)
  +g0 = Rr.hc_got(flg, h)
  +g1 = Rr.hc_got(flg, h1)
  Equal.cong(Gzh.Hc, Rr.Rd, c => Rr.sc_hc(c, out, q, h1, pos, n, flg, total, eof), Gzh.hc_run(H2.AZ(d, zw), p, ((q - p : U32) - (g1 - g0 : U32) : U32), g0, g1, crc, bad), hcz(H2.AZ(d, zw), Gs.hcs(Y, flg, h, (crc, bad))),
    HR(d, hd, h2, zw, hL, W, Y, R, hz, p, hp, hby, flg, h, crc, bad, hg, hvh))

# Exported: ... a scan of X that ends the header (HEnd)
def SE.w(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +hz: {zw == BL.app(W, BL.app(X, R)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hby: {Sp.is_bytes(X) == True{} : Bool}, -out: Array<U32>, +pos: U32, +n: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +bad: U32, +total: U32, +eof: Bool, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp})
    -> {Rr.sc_end(Gv.hzw(H2.AZ(d, zw), (Lk.posn(X, p), Rr.HEnd{})), out, p, h, crc, bad, pos, n, flg, total, eof) == Rr.sc_hc(hcz(H2.AZ(d, zw), Gs.hcs(X, flg, h, (crc, bad))), out, Lk.posn(X, p), Rr.HEnd{}, pos, n, flg, total, eof) : Rr.Rd}:
  -D = Rr.Rd
  +q = Lk.posn(X, p)
  -A = H2.AZ(d, zw)
  -r = hcz(A, Gs.hcs(X, flg, h, (crc, bad)))
  +h1 = Gv.hkh(X, flg, h)
  Equal.trans(D, Rr.sc_end(Gv.hzw(A, (q, Rr.HEnd{})), out, p, h, crc, bad, pos, n, flg, total, eof), Rr.sc_end(Gv.hzw(A, (q, h1)), out, p, h, crc, bad, pos, n, flg, total, eof), Rr.sc_hc(r, out, q, Rr.HEnd{}, pos, n, flg, total, eof),
    Equal.cong(Rr.Hp, D, x => Rr.sc_end(Gv.hzw(A, (q, x)), out, p, h, crc, bad, pos, n, flg, total, eof), Rr.HEnd{}, h1, Equal.sym(Rr.Hp, h1, Rr.HEnd{}, he)),
    Equal.trans(D, Rr.sc_end(Gv.hzw(A, (q, h1)), out, p, h, crc, bad, pos, n, flg, total, eof), Rr.sc_hc(r, out, q, h1, pos, n, flg, total, eof), Rr.sc_hc(r, out, q, Rr.HEnd{}, pos, n, flg, total, eof),
      SE(d, hd, h2, zw, hL, W, X, R, hz, p, hp, hby, out, pos, n, flg, h, crc, bad, total, eof, hg, hvh),
      Equal.cong(Rr.Hp, D, x => Rr.sc_hc(r, out, q, x, pos, n, flg, total, eof), h1, Rr.HEnd{}, he)))
