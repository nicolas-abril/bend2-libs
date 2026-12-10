# The reader's step at a member's trailer, with the invariant (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). From gs4's
# RT: with the trailer's 8 bytes in the window, st_trl checks it (gsd's
# TRS.ok: the CRC register and count are o's) and the reader is at the
# next member boundary (RH at P + 8, done ++ o out, tl's members to come;
# the measure from N - P to 3 + (N - (P + 8))): STT.ok; else it asks for
# input (gs3's STR.in), RT unchanged: STT.in. STT: by RT's facts.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsd.bend as Gd
import ./gs3.bend as Gs3
import ./gs4.bend as R4
import ./gzwi.bend as Gwi
import ../../deflate/proof/cs5.bend as C5
import ../../crc32/crc32.bend as Crc32
import ../../deflate/proof/stream.bend as St
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Exported: N - P is K more than N - (P + K), when P + K <= N
def SUBA(+P: Nat, +K: Nat, +N: Nat, +h: {Nat.is_lt(N, Nat.add(P, K)) == False{} : Bool}) -> {Nat.sub(N, P) == Nat.add(K, Nat.sub(N, Nat.add(P, K))) : Nat}:
  +X = Nat.sub(N, Nat.add(P, K))
  +e3 = Equal.trans(Nat, N, Nat.add(Nat.add(P, K), X), Nat.add(P, Nat.add(K, X)), Equal.sym(Nat, Nat.add(Nat.add(P, K), X), N, DM.add_sub(Nat.add(P, K), N, h)), Arr.C4.Nat.add_assoc(P, K, X))
  Equal.trans(Nat, Nat.sub(N, P), Nat.sub(Nat.add(P, Nat.add(K, X)), P), Nat.add(K, X), Equal.cong(Nat, Nat, v => Nat.sub(v, P), N, Nat.add(P, Nat.add(K, X)), e3), Arr.V.Sub.add(P, Nat.add(K, X)))

# Exported: past the trailer the measure is down
def MTR(+N: Nat, +P: Nat, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {Nat.is_lt(Nat.add(3n, Nat.sub(N, Nat.add(P, 8n))), Nat.sub(N, P)) == True{} : Bool}:
  +X = Nat.sub(N, Nat.add(P, 8n))
  Nt.lt.sub2(Nat.add(3n, X), Nat.sub(N, P), Nat.add(8n, X), SUBA(P, 8n, N, h8), Nt.lt.add2(3n, 8n, X, X, {==}, Nt.le.refl(X)))

# Exported: the trailer in the window
def STT.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : List<&2, U32>}, +crc: U32, +cnt: U32, +hc: {crc == Crc32.list(0, o) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.Gz0<tl, o2>, +m: Nat, +hm: {m == Nat.sub(N, P) : Nat}, +total: U32, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool})
    -> R4.SR(Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  +E1 = Equal.cong(U32, Rr.Rd, c => Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), c, cnt, total, pos, lim, eof), crc, Crc32.list(0, o), hc)
  +E2 = Equal.cong(U32, Rr.Rd, k => Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), Crc32.list(0, o), k, total, pos, lim, eof), cnt, U32.from_nat(List.length(&2, U32, o)), hk)
  +E3 = Gd.TRS.ok(d, hd, h2, z, I, N, n, hn, hzI, Nt.lelt(Nat.add(N, 8n), Nat.add(N, 15n), Lk.Bd(d), Nt.add.le.r(N, 8n, 15n, {==}), hW), P, p, hp, o, hob, tl, hY, Arr.AR.toArr(Pk.packr(e, os)), pos, total, pos, lim, eof, h8)
  +E = Equal.trans(Rr.Rd, Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), Crc32.list(0, o), cnt, total, pos, lim, eof), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), (p + 8 : U32), n, Arr.AR.toArr(Pk.packr(e, os)), pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}}, E1, Equal.trans(Rr.Rd, Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), Crc32.list(0, o), cnt, total, pos, lim, eof), Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), total, pos, lim, eof), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), (p + 8 : U32), n, Arr.AR.toArr(Pk.packr(e, os)), pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}}, E2, E3))
  +hp8 = Gj.TS.p8(d, h2, N, P, Nt.lelt(Nat.add(N, 8n), Nat.add(N, 15n), Lk.Bd(d), Nt.add.le.r(N, 8n, 15n, {==}), hW), hPN, p, hp)
  +hD2 = Equal.trans(List<&2, U32>, Lk.lapp(os, G), St.onto(o, St.onto(done, [])), St.onto(List.append(&2, U32, done, o), []), hD, Equal.sym(List<&2, U32>, St.onto(List.append(&2, U32, done, o), []), St.onto(o, St.onto(done, [])), C5.onto.app(done, o, [])))
  +hout2 = Equal.trans(List<&2, U32>, out, List.append(&2, U32, done, List.append(&2, U32, o, o2)), List.append(&2, U32, List.append(&2, U32, done, o), o2), hout, Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, done, o), o2), List.append(&2, U32, done, List.append(&2, U32, o, o2)), Gwi.APPA(done, o, o2)))
  +htl = Gj.TS.tl(z, I, P, G.crc32(o), U32.from_nat(List.length(&2, U32, o)), tl, hY)
  +mk = Nt.lt.sub2(Nat.add(3n, Nat.sub(N, Nat.add(P, 8n))), m, Nat.sub(N, P), hm, MTR(N, P, h8))
  R4.SRT(Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), (p + 8 : U32), n, Arr.AR.toArr(Pk.packr(e, os)), pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}}, Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), (p + 8 : U32), n, Arr.AR.toArr(Pk.packr(e, os)), pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}}, E), d, z, I, N, n, eof, e, lim, Q, G, out, m,
    (Nat.add(3n, Nat.sub(N, Nat.add(P, 8n))), (({==}, ({==}, (Nat.add(P, 8n), ((p + 8 : U32), (os, (pos, (List.append(&2, U32, done, o), (tl, (o2, ({==}, ({==}, (hp8, (h8, (ow, (hD2, (hout2, (htl, (gz, {==})))))))))))))))))), mk)))

# Exported: the trailer cut by the window
def STT.in(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : List<&2, U32>}, +crc: U32, +cnt: U32, +hc: {crc == Crc32.list(0, o) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.Gz0<tl, o2>, +m: Nat, +hm: {m == Nat.sub(N, P) : Nat}, +total: U32, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == True{} : Bool})
    -> R4.SR(Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  +E = Gs3.STR.in(d, h2, z, I, N, n, hn, hzI, hW, eof, hE, P, p, hp, hPN, G.crc32(o), U32.from_nat(List.length(&2, U32, o)), tl, hY, Arr.AR.toArr(Pk.packr(e, os)), pos, crc, cnt, total, pos, lim, h8)
  +sk = R4.SNA(eof, Gs3.TEF(z, I, N, eof, hzI, hE, P, hPN, G.crc32(o), U32.from_nat(List.length(&2, U32, o)), tl, hY, h8), H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos, lim, N, P, hp, Nt.lt.le2(Nat.sub(N, P), 8n, 1024n, R4.SUBK(P, N, 8n, {==}, h8), {==}))
  R4.SRT(Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RIn{}}, Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RIn{}}, E), d, z, I, N, n, eof, e, lim, Q, G, out, m,
    (m, (({==}, (sk, (P, (p, (os, (pos, (done, (o, (tl, (o2, ({==}, ({==}, (hp, (hPN, (ow, (hD, (hc, (hk, (hY, (hob, (hout, (gz, hm)))))))))))))))))))))), {==})))

# by whether the 8 bytes are in the window
def STT.b(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : List<&2, U32>}, +crc: U32, +cnt: U32, +hc: {crc == Crc32.list(0, o) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.Gz0<tl, o2>, +m: Nat, +hm: {m == Nat.sub(N, P) : Nat}, +total: U32, b: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == b : Bool})
    -> R4.SR(Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match b:
    case True{}:
      STT.in(d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, P, p, os, pos, done, o, tl, o2, hp, hPN, ow, hD, crc, cnt, hc, hk, hY, hob, hout, gz, m, hm, total, h8)
    case False{}:
      STT.ok(d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, P, p, os, pos, done, o, tl, o2, hp, hPN, ow, hD, crc, cnt, hc, hk, hY, hob, hout, gz, m, hm, total, h8)

# Exported: the step at ATrl from RT
def STT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, h: R4.RT(zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m))
    -> R4.SR(Rr.step(Rr.ATrl{}, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match h:
    case (+P, q0):
      match q0:
        case (+p, q1):
          match q1:
            case (+os, q2):
              match q2:
                case (+pos, q3):
                  match q3:
                    case (+done, q4):
                      match q4:
                        case (+o, q5):
                          match q5:
                            case (+tl, q6):
                              match q6:
                                case (+o2, q7):
                                  match q7:
                                    case (+ez, q8):
                                      match q8:
                                        case (+ef, q9):
                                          match q9:
                                            case (+hp, q10):
                                              match q10:
                                                case (+hPN, q11):
                                                  match q11:
                                                    case (+ow, q12):
                                                      match q12:
                                                        case (+hD, q13):
                                                          match q13:
                                                            case (+hc, q14):
                                                              match q14:
                                                                case (+hk, q15):
                                                                  match q15:
                                                                    case (+hY, q16):
                                                                      match q16:
                                                                        case (+hob, q17):
                                                                          match q17:
                                                                            case (+hout, q18):
                                                                              match q18:
                                                                                case (+gz, +hm):
                                                                                  +Ez = Equal.cong(Wn.Wz, Rr.Rd, x => Rr.step(Rr.ATrl{}, x, crc, cnt, total, from, lim, eof), zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez)
                                                                                  +Ef = Equal.cong(U32, Rr.Rd, x => Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, x, lim, eof), from, pos, ef)
                                                                                  R4.SRT(Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Rr.step(Rr.ATrl{}, zz, crc, cnt, total, from, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.ATrl{}, zz, crc, cnt, total, from, lim, eof), Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Equal.trans(Rr.Rd, Rr.step(Rr.ATrl{}, zz, crc, cnt, total, from, lim, eof), Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, lim, eof), Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Ez, Ef)), d, z, I, N, n, eof, e, lim, Q, G, out, m,
                                                                                    STT.b(d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, P, p, os, pos, done, o, tl, o2, hp, hPN, ow, hD, crc, cnt, hc, hk, hY, hob, hout, gz, m, hm, total, Nat.is_lt(N, Nat.add(P, 8n)), {==}))
