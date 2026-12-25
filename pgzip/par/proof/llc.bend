# gs4's reader invariant RI at a larger window limit lc >= lim (run.bend:
# the chain at pl_lim(1 + E0), its regions at pl_lim(E0)). lim is in RI's
# OW (|os| <= lim, kept) and in sok's RFull case (lim < pos + 258, not
# kept), so RIL takes RI at status RGo. Written by gen_llc.py.
import Base
import ../../../deflate/window.bend as Wn
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk

# OW at lc
def OWL(+os: List<&2, U32>, +pos: U32, +G: List<&2, U32>, +lim: U32, +lc: U32, +Q: Nat, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +ow: R4.OW(os, pos, G, lim, Q)) -> R4.OW(os, pos, G, lc, Q):
  match ow:
    case (+hp, +ow1):
      match ow1:
        case (+hol, +hg):
          (hp, (Nt.le.trans(Pk.lenn(os), U32.to_nat(lim), U32.to_nat(lc), hol, hll), hg))

# RH at lc
def RHL(+K: R4.Km, -zz: Wn.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +lc: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> R4.RH(K, zz, from, first, d, z, I, N, n, e, lc, Q, G, out, m):
  match h:
    case (+c1, +h1):
      match h1:
        case (+c2, +h2):
          match h2:
            case (+c3, +h3):
              match h3:
                case (+c4, +h4):
                  match h4:
                    case (+c5, +h5):
                      match h5:
                        case (+c6, +h6):
                          match h6:
                            case (+c7, +h7):
                              match h7:
                                case (+c8, +h8):
                                  match h8:
                                    case (+c9, +h9):
                                      match h9:
                                        case (+c10, +h10):
                                          match h10:
                                            case (+c11, +h11):
                                              match h11:
                                                case (+ow, +rest):
                                                  (c1, (c2, (c3, (c4, (c5, (c6, (c7, (c8, (c9, (c10, (c11, (OWL(c3, c4, G, lim, lc, Q, hll, ow), rest))))))))))))

# RS at lc
def RSL(+K: R4.Km, -zz: Wn.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +lc: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +h: R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lc, Q, G, out, m):
  match h:
    case (+c1, +h1):
      match h1:
        case (+c2, +h2):
          match h2:
            case (+c3, +h3):
              match h3:
                case (+c4, +h4):
                  match h4:
                    case (+c5, +h5):
                      match h5:
                        case (+c6, +h6):
                          match h6:
                            case (+c7, +h7):
                              match h7:
                                case (+c8, +h8):
                                  match h8:
                                    case (+c9, +h9):
                                      match h9:
                                        case (+c10, +h10):
                                          match h10:
                                            case (+c11, +h11):
                                              match h11:
                                                case (+c12, +h12):
                                                  match h12:
                                                    case (+c13, +h13):
                                                      match h13:
                                                        case (+c14, +h14):
                                                          match h14:
                                                            case (+ow, +rest):
                                                              (c1, (c2, (c3, (c4, (c5, (c6, (c7, (c8, (c9, (c10, (c11, (c12, (c13, (c14, (OWL(c3, c4, G, lim, lc, Q, hll, ow), rest)))))))))))))))

# RT at lc
def RTL(+K: R4.Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +lc: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lc, Q, G, out, m):
  match h:
    case (+c1, +h1):
      match h1:
        case (+c2, +h2):
          match h2:
            case (+c3, +h3):
              match h3:
                case (+c4, +h4):
                  match h4:
                    case (+c5, +h5):
                      match h5:
                        case (+c6, +h6):
                          match h6:
                            case (+c7, +h7):
                              match h7:
                                case (+c8, +h8):
                                  match h8:
                                    case (+c9, +h9):
                                      match h9:
                                        case (+c10, +h10):
                                          match h10:
                                            case (+c11, +h11):
                                              match h11:
                                                case (+c12, +h12):
                                                  match h12:
                                                    case (+ow, +rest):
                                                      (c1, (c2, (c3, (c4, (c5, (c6, (c7, (c8, (c9, (c10, (c11, (c12, (OWL(c3, c4, G, lim, lc, Q, hll, ow), rest)))))))))))))

# RM at lc
def RML(+K: R4.Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +lc: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +h: R4.RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> R4.RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lc, Q, G, out, m):
  match h:
    case (+c1, +h1):
      match h1:
        case (+c2, +h2):
          match h2:
            case (+c3, +h3):
              match h3:
                case (+c4, +h4):
                  match h4:
                    case (+c5, +h5):
                      match h5:
                        case (+c6, +h6):
                          match h6:
                            case (+c7, +h7):
                              match h7:
                                case (+c8, +h8):
                                  match h8:
                                    case (+c9, +h9):
                                      match h9:
                                        case (+c10, +h10):
                                          match h10:
                                            case (+c11, +h11):
                                              match h11:
                                                case (+c12, +h12):
                                                  match h12:
                                                    case (+c13, +h13):
                                                      match h13:
                                                        case (+c14, +h14):
                                                          match h14:
                                                            case (+ow, +rest):
                                                              (c1, (c2, (c3, (c4, (c5, (c6, (c7, (c8, (c9, (c10, (c11, (c12, (c13, (c14, (OWL(c1, c2, G, lim, lc, Q, hll, ow), rest)))))))))))))))

# RA at status RGo, at lc
def RAG(+K: R4.Km, at: Rr.At, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +lc: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +h: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m)) -> R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lc, Q, G, out, m):
  match at:
    case Rr.AMem{+seen}:
      RML(K, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, lc, Q, G, out, m, hll, h)
    case Rr.ATrl{}:
      RTL(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, lc, Q, G, out, m, hll, h)
    case Rr.AHdr{}:
      RHL(K, zz, from, False{}, d, z, I, N, n, e, lim, lc, Q, G, out, m, hll, h)
    case Rr.AFirst{}:
      RHL(K, zz, from, True{}, d, z, I, N, n, e, lim, lc, Q, G, out, m, hll, h)
    case Rr.AScan{+flg, +hp}:
      RSL(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, lc, Q, G, out, m, hll, h)

# Exported: RI of a reader at status RGo, at any lc >= lim
def RIL(+K: R4.Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof2: Bool, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +lc: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool},
    +h: R4.RI(K, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> R4.RI(K, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, d, z, I, N, n, eof, e, lc, Q, G, out, m):
  match h:
    case (+h0, +h1):
      match h1:
        case (+h2, +ra):
          (h0, (h2, RAG(K, at, zz, crc, cnt, from, eof, d, z, I, N, n, e, lim, lc, Q, G, out, m, hll, ra)))
