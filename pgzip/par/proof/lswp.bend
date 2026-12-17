# The chain into its next view (chain.bend's swap; PAR-PLAN.md 10, SWP).
# Written by gen_lswp.py.
# SWP: a chain with CI in the view z[I, I + N), its status not damage, whose
# unused bits start at or past byte Sx of the view (8 Sx + bc <= 8 bp), swapped
# into z[I + Sx, I + Sx + N2) (Sx + N2 >= N, an input's end stays one) has CI
# there (lview's SWR for the reader; the pieces put out and em are kept) and
# is not stk: 8 (bp - Sx) >= bc.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/hbits.bend as Hi
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lview.bend as Lv
import ./lstepn.bend as Ln

# Numbers
# -------

# an equation with its type given (a rewrite's needs one)
def EB(-a: Bool, -b: Bool, +e: {a == b : Bool}) -> {a == b : Bool}:
  e

def DH(+x: Nat) -> {Nat.is_lt(x, Nat.double(Hi.half(x))) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+y):
      DH(y)

# 8 (c / 8) <= c
def D8H(+c: Nat) -> {Nat.is_lt(Ta.d8(C2.halfk(3n, c)), 1n+c) == True{} : Bool}:
  +h1 = Hi.half(c)
  +h2 = Hi.half(h1)
  +h3 = Hi.half(h2)
  +a = Nt.nlt.le(Nat.double(h3), h2, DH(h2))
  +b = Nt.DM(Nat.double(h3), h2, a)
  +c1 = Nt.nlt.le(Nat.double(h2), h1, DH(h1))
  +d1 = Nt.le.trans(Nat.double(Nat.double(h3)), Nat.double(h2), h1, b, c1)
  +e1 = Nt.DM(Nat.double(Nat.double(h3)), h1, d1)
  +f1 = Nt.nlt.le(Nat.double(h1), c, DH(c))
  Nt.le.trans(Ta.d8(h3), Nat.double(h1), c, e1, f1)

def ADDL(K: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(K, a), Nat.add(K, b)) == Nat.is_lt(a, b) : Bool}:
  match K:
    case 0n:
      {==}
    case 1n+p:
      ADDL(p, a, b)

# Exported: 8 bp >= bc + 8 Sx gives bp >= bc / 8 + Sx (SWR's hq)
def HQS(+bp: Nat, +bc: Nat, +Sx: Nat, +h: {Nat.is_lt(Ta.d8(bp), Nat.add(bc, Ta.d8(Sx))) == False{} : Bool}) -> {Nat.is_lt(bp, Nat.add(C2.halfk(3n, bc), Sx)) == False{} : Bool}:
  +hk = C2.halfk(3n, bc)
  +l1 = Nt.add.le.l(Ta.d8(hk), bc, Ta.d8(Sx), D8H(bc))
  +l2 = Nt.nlt.le(Nat.add(bc, Ta.d8(Sx)), Ta.d8(bp), h)
  +l3 = Nt.le.trans(Nat.add(Ta.d8(hk), Ta.d8(Sx)), Nat.add(bc, Ta.d8(Sx)), Ta.d8(bp), l1, l2)
  +l4 = Nt.le.rw(Ta.d8(Nat.add(hk, Sx)), Nat.add(Ta.d8(hk), Ta.d8(Sx)), Ta.d8(bp), Ta.d8.add(hk, Sx), l3)
  Ta.d8.ge(bp, Nat.add(hk, Sx), Nt.le.flip(Ta.d8(Nat.add(hk, Sx)), Ta.d8(bp), l4))

# Exported: and then 8 (bp - Sx) >= bc
def NSK(+bp: Nat, +bc: Nat, +Sx: Nat, +hS: {Nat.is_lt(bp, Sx) == False{} : Bool}, +h: {Nat.is_lt(Ta.d8(bp), Nat.add(bc, Ta.d8(Sx))) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(Nat.sub(bp, Sx)), bc) == False{} : Bool}:
  +r = Nat.sub(bp, Sx)
  +e1 = ADDL(Ta.d8(Sx), Ta.d8(r), bc)
  +e2 = Equal.trans(Nat, Nat.add(Ta.d8(Sx), Ta.d8(r)), Ta.d8(Nat.add(Sx, r)), Ta.d8(bp), Equal.sym(Nat, Ta.d8(Nat.add(Sx, r)), Nat.add(Ta.d8(Sx), Ta.d8(r)), Ta.d8.add(Sx, r)), Equal.cong(Nat, Nat, k => Ta.d8(k), Nat.add(Sx, r), bp, Arr.V.Sub.back(bp, Sx, hS)))
  +e3 = Nt.add.comm(Ta.d8(Sx), bc)
  +x = EB(Nat.is_lt(Nat.add(Ta.d8(Sx), Ta.d8(r)), Nat.add(Ta.d8(Sx), bc)), False{}, (%Equal.sym(Nat, Nat.add(Ta.d8(Sx), Ta.d8(r)), Ta.d8(bp), e2) : {Nat.is_lt(_, Nat.add(Ta.d8(Sx), bc)) == False{} : Bool}; (%Equal.sym(Nat, Nat.add(Ta.d8(Sx), bc), Nat.add(bc, Ta.d8(Sx)), e3) : {Nat.is_lt(Ta.d8(bp), _) == False{} : Bool}; h)))
  Equal.trans(Bool, Nat.is_lt(Ta.d8(r), bc), Nat.is_lt(Nat.add(Ta.d8(Sx), Ta.d8(r)), Nat.add(Ta.d8(Sx), bc)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Ta.d8(Sx), Ta.d8(r)), Nat.add(Ta.d8(Sx), bc)), Nat.is_lt(Ta.d8(r), bc), e1), x)

# Statuses
# --------

# not damage
def nbad(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RBadCrc{}:
      False{}
    case Rr.RBadSize{}:
      False{}
    case Rr.RBadData{}:
      False{}
    case _:
      True{}

# Exported: in a gzip file's mode no status the invariant allows is damage
def NBK(+K: R4.Km, st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, -zz: W.Wz, +hk: {R4.isok(K) == True{} : Bool}, +h: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}) -> {nbad(st) == True{} : Bool}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      {==}
    case Rr.RIn{}:
      {==}
    case Rr.RDone{}:
      {==}
    case Rr.RBadCrc{}:
      Nt.clash.ft({nbad(Rr.RBadCrc{}) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; h))
    case Rr.RBadSize{}:
      Nt.clash.ft({nbad(Rr.RBadSize{}) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; h))
    case Rr.RBadData{}:
      Nt.clash.ft({nbad(Rr.RBadData{}) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; h))

# The chain's fields
# ------------------

def cbp(c: C.Ch) -> U32:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          Lv.zbp(zz)

def cbc(c: C.Ch) -> U32:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          Lv.zbc(zz)

def cnb(c: C.Ch) -> Bool:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          nbad(st)

# After the swap, by status: stk and the window's place read off
# --------------------------------------------------------------

def SZS.RGo(-A: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, -A2: Array<U32>, +n2: U32, +sw: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof2: Bool, +em: U32, -oc: List<&1, C.Oc>) -> Sigma<&2, &2, {Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.RGo{})}, em, oc}) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.RGo{})}) == pos : U32}>:
  ({==}, {==})

def SZS.RFull(-A: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, -A2: Array<U32>, +n2: U32, +sw: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof2: Bool, +em: U32, -oc: List<&1, C.Oc>) -> Sigma<&2, &2, {Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.RFull{})}, em, oc}) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.RFull{})}) == pos : U32}>:
  ({==}, {==})

def SZS.RIn(-A: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, -last: Bool, -A2: Array<U32>, +n2: U32, +sw: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof2: Bool, +em: U32, -oc: List<&1, C.Oc>) -> Sigma<&2, &2, {Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.RIn{})}, em, oc}) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.RIn{})}) == pos : U32}>:
  match ph:
    case W.PFull{q}:
      ({==}, {==})
    case W.PIn{q}:
      ({==}, {==})
    case W.PHead{}:
      ({==}, {==})
    case W.PHuf{hs}:
      ({==}, {==})
    case W.PSto{l}:
      ({==}, {==})
    case W.PEnd{}:
      ({==}, {==})

def SZS.RDone(-A: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, -A2: Array<U32>, +n2: U32, +sw: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof2: Bool, +em: U32, -oc: List<&1, C.Oc>) -> Sigma<&2, &2, {Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.RDone{})}, em, oc}) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.RDone{})}) == pos : U32}>:
  ({==}, {==})

# swap ignores the old view's array and size
def SWI(st: Rr.Rs, -a: Array<U32>, -A: Array<U32>, +bp: U32, +n0: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, -A2: Array<U32>, +n2: U32, +sw: U32) -> {Lv.swz(st, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, A2, n2, sw) == Lv.swz(st, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw) : W.Wz}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      {==}
    case Rr.RIn{}:
      {==}
    case Rr.RDone{}:
      {==}
    case Rr.RBadCrc{}:
      {==}
    case Rr.RBadSize{}:
      {==}
    case Rr.RBadData{}:
      {==}

# The reader's input window
# -------------------------

# zz with the input window A of n bytes
def sz(zz: W.Wz, A: Array<U32>, +n: U32) -> W.Wz:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      W.Wz{Lr.sab(br, A, n), o, pos, ph, last}

def SH.RM(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +h: R4.RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> {zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}:
  match h:
    case (+os, +q0):
      match q0:
        case (+pos, +q1):
          match q1:
            case (+s, +q2):
              match q2:
                case (+done, +q3):
                  match q3:
                    case (+D, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+pad, +q8):
                                      match q8:
                                        case (+B, +q9):
                                          match q9:
                                            case (+k, +q10):
                                              match q10:
                                                case (+ez, +qz):
                                                  (%Equal.sym(W.Wz, zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k), ez) : {_ == sz(_, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}; {==})

def SH.RT(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> {zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+ez, +qz):
                                      (%Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez) : {_ == sz(_, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}; {==})

def SH.RH(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +from: U32, +first: Bool, +h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> {zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+Y, +q5):
                          match q5:
                            case (+orest, +q6):
                              match q6:
                                case (+ez, +qz):
                                  (%Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez) : {_ == sz(_, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}; {==})

def SH.RS(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +h: R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> {zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+X, +q5):
                          match q5:
                            case (+R, +q6):
                              match q6:
                                case (+o, +q7):
                                  match q7:
                                    case (+tl, +q8):
                                      match q8:
                                        case (+o2, +q9):
                                          match q9:
                                            case (+ez, +qz):
                                              (%Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez) : {_ == sz(_, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}; {==})

def SH.TS(st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +hb: {nbad(st) == True{} : Bool}, +h: R4.RTS(K, st, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> {zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}:
  match st:
    case Rr.RGo{}:
      SH.RT(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, h)
    case Rr.RFull{}:
      SH.RT(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, h)
    case Rr.RIn{}:
      SH.RT(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, h)
    case Rr.RDone{}:
      SH.RT(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, h)
    case Rr.RBadCrc{}:
      Nt.clash.ft({zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}, hb)
    case Rr.RBadSize{}:
      Nt.clash.ft({zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}, hb)
    case Rr.RBadData{}:
      Nt.clash.ft({zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}, hb)

def SH.SS(st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +hb: {nbad(st) == True{} : Bool}, +h: R4.RSS(K, st, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> {zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}:
  match st:
    case Rr.RGo{}:
      SH.RS(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, flg, hp, crc, cnt, h)
    case Rr.RFull{}:
      SH.RS(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, flg, hp, crc, cnt, h)
    case Rr.RIn{}:
      SH.RS(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, flg, hp, crc, cnt, h)
    case Rr.RDone{}:
      SH.RS(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, flg, hp, crc, cnt, h)
    case Rr.RBadCrc{}:
      Nt.clash.ft({zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}, hb)
    case Rr.RBadSize{}:
      Nt.clash.ft({zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}, hb)
    case Rr.RBadData{}:
      Nt.clash.ft({zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}, hb)

# Exported: a reader with the invariant, its status not damage, reads the
# view's bytes (any status)
def SH(at: Rr.At, st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, +hb: {nbad(st) == True{} : Bool}, +h: R4.RA(K, at, zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)) -> {zz == sz(zz, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n) : W.Wz}:
  match at:
    case Rr.AMem{+seen}:
      SH.RM(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, eof, st, seen, h)
    case Rr.ATrl{}:
      SH.TS(st, K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, hb, h)
    case Rr.AHdr{}:
      SH.RH(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, False{}, h)
    case Rr.AFirst{}:
      SH.RH(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, True{}, h)
    case Rr.AScan{+flg, +hp}:
      SH.SS(st, K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, flg, hp, crc, cnt, hb, h)

# The swap
# --------

# Exported: the chain c (four copies) with CI in the view and not stk
def SWQ(c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N) == True{} : Bool}, _ => Sigma<&2, &2, Lr.CI(c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m2), _ => {Lp.stk(c4) == False{} : Bool}>>>

# the swap at status RGo: SWR's reader, stk and the place
def SWP4.RGo(-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +ns: {Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) == False{} : Bool},
  +r: Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RI(K, Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, G, out, m2)>>, +zs: Sigma<&2, &2, {Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}, em, oc}) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}) == pos : U32}>) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match r:
    case (+m2, +q1):
      match q1:
        case (+hm, +ri2):
          match zs:
            case (+eK, +eP):
              +hk2 = Equal.trans(Bool, Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}, em, oc}), Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, eK, ns)
              +hE2 = EB(Nat.is_lt(U32.to_nat(Ln.rpos(Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})})), U32.to_nat(em)), False{}, (%Equal.sym(U32, Ln.rpos(Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}), pos, eP) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(em)) == False{} : Bool}; hE))
              %Equal.sym(C.Ch, C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.Ch{Rr.Rd{Lv.swz(Rr.RGo{}, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}, em, oc}, Lv.SWAP(Rr.RGo{}, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, Lr.pa(p), eofr, em, oc, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2)) : SWQ(_, _, _, _, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
              %Equal.sym(W.Wz, Lv.swz(Rr.RGo{}, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Lv.swz(Rr.RGo{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), SWI(Rr.RGo{}, a, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n0, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw)) : SWQ(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RGo{})}, em, oc}, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
              (m2, (hm, ((ri2, (hE2, hO)), hk2)))

def SWP3.RGo(-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +hq: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool},
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +hr: R4.RI(K, Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match hr:
    case (+r1, +r2):
      match r2:
        case (+r3, +ra):
          +hqs = HQS(U32.to_nat(bp), U32.to_nat(bc), Sx, hq)
          +hS = Lv.GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hqs)
          +ug = EB(Nat.is_lt(U32.to_nat(bp), U32.to_nat(sw)), False{}, (%Equal.sym(Nat, U32.to_nat(sw), Sx, hs) : {Nat.is_lt(U32.to_nat(bp), _) == False{} : Bool}; hS))
          +eu = Equal.trans(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), U32.to_nat(sw)), Nat.sub(U32.to_nat(bp), Sx), Arr.BP.U.sub(bp, sw, ug), Equal.cong(Nat, Nat, k => Nat.sub(U32.to_nat(bp), k), U32.to_nat(sw), Sx, hs))
          +ns = EB(Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, (%Equal.sym(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), Sx), eu) : {Nat.is_lt(Ta.d8(_), U32.to_nat(bc)) == False{} : Bool}; NSK(U32.to_nat(bp), U32.to_nat(bc), Sx, hS, hq)))
          +eq = SH(Lr.pa(p), Rr.RGo{}, K, d, z, I, N, n, e, lim, Q, G, out, m, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, {==}, ra)
          SWP4.RGo(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hE, hO, ns, Lv.SWR(Rr.RGo{}, Lr.pa(p), K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hqs, buf, o, pos, ph, last, crc, cnt, total, eof, eof2, he, eofr, (%eq : R4.RI(K, Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m); (r1, (r3, ra)))), SZS.RGo(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, crc, cnt, total, from, Lr.pa(p), eof2, em, oc))

# the swap at status RFull: SWR's reader, stk and the place
def SWP4.RFull(-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +ns: {Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) == False{} : Bool},
  +r: Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RI(K, Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, G, out, m2)>>, +zs: Sigma<&2, &2, {Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}, em, oc}) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}) == pos : U32}>) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match r:
    case (+m2, +q1):
      match q1:
        case (+hm, +ri2):
          match zs:
            case (+eK, +eP):
              +hk2 = Equal.trans(Bool, Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}, em, oc}), Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, eK, ns)
              +hE2 = EB(Nat.is_lt(U32.to_nat(Ln.rpos(Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})})), U32.to_nat(em)), False{}, (%Equal.sym(U32, Ln.rpos(Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}), pos, eP) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(em)) == False{} : Bool}; hE))
              %Equal.sym(C.Ch, C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.Ch{Rr.Rd{Lv.swz(Rr.RFull{}, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}, em, oc}, Lv.SWAP(Rr.RFull{}, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, Lr.pa(p), eofr, em, oc, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2)) : SWQ(_, _, _, _, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
              %Equal.sym(W.Wz, Lv.swz(Rr.RFull{}, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Lv.swz(Rr.RFull{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), SWI(Rr.RFull{}, a, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n0, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw)) : SWQ(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RFull{})}, em, oc}, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
              (m2, (hm, ((ri2, (hE2, hO)), hk2)))

def SWP3.RFull(-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +hq: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool},
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +hr: R4.RI(K, Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match hr:
    case (+r1, +r2):
      match r2:
        case (+r3, +ra):
          +hqs = HQS(U32.to_nat(bp), U32.to_nat(bc), Sx, hq)
          +hS = Lv.GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hqs)
          +ug = EB(Nat.is_lt(U32.to_nat(bp), U32.to_nat(sw)), False{}, (%Equal.sym(Nat, U32.to_nat(sw), Sx, hs) : {Nat.is_lt(U32.to_nat(bp), _) == False{} : Bool}; hS))
          +eu = Equal.trans(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), U32.to_nat(sw)), Nat.sub(U32.to_nat(bp), Sx), Arr.BP.U.sub(bp, sw, ug), Equal.cong(Nat, Nat, k => Nat.sub(U32.to_nat(bp), k), U32.to_nat(sw), Sx, hs))
          +ns = EB(Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, (%Equal.sym(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), Sx), eu) : {Nat.is_lt(Ta.d8(_), U32.to_nat(bc)) == False{} : Bool}; NSK(U32.to_nat(bp), U32.to_nat(bc), Sx, hS, hq)))
          +eq = SH(Lr.pa(p), Rr.RFull{}, K, d, z, I, N, n, e, lim, Q, G, out, m, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, {==}, ra)
          SWP4.RFull(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hE, hO, ns, Lv.SWR(Rr.RFull{}, Lr.pa(p), K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hqs, buf, o, pos, ph, last, crc, cnt, total, eof, eof2, he, eofr, (%eq : R4.RI(K, Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RFull{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m); (r1, (r3, ra)))), SZS.RFull(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, crc, cnt, total, from, Lr.pa(p), eof2, em, oc))

# the swap at status RIn: SWR's reader, stk and the place
def SWP4.RIn(-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +ns: {Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) == False{} : Bool},
  +r: Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RI(K, Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, G, out, m2)>>, +zs: Sigma<&2, &2, {Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}, em, oc}) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}) == pos : U32}>) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match r:
    case (+m2, +q1):
      match q1:
        case (+hm, +ri2):
          match zs:
            case (+eK, +eP):
              +hk2 = Equal.trans(Bool, Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}, em, oc}), Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, eK, ns)
              +hE2 = EB(Nat.is_lt(U32.to_nat(Ln.rpos(Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})})), U32.to_nat(em)), False{}, (%Equal.sym(U32, Ln.rpos(Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}), pos, eP) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(em)) == False{} : Bool}; hE))
              %Equal.sym(C.Ch, C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.Ch{Rr.Rd{Lv.swz(Rr.RIn{}, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}, em, oc}, Lv.SWAP(Rr.RIn{}, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, Lr.pa(p), eofr, em, oc, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2)) : SWQ(_, _, _, _, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
              %Equal.sym(W.Wz, Lv.swz(Rr.RIn{}, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Lv.swz(Rr.RIn{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), SWI(Rr.RIn{}, a, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n0, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw)) : SWQ(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RIn{})}, em, oc}, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
              (m2, (hm, ((ri2, (hE2, hO)), hk2)))

def SWP3.RIn(-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +hq: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool},
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +hr: R4.RI(K, Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match hr:
    case (+r1, +r2):
      match r2:
        case (+r3, +ra):
          +hqs = HQS(U32.to_nat(bp), U32.to_nat(bc), Sx, hq)
          +hS = Lv.GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hqs)
          +ug = EB(Nat.is_lt(U32.to_nat(bp), U32.to_nat(sw)), False{}, (%Equal.sym(Nat, U32.to_nat(sw), Sx, hs) : {Nat.is_lt(U32.to_nat(bp), _) == False{} : Bool}; hS))
          +eu = Equal.trans(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), U32.to_nat(sw)), Nat.sub(U32.to_nat(bp), Sx), Arr.BP.U.sub(bp, sw, ug), Equal.cong(Nat, Nat, k => Nat.sub(U32.to_nat(bp), k), U32.to_nat(sw), Sx, hs))
          +ns = EB(Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, (%Equal.sym(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), Sx), eu) : {Nat.is_lt(Ta.d8(_), U32.to_nat(bc)) == False{} : Bool}; NSK(U32.to_nat(bp), U32.to_nat(bc), Sx, hS, hq)))
          +eq = SH(Lr.pa(p), Rr.RIn{}, K, d, z, I, N, n, e, lim, Q, G, out, m, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, {==}, ra)
          SWP4.RIn(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hE, hO, ns, Lv.SWR(Rr.RIn{}, Lr.pa(p), K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hqs, buf, o, pos, ph, last, crc, cnt, total, eof, eof2, he, eofr, (%eq : R4.RI(K, Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RIn{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m); (r1, (r3, ra)))), SZS.RIn(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, crc, cnt, total, from, Lr.pa(p), eof2, em, oc))

# the swap at status RDone: SWR's reader, stk and the place
def SWP4.RDone(-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +ns: {Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) == False{} : Bool},
  +r: Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RI(K, Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, G, out, m2)>>, +zs: Sigma<&2, &2, {Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}, em, oc}) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}) == pos : U32}>) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match r:
    case (+m2, +q1):
      match q1:
        case (+hm, +ri2):
          match zs:
            case (+eK, +eP):
              +hk2 = Equal.trans(Bool, Lp.stk(C.Ch{Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}, em, oc}), Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, eK, ns)
              +hE2 = EB(Nat.is_lt(U32.to_nat(Ln.rpos(Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})})), U32.to_nat(em)), False{}, (%Equal.sym(U32, Ln.rpos(Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}), pos, eP) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(em)) == False{} : Bool}; hE))
              %Equal.sym(C.Ch, C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.Ch{Rr.Rd{Lv.swz(Rr.RDone{}, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}, em, oc}, Lv.SWAP(Rr.RDone{}, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, Lr.pa(p), eofr, em, oc, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2)) : SWQ(_, _, _, _, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
              %Equal.sym(W.Wz, Lv.swz(Rr.RDone{}, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Lv.swz(Rr.RDone{}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), SWI(Rr.RDone{}, a, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n0, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw)) : SWQ(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}, em, oc}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eof2, Lv.swst(Rr.RDone{})}, em, oc}, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
              (m2, (hm, ((ri2, (hE2, hO)), hk2)))

def SWP3.RDone(-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +hq: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool},
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +hr: R4.RI(K, Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match hr:
    case (+r1, +r2):
      match r2:
        case (+r3, +ra):
          +hqs = HQS(U32.to_nat(bp), U32.to_nat(bc), Sx, hq)
          +hS = Lv.GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hqs)
          +ug = EB(Nat.is_lt(U32.to_nat(bp), U32.to_nat(sw)), False{}, (%Equal.sym(Nat, U32.to_nat(sw), Sx, hs) : {Nat.is_lt(U32.to_nat(bp), _) == False{} : Bool}; hS))
          +eu = Equal.trans(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), U32.to_nat(sw)), Nat.sub(U32.to_nat(bp), Sx), Arr.BP.U.sub(bp, sw, ug), Equal.cong(Nat, Nat, k => Nat.sub(U32.to_nat(bp), k), U32.to_nat(sw), Sx, hs))
          +ns = EB(Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, (%Equal.sym(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), Sx), eu) : {Nat.is_lt(Ta.d8(_), U32.to_nat(bc)) == False{} : Bool}; NSK(U32.to_nat(bp), U32.to_nat(bc), Sx, hS, hq)))
          +eq = SH(Lr.pa(p), Rr.RDone{}, K, d, z, I, N, n, e, lim, Q, G, out, m, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, {==}, ra)
          SWP4.RDone(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hE, hO, ns, Lv.SWR(Rr.RDone{}, Lr.pa(p), K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hqs, buf, o, pos, ph, last, crc, cnt, total, eof, eof2, he, eofr, (%eq : R4.RI(K, Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RDone{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m); (r1, (r3, ra)))), SZS.RDone(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, crc, cnt, total, from, Lr.pa(p), eof2, em, oc))

# the status split (damage is excluded)
def SWP2(st: Rr.Rs, -a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
  +hb: {nbad(st) == True{} : Bool}, +hq: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool},
  +hci: Lr.CI(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, st}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match st:
    case Rr.RGo{}:
      match hci:
        case (+hr, +h2):
          match h2:
            case (+hE, +hO):
              SWP3.RGo(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hq, hE, hO, hr)
    case Rr.RFull{}:
      match hci:
        case (+hr, +h2):
          match h2:
            case (+hE, +hO):
              SWP3.RFull(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hq, hE, hO, hr)
    case Rr.RIn{}:
      match hci:
        case (+hr, +h2):
          match h2:
            case (+hE, +hO):
              SWP3.RIn(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hq, hE, hO, hr)
    case Rr.RDone{}:
      match hci:
        case (+hr, +h2):
          match h2:
            case (+hE, +hO):
              SWP3.RDone(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hq, hE, hO, hr)
    case Rr.RBadCrc{}:
      Nt.clash.ft(SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadCrc{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadCrc{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadCrc{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadCrc{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G), hb)
    case Rr.RBadSize{}:
      Nt.clash.ft(SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadSize{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadSize{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadSize{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadSize{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G), hb)
    case Rr.RBadData{}:
      Nt.clash.ft(SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadData{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadData{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadData{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RBadData{}}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G), hb)

# at as data
def SWP1(st: Rr.Rs, -a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
  +hb: {nbad(st) == True{} : Bool}, +hq: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool},
  +hci: Lr.CI(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +r: Sigma<&2, &2, Lr.Pl, p => {at == Lr.pa(p) : Rr.At}>) -> SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match r:
    case (+p, +ea):
      %Equal.sym(Rr.At, at, Lr.pa(p), ea) : SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
      SWP2(st, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hb, hq, (%ea : Lr.CI(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci))

# Exported: the chain c with CI, its status not damage and its unused bits
# at or past byte Sx of its view, swapped into the view from Sx
def SWP(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
  +hb: {cnb(c) == True{} : Bool},
  +hq: {Nat.is_lt(Ta.d8(U32.to_nat(cbp(c))), Nat.add(U32.to_nat(cbc(c)), Ta.d8(Sx))) == False{} : Bool},
  +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> SWQ(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, last}:
              match br:
                case D.Br{a, +bp, +n0, +buf, +bc}:
                  SWP1(st, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, sw, eof2, hs, hN, he, hb, hq, hci, Lr.PA(at))
