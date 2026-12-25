# The header scanner's CRC16 check, as the reader carries it (Rd's crc and
# cnt during AScan: hc1 and hbad of ghs's hcs; laws source_complete /
# source_rejected). HAPP: hcs over an append; HVK: a scan from a valid
# phase stays valid; SOK / SCO: sc_hc at the header's end with no CRC16
# byte flagged goes on as before (sc_at's good case), and inside the
# header keeps the CRC and check (more input). HWV: a whole header hdr ++
# c16 scanned from HFix{10} (gor, ending in HEnd, the CRC16's shape C2)
# flags nothing exactly when SPEC's hcrc_ok holds (ghs SPLIT: the scan's
# CRC16 part is c16, by length). Hand-written.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../reader.bend as Rr
import ../head.bend as Gzh
import ./gsv.bend as Gv
import ./gsn.bend as Gn
import ./ghs.bend as Gs
import ./ght.bend as Gt
import ./ghc.bend as Hc
import ./ghm.bend as Hm
import ./gch1.bend as H1
import ./gch2.bend as H2
import ./gcf1.bend as Gc1
import ../../deflate/proof/cs12.bend as C12
import ../../crc32/crc32.bend as Crc32
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# The reader's crc and cnt
# ------------------------

def hc1(r: U32 & U32) -> U32:
  match r:
    case (+c, +b):
      c

def hbad(r: U32 & U32) -> U32:
  match r:
    case (+c, +b):
      b

# Exported: a pair is its parts
def PE(r: U32 & U32) -> {(hc1(r), hbad(r)) == r : U32 & U32}:
  match r:
    case (+c, +b):
      {==}

# Exported: hcs over an append
def HAPP(Y: List<&2, U32>, +X2: List<&2, U32>, +flg: U32, +h: Rr.Hp, r: U32 & U32) -> {Gs.hcs(BL.app(Y, X2), flg, h, r) == Gs.hcs(X2, flg, Gv.hkh(Y, flg, h), Gs.hcs(Y, flg, h, r)) : U32 & U32}:
  match Y:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      match r:
        case (+crc, +bad):
          HAPP(t, X2, flg, Rr.hs_byte(flg, h, b), Gs.cb(flg, h, b, crc, bad))

# a CRC16 phase steps to a valid phase
def HVS.c(c: Bool, +l: U32, +flg: U32, +e1: {U32.is_eq(l, 1) == c : Bool}, +hvh: {Gs.hv(flg, Rr.HCrc{l}) == True{} : Bool}) -> {Gs.hv(flg, Rr.hs_if(c, Rr.HEnd{}, Rr.HCrc{(l - 1 : U32)})) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +fh = Arr.BP.and.l(U32.is_ne((flg .&. 2 : U32), 0), Bool.or(U32.is_eq(l, 1), U32.is_eq(l, 2)), hvh)
      +ho = Arr.BP.and.r(U32.is_ne((flg .&. 2 : U32), 0), Bool.or(U32.is_eq(l, 1), U32.is_eq(l, 2)), hvh)
      +h2 = Equal.trans(Bool, U32.is_eq(l, 2), Bool.or(U32.is_eq(l, 1), U32.is_eq(l, 2)), True{}, Equal.cong(Bool, Bool, x => Bool.or(x, U32.is_eq(l, 2)), False{}, U32.is_eq(l, 1), Equal.sym(Bool, U32.is_eq(l, 1), False{}, e1)), ho)
      +el = Nt.ueq(l, 2, h2)
      Equal.trans(Bool, Gs.hv(flg, Rr.HCrc{(l - 1 : U32)}), Gs.hv(flg, Rr.HCrc{(2 - 1 : U32)}), True{},
        Equal.cong(U32, Bool, v => Gs.hv(flg, Rr.HCrc{(v - 1 : U32)}), l, 2, el),
        Equal.cong(Bool, Bool, x => Bool.and(x, Bool.or(U32.is_eq((2 - 1 : U32), 1), U32.is_eq((2 - 1 : U32), 2))), U32.is_ne((flg .&. 2 : U32), 0), True{}, fh))

def HVS.n(+flg: U32, +h: Rr.Hp, +b: U32, +hc: {Gs.isc(h) == False{} : Bool}) -> {Gs.hv(flg, Rr.hs_byte(flg, h, b)) == True{} : Bool}:
  Arr.BP.and.l(Gs.hv(flg, Rr.hs_byte(flg, h, b)), U32.is_eq(Rr.hc_got(flg, Rr.hs_byte(flg, h, b)), 0), Gs.NG(flg, h, b, hc))

# Exported: a byte read from a valid phase leads to one
def HVS(+flg: U32, +h: Rr.Hp, +b: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}) -> {Gs.hv(flg, Rr.hs_byte(flg, h, b)) == True{} : Bool}:
  match h:
    case Rr.HCrc{+l}:
      HVS.c(U32.is_eq(l, 1), l, flg, {==}, hvh)
    case Rr.HEnd{}:
      {==}
    case Rr.HFix{+left}:
      HVS.n(flg, Rr.HFix{left}, b, {==})
    case Rr.HXlo{}:
      HVS.n(flg, Rr.HXlo{}, b, {==})
    case Rr.HXhi{+lo}:
      HVS.n(flg, Rr.HXhi{lo}, b, {==})
    case Rr.HExt{+left}:
      HVS.n(flg, Rr.HExt{left}, b, {==})
    case Rr.HName{}:
      HVS.n(flg, Rr.HName{}, b, {==})
    case Rr.HCom{}:
      HVS.n(flg, Rr.HCom{}, b, {==})

# Exported: ... and bytes Y
def HVK(Y: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hvh: {Gs.hv(flg, h) == True{} : Bool}) -> {Gs.hv(flg, Gv.hkh(Y, flg, h)) == True{} : Bool}:
  match Y:
    case Nil{}:
      hvh
    case Con{+b, +t}:
      HVK(t, flg, Rr.hs_byte(flg, h, b), HVS(flg, h, b, hvh))

# Exported: sc_hc at the header's end, no CRC16 byte flagged: sc_at's good
# case (sc_ok)
def SOK(-A: Array<U32>, r: U32 & U32, +hb: {U32.is_eq(hbad(r), 0) == True{} : Bool}, -out: Array<U32>, +q: U32, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool) -> {Rr.sc_hc(Gt.hcz(A, r), out, q, Rr.HEnd{}, pos, n, flg, total, eof) == Rr.sc_at(False{}, True{}, A, out, q, pos, n, flg, Rr.HEnd{}, 0, 0, total, eof) : Rr.Rd}:
  match r:
    case (+c, +b):
      Equal.cong(Bool, Rr.Rd, x => Rr.sc_at(False{}, x, A, out, q, pos, n, flg, Rr.HEnd{}, c, b, total, eof), U32.is_eq(b, 0), True{}, hb)

# Exported: sc_hc inside the header (h1 open): more input, the CRC and
# check kept
def SCO(-A: Array<U32>, r: U32 & U32, -out: Array<U32>, +q: U32, +h1: Rr.Hp, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool, +ho: {Rr.hs_open(h1) == True{} : Bool}) -> {Rr.sc_hc(Gt.hcz(A, r), out, q, h1, pos, n, flg, total, eof) == Rr.Rd{Rr.at_byte(A, q, n, out, pos), hc1(r), hbad(r), total, pos, Rr.AScan{flg, h1}, eof, Rr.rin(eof)} : Rr.Rd}:
  match r:
    case (+c, +b):
      Equal.cong(Bool, Rr.Rd, x => Rr.sc_at(x, U32.is_eq(b, 0), A, out, q, pos, n, flg, h1, c, b, total, eof), Rr.hs_open(h1), True{}, ho)

# Lists
# -----

def isz(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+k:
      False{}

def prd(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+k:
      k

def hd0(+l: List<&2, U32>) -> U32:
  match l:
    case Nil{}:
      0
    case Con{+x, +t}:
      x

def tl0(+l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{+x, +t}:
      t

# Exported: equal appends, the first parts of one length: equal first parts
def CANL(Yh: List<&2, U32>, A: List<&2, U32>, +Yc: List<&2, U32>, +B: List<&2, U32>, +e: {BL.app(Yh, Yc) == BL.app(A, B) : List<&2, U32>}, +hl: {Pk.lenn(Yh) == Pk.lenn(A) : Nat}) -> {Yh == A : List<&2, U32>}:
  match Yh:
    case Nil{}:
      match A:
        case Nil{}:
          {==}
        case Con{+a, +u}:
          Nt.clash.ft({[] == Con{a, u} : List<&2, U32>}, Equal.sym(Bool, True{}, False{}, Equal.cong(Nat, Bool, v => isz(v), 0n, 1n+Pk.lenn(u), hl)))
    case Con{+y, +t}:
      match A:
        case Nil{}:
          Nt.clash.ft({Con{y, t} == [] : List<&2, U32>}, Equal.cong(Nat, Bool, v => isz(v), 1n+Pk.lenn(t), 0n, hl))
        case Con{+a, +u}:
          +ea = Equal.cong(List<&2, U32>, U32, l => hd0(l), Con{y, BL.app(t, Yc)}, Con{a, BL.app(u, B)}, e)
          +et = CANL(t, u, Yc, B, Equal.cong(List<&2, U32>, List<&2, U32>, l => tl0(l), Con{y, BL.app(t, Yc)}, Con{a, BL.app(u, B)}, e), Equal.cong(Nat, Nat, v => prd(v), 1n+Pk.lenn(t), 1n+Pk.lenn(u), hl))
          Equal.trans(List<&2, U32>, Con{y, t}, Con{a, t}, Con{a, u}, Equal.cong(U32, List<&2, U32>, x => Con{x, t}, y, a, ea), Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{a, l}, t, u, et))

# Exported: ... and the rest equal
def CANA(A: List<&2, U32>, +Yc: List<&2, U32>, +B: List<&2, U32>, +e: {BL.app(A, Yc) == BL.app(A, B) : List<&2, U32>}) -> {Yc == B : List<&2, U32>}:
  match A:
    case Nil{}:
      e
    case Con{+a, +u}:
      CANA(u, Yc, B, Equal.cong(List<&2, U32>, List<&2, U32>, l => tl0(l), Con{a, BL.app(u, Yc)}, Con{a, BL.app(u, B)}, e))

def ACN(c: Nat, +x: Nat, +y: Nat, +e: {Nat.add(c, x) == Nat.add(c, y) : Nat}) -> {x == y : Nat}:
  match c:
    case 0n:
      e
    case 1n+(+k):
      ACN(k, x, y, Equal.cong(Nat, Nat, v => prd(v), 1n+Nat.add(k, x), 1n+Nat.add(k, y), e))

# Exported: equal appends, the second parts of one length: the first
# parts of one length
def CLN(+Yh: List<&2, U32>, +A: List<&2, U32>, +Yc: List<&2, U32>, +B: List<&2, U32>, +e: {BL.app(Yh, Yc) == BL.app(A, B) : List<&2, U32>}, +l: {Pk.lenn(Yc) == Pk.lenn(B) : Nat}) -> {Pk.lenn(Yh) == Pk.lenn(A) : Nat}:
  -N = Nat
  +a = Pk.lenn(Yh)
  +b = Pk.lenn(A)
  +c = Pk.lenn(B)
  +e1 = Equal.trans(N, Nat.add(a, c), Nat.add(a, Pk.lenn(Yc)), Nat.add(b, c),
    Equal.cong(N, N, v => Nat.add(a, v), c, Pk.lenn(Yc), Equal.sym(N, Pk.lenn(Yc), c, l)),
    Equal.trans(N, Nat.add(a, Pk.lenn(Yc)), Pk.lenn(BL.app(Yh, Yc)), Nat.add(b, c), Equal.sym(N, Pk.lenn(BL.app(Yh, Yc)), Nat.add(a, Pk.lenn(Yc)), Lk.lenn.app(Yh, Yc)),
      Equal.trans(N, Pk.lenn(BL.app(Yh, Yc)), Pk.lenn(BL.app(A, B)), Nat.add(b, c), Equal.cong(List<&2, U32>, N, x => Pk.lenn(x), BL.app(Yh, Yc), BL.app(A, B), e), Lk.lenn.app(A, B))))
  +e2 = Equal.trans(N, Nat.add(c, a), Nat.add(a, c), Nat.add(c, b), Nt.add.comm(c, a), Equal.trans(N, Nat.add(a, c), Nat.add(b, c), Nat.add(c, b), e1, Nt.add.comm(b, c)))
  ACN(c, a, b, e2)

# The CRC16's length
# ------------------

def LC2.b(b: Bool, c16: List<&2, U32>, +hc2: {H2.C2(c16, b) == True{} : Bool}) -> {Pk.lenn(c16) == U32.to_nat((Rr.pick(b, 2, 0) - 0 : U32)) : Nat}:
  match b:
    case False{}:
      match c16:
        case Nil{}:
          {==}
        case Con{+x, +t}:
          Nt.clash.ft({Pk.lenn(Con{x, t}) == U32.to_nat((Rr.pick(False{}, 2, 0) - 0 : U32)) : Nat}, hc2)
    case True{}:
      match c16:
        case Nil{}:
          Nt.clash.ft({Pk.lenn([]) == U32.to_nat((Rr.pick(True{}, 2, 0) - 0 : U32)) : Nat}, hc2)
        case Con{+x, t}:
          match t:
            case Nil{}:
              Nt.clash.ft({Pk.lenn([x]) == U32.to_nat((Rr.pick(True{}, 2, 0) - 0 : U32)) : Nat}, hc2)
            case Con{+y, t2}:
              match t2:
                case Nil{}:
                  {==}
                case Con{+w, +t3}:
                  Nt.clash.ft({Pk.lenn(Con{x, Con{y, Con{w, t3}}}) == U32.to_nat((Rr.pick(True{}, 2, 0) - 0 : U32)) : Nat}, hc2)

# Exported: the CRC16's length is what the scan counts at the end
def LC2(+c16: List<&2, U32>, +flg: U32, +hc2: {H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool}) -> {Pk.lenn(c16) == U32.to_nat((Rr.hc_got(flg, Rr.HEnd{}) - Rr.hc_got(flg, Rr.HFix{10}) : U32)) : Nat}:
  +f = U32.is_ne((flg .&. 2 : U32), 0)
  LC2.b(f, c16, Equal.trans(Bool, H2.C2(c16, f), H2.C2(c16, G.flag(flg, 1n)), True{}, Equal.cong(Bool, Bool, x => H2.C2(c16, x), f, G.flag(flg, 1n), H1.FL1(flg)), hc2))

# The whole header
# ----------------

def HWH.go(+HH: List<&2, U32>, +hdr: List<&2, U32>, +c16: List<&2, U32>, +flg: U32, +eH: {HH == BL.app(hdr, c16) : List<&2, U32>}, +he: {Gv.hkh(HH, flg, Rr.HFix{10}) == Rr.HEnd{} : Rr.Hp}, +hc2: {H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool}, sp: Gs.SPL(HH, flg, Rr.HFix{10}, 0, 0))
    -> {Gs.hcs(HH, flg, Rr.HFix{10}, (0, 0)) == (Gs.crcs(hdr, 0), Gs.chk(c16, 0, Gs.crcs(hdr, 0), 0)) : U32 & U32}:
  match sp:
    case (+Yh, r0):
      match r0:
        case (+Yc, r1):
          match r1:
            case (+eY, r2):
              match r2:
                case (+lY, +eS):
                  -L = List<&2, U32>
                  -P = U32 & U32
                  +g0 = Rr.hc_got(flg, Rr.HFix{10})
                  +lY2 = Equal.trans(Nat, Pk.lenn(Yc), U32.to_nat((Rr.hc_got(flg, Gv.hkh(HH, flg, Rr.HFix{10})) - g0 : U32)), U32.to_nat((Rr.hc_got(flg, Rr.HEnd{}) - g0 : U32)), lY,
                    Equal.cong(Rr.Hp, Nat, x => U32.to_nat((Rr.hc_got(flg, x) - g0 : U32)), Gv.hkh(HH, flg, Rr.HFix{10}), Rr.HEnd{}, he))
                  +lc = Equal.trans(Nat, Pk.lenn(Yc), U32.to_nat((Rr.hc_got(flg, Rr.HEnd{}) - g0 : U32)), Pk.lenn(c16), lY2, Equal.sym(Nat, Pk.lenn(c16), U32.to_nat((Rr.hc_got(flg, Rr.HEnd{}) - g0 : U32)), LC2(c16, flg, hc2)))
                  +ea = Equal.trans(L, BL.app(Yh, Yc), HH, BL.app(hdr, c16), Equal.sym(L, HH, BL.app(Yh, Yc), eY), eH)
                  +eh = CANL(Yh, hdr, Yc, c16, ea, CLN(Yh, hdr, Yc, c16, ea, lc))
                  +ec = CANA(hdr, Yc, c16, Equal.trans(L, BL.app(hdr, Yc), BL.app(Yh, Yc), BL.app(hdr, c16), Equal.cong(L, L, l => BL.app(l, Yc), hdr, Yh, Equal.sym(L, Yh, hdr, eh)), ea))
                  Equal.trans(P, Gs.hcs(HH, flg, Rr.HFix{10}, (0, 0)), (Gs.crcs(Yh, 0), Gs.chk(Yc, 0, Gs.crcs(Yh, 0), 0)), (Gs.crcs(hdr, 0), Gs.chk(c16, 0, Gs.crcs(hdr, 0), 0)), eS,
                    Equal.trans(P, (Gs.crcs(Yh, 0), Gs.chk(Yc, 0, Gs.crcs(Yh, 0), 0)), (Gs.crcs(hdr, 0), Gs.chk(Yc, 0, Gs.crcs(hdr, 0), 0)), (Gs.crcs(hdr, 0), Gs.chk(c16, 0, Gs.crcs(hdr, 0), 0)),
                      Equal.cong(L, P, l => (Gs.crcs(l, 0), Gs.chk(Yc, 0, Gs.crcs(l, 0), 0)), Yh, hdr, eh),
                      Equal.cong(L, P, l => (Gs.crcs(hdr, 0), Gs.chk(l, 0, Gs.crcs(hdr, 0), 0)), Yc, c16, ec)))

# Exported: a whole header hdr ++ c16 scanned from HFix{10}: hdr into the
# CRC, c16 checked against it
def HWH(+HH: List<&2, U32>, +hdr: List<&2, U32>, +c16: List<&2, U32>, +flg: U32, +eH: {HH == BL.app(hdr, c16) : List<&2, U32>}, +hg: {Gv.gor(HH, flg, Rr.HFix{10}, Rr.hs_open(Rr.HFix{10})) == True{} : Bool}, +he: {Gv.hkh(HH, flg, Rr.HFix{10}) == Rr.HEnd{} : Rr.Hp}, +hc2: {H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool})
    -> {Gs.hcs(HH, flg, Rr.HFix{10}, (0, 0)) == (Gs.crcs(hdr, 0), Gs.chk(c16, 0, Gs.crcs(hdr, 0), 0)) : U32 & U32}:
  HWH.go(HH, hdr, c16, flg, eH, he, hc2, Gs.SPLIT(HH, flg, Rr.HFix{10}, 0, 0, hg, {==}))

# two tests, the flag as their conjunction says
def GV(p: Bool, q: Bool, +v: Bool, +h: {Bool.and(p, Bool.and(q, True{})) == v : Bool}) -> {U32.is_eq(Gzh.pick(Bool.not(q), 1, Gzh.pick(Bool.not(p), 1, 0)), 0) == v : Bool}:
  match p, q:
    case True{}, True{}:
      h
    case True{}, False{}:
      h
    case False{}, True{}:
      h
    case False{}, False{}:
      h

def VAL.b(on: Bool, +hdr: List<&2, U32>, c16: List<&2, U32>, +flg: U32, +eon: {G.flag(flg, 1n) == on : Bool}, +hc2: {H2.C2(c16, on) == True{} : Bool}, +C: U32, +eC: {C == G.crc32(hdr) : U32}, +v: Bool, +h: {G.hcrc_ok.if(hdr, c16, on) == v : Bool}) -> {U32.is_eq(Gs.chk(c16, 0, C, 0), 0) == v : Bool}:
  match on:
    case False{}:
      match c16:
        case Nil{}:
          h
        case Con{+x, +t}:
          Nt.clash.ft({U32.is_eq(Gs.chk(Con{x, t}, 0, C, 0), 0) == v : Bool}, hc2)
    case True{}:
      match c16:
        case Nil{}:
          Nt.clash.ft({U32.is_eq(Gs.chk([], 0, C, 0), 0) == v : Bool}, hc2)
        case Con{+c0, t}:
          match t:
            case Nil{}:
              Nt.clash.ft({U32.is_eq(Gs.chk([c0], 0, C, 0), 0) == v : Bool}, hc2)
            case Con{+c1, t2}:
              match t2:
                case Nil{}:
                  +Cr = G.crc32(hdr)
                  +E = U32.and(Cr, 65535)
                  +hk = Hc.HOK(flg, hdr, c0, c1, eon, v, Equal.trans(Bool, G.hcrc_ok.if(hdr, [c0, c1], G.flag(flg, 1n)), G.hcrc_ok.if(hdr, [c0, c1], True{}), v, Equal.cong(Bool, Bool, x => G.hcrc_ok.if(hdr, [c0, c1], x), G.flag(flg, 1n), True{}, eon), h))
                  Equal.trans(Bool, U32.is_eq(Gs.chk([c0, c1], 0, C, 0), 0), U32.is_eq(Gs.chk([c0, c1], 0, Cr, 0), 0), v,
                    Equal.cong(U32, Bool, c => U32.is_eq(Gs.chk([c0, c1], 0, c, 0), 0), C, Cr, eC),
                    GV(U32.is_eq(c0, U32.and(E, 255)), U32.is_eq(c1, U32.and(U32.shrn(E, 8n), 255)), v, hk))
                case Con{+w, +t3}:
                  Nt.clash.ft({U32.is_eq(Gs.chk(Con{c0, Con{c1, Con{w, t3}}}, 0, C, 0), 0) == v : Bool}, hc2)

# Exported: a whole header flags nothing exactly when SPEC's hcrc_ok holds
def HWV(+HH: List<&2, U32>, +hdr: List<&2, U32>, +c16: List<&2, U32>, +flg: U32, +eH: {HH == BL.app(hdr, c16) : List<&2, U32>}, +hg: {Gv.gor(HH, flg, Rr.HFix{10}, Rr.hs_open(Rr.HFix{10})) == True{} : Bool}, +he: {Gv.hkh(HH, flg, Rr.HFix{10}) == Rr.HEnd{} : Rr.Hp}, +hc2: {H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool}, +hby: {Sp.is_bytes(hdr) == True{} : Bool}, +v: Bool, +h: {G.hcrc_ok(flg, hdr, c16) == v : Bool})
    -> {U32.is_eq(hbad(Gs.hcs(HH, flg, Rr.HFix{10}, (0, 0))), 0) == v : Bool}:
  +C = Gs.crcs(hdr, 0)
  +eC = Equal.trans(U32, C, Crc32.list(0, hdr), G.crc32(hdr), Gt.CRS(hdr, 0),
    Equal.trans(U32, Crc32.list(0, hdr), G.crc32(BL.bytes(hdr)), G.crc32(hdr), Equal.sym(U32, G.crc32(BL.bytes(hdr)), Crc32.list(0, hdr), Gc1.CRC(hdr)), Equal.cong(List<&2, U32>, U32, l => G.crc32(l), BL.bytes(hdr), hdr, C12.bytes.id(hdr, hby))))
  Equal.trans(Bool, U32.is_eq(hbad(Gs.hcs(HH, flg, Rr.HFix{10}, (0, 0))), 0), U32.is_eq(Gs.chk(c16, 0, C, 0), 0), v,
    Equal.cong(U32 & U32, Bool, r => U32.is_eq(hbad(r), 0), Gs.hcs(HH, flg, Rr.HFix{10}, (0, 0)), (C, Gs.chk(c16, 0, C, 0)), HWH(HH, hdr, c16, flg, eH, hg, he, hc2)),
    VAL.b(G.flag(flg, 1n), hdr, c16, flg, {==}, hc2, C, eC, v, h))

def h10(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32) -> List<&2, U32>:
  [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]

# Exported: a member's header bytes (gsn's HDB) are SPEC's header, then c16
def HDBE(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>) -> {Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16) == BL.app(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16) : List<&2, U32>}:
  -L = List<&2, U32>
  +H10 = h10(flg, m0, m1, m2, m3, xfl, osb)
  +A3 = BL.app(BL.app(BL.app(H10, ex), nm), cm)
  +e1 = Equal.trans(L, BL.app(H10, BL.app(ex, BL.app(nm, BL.app(cm, c16)))), BL.app(BL.app(H10, ex), BL.app(nm, BL.app(cm, c16))), BL.app(A3, c16),
    Equal.sym(L, BL.app(BL.app(H10, ex), BL.app(nm, BL.app(cm, c16))), BL.app(H10, BL.app(ex, BL.app(nm, BL.app(cm, c16)))), Lk.app.assoc(H10, ex, BL.app(nm, BL.app(cm, c16)))),
    Equal.trans(L, BL.app(BL.app(H10, ex), BL.app(nm, BL.app(cm, c16))), BL.app(BL.app(BL.app(H10, ex), nm), BL.app(cm, c16)), BL.app(A3, c16),
      Equal.sym(L, BL.app(BL.app(BL.app(H10, ex), nm), BL.app(cm, c16)), BL.app(BL.app(H10, ex), BL.app(nm, BL.app(cm, c16))), Lk.app.assoc(BL.app(H10, ex), nm, BL.app(cm, c16))),
      Equal.sym(L, BL.app(A3, c16), BL.app(BL.app(BL.app(H10, ex), nm), BL.app(cm, c16)), Lk.app.assoc(BL.app(BL.app(H10, ex), nm), cm, c16))))
  Equal.trans(L, Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), BL.app(A3, c16), BL.app(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16), e1,
    Equal.cong(L, L, l => BL.app(l, c16), A3, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Hm.HE([], flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm)))
