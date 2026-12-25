# The header scanner's CRC (reader.bend's sc_end: Gzh.hc_run over the bytes
# a scan read; laws source_complete / source_rejected). hcs is the CRC
# and CRC16 check a scan of bytes keeps, a byte at a time (cb): a byte
# read in a CRC16 phase HCrc{l} is checked (its index 2 - l) against the
# CRC, any other goes into the CRC. hv: a valid phase (HCrc{l} only with
# FHCRC set and l 1 or 2); h0: valid with none of the CRC16 read (hc_got
# 0). NG: a byte read in a phase before the CRC16 leads to such a phase.
# SPLIT: a scan of Y from a valid phase reads Y as Yh, into the CRC (crcs),
# then Yc, the CRC16's bytes, hc_got's count of them (from its value at
# the start to its value at the end), checked (chk). Hand-written.
import Base
import ../reader.bend as Rr
import ../head.bend as Gzh
import ./gsv.bend as Gv
import ../../crc32/crc32.bend as Crc32
import ../../deflate/proof/wfill.bend as Wf
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# The model
# ---------

# a valid phase: a CRC16 phase only with FHCRC set and 1 or 2 bytes left
def hv(+flg: U32, +h: Rr.Hp) -> Bool:
  match h:
    case Rr.HCrc{+l}:
      Bool.and(U32.is_ne((flg .&. 2 : U32), 0), Bool.or(U32.is_eq(l, 1), U32.is_eq(l, 2)))
    case _:
      True{}

# a valid phase with none of the CRC16 read
def h0(+flg: U32, +h: Rr.Hp) -> Bool:
  Bool.and(hv(flg, h), U32.is_eq(Rr.hc_got(flg, h), 0))

# the CRC after one more byte
def cr1(+crc: U32, +b: U32) -> U32:
  Crc32.list(crc, [b])

# the CRC and the CRC16 check after the byte b read in phase hp
def cb(+flg: U32, +hp: Rr.Hp, +b: U32, +crc: U32, +bad: U32) -> U32 & U32:
  match hp:
    case Rr.HCrc{+l}:
      (crc, Gzh.pick(Gzh.hc_ne(b, (2 - l : U32), crc), 1, bad))
    case _:
      (cr1(crc, b), bad)

# ... after the bytes bs read from phase hp
def hcs(bs: List<&2, U32>, +flg: U32, +hp: Rr.Hp, r: U32 & U32) -> U32 & U32:
  match bs:
    case Nil{}:
      r
    case Con{+b, t}:
      match r:
        case (+crc, +bad):
          hcs(t, flg, Rr.hs_byte(flg, hp, b), cb(flg, hp, b, crc, bad))

# the CRC after bs, a byte at a time
def crcs(bs: List<&2, U32>, +crc: U32) -> U32:
  match bs:
    case Nil{}:
      crc
    case Con{+b, t}:
      crcs(t, cr1(crc, b))

# the CRC16 bytes bs from index j checked against crc
def chk(bs: List<&2, U32>, +j: U32, +crc: U32, +bad: U32) -> U32:
  match bs:
    case Nil{}:
      bad
    case Con{+b, t}:
      chk(t, (j + 1 : U32), crc, Gzh.pick(Gzh.hc_ne(b, j, crc), 1, bad))

# Phases before the CRC16
# -----------------------

def IF0(c: Bool, +flg: U32, +a: Rr.Hp, +b: Rr.Hp, +ha: {h0(flg, a) == True{} : Bool}, +hb: {h0(flg, b) == True{} : Bool}) -> {h0(flg, Rr.hs_if(c, a, b)) == True{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def C0.c(c: Bool, +flg: U32, +e: {U32.is_ne((flg .&. 2 : U32), 0) == c : Bool}) -> {h0(flg, Rr.hs_if(c, Rr.HCrc{2}, Rr.HEnd{})) == True{} : Bool}:
  match c:
    case True{}:
      Equal.cong(Bool, Bool, x => Bool.and(Bool.and(x, Bool.or(U32.is_eq(2, 1), U32.is_eq(2, 2))), U32.is_eq((2 - 2 : U32), 0)), U32.is_ne((flg .&. 2 : U32), 0), True{}, e)
    case False{}:
      Equal.cong(Bool, Bool, x => Bool.and(True{}, U32.is_eq(Rr.pick(x, 2, 0), 0)), U32.is_ne((flg .&. 2 : U32), 0), False{}, e)

def C0(+flg: U32) -> {h0(flg, Rr.hs_crc(flg)) == True{} : Bool}:
  C0.c(U32.is_ne((flg .&. 2 : U32), 0), flg, {==})

def M0(+flg: U32) -> {h0(flg, Rr.hs_com(flg)) == True{} : Bool}:
  IF0(U32.is_ne((flg .&. 16 : U32), 0), flg, Rr.HCom{}, Rr.hs_crc(flg), {==}, C0(flg))

def N0(+flg: U32) -> {h0(flg, Rr.hs_name(flg)) == True{} : Bool}:
  IF0(U32.is_ne((flg .&. 8 : U32), 0), flg, Rr.HName{}, Rr.hs_com(flg), {==}, M0(flg))

def X0(+flg: U32) -> {h0(flg, Rr.hs_xlen(flg)) == True{} : Bool}:
  IF0(U32.is_ne((flg .&. 4 : U32), 0), flg, Rr.HXlo{}, Rr.hs_name(flg), {==}, N0(flg))

# whether a phase is the CRC16's or the end
def isc(+h: Rr.Hp) -> Bool:
  match h:
    case Rr.HCrc{+l}:
      True{}
    case Rr.HEnd{}:
      True{}
    case _:
      False{}

# Exported: a byte read before the CRC16 leads to a phase before it
def NG(+flg: U32, +h: Rr.Hp, +b: U32, +hc: {isc(h) == False{} : Bool}) -> {h0(flg, Rr.hs_byte(flg, h, b)) == True{} : Bool}:
  match h:
    case Rr.HFix{+left}:
      IF0(U32.is_eq(left, 1), flg, Rr.hs_xlen(flg), Rr.HFix{(left - 1 : U32)}, X0(flg), {==})
    case Rr.HXlo{}:
      {==}
    case Rr.HXhi{+lo}:
      IF0(U32.is_eq((lo + 256 * b : U32), 0), flg, Rr.hs_name(flg), Rr.HExt{(lo + 256 * b : U32)}, N0(flg), {==})
    case Rr.HExt{+left}:
      IF0(U32.is_eq(left, 1), flg, Rr.hs_name(flg), Rr.HExt{(left - 1 : U32)}, N0(flg), {==})
    case Rr.HName{}:
      IF0(U32.is_ne(b, 0), flg, Rr.HName{}, Rr.hs_com(flg), {==}, M0(flg))
    case Rr.HCom{}:
      IF0(U32.is_ne(b, 0), flg, Rr.HCom{}, Rr.hs_crc(flg), {==}, C0(flg))
    case Rr.HCrc{+left}:
      Nt.clash.ft({h0(flg, Rr.hs_byte(flg, Rr.HCrc{left}, b)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hc))
    case Rr.HEnd{}:
      Nt.clash.ft({h0(flg, Rr.hs_byte(flg, Rr.HEnd{}, b)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hc))

# The split of a scan
# -------------------

def SPL(+Y: List<&2, U32>, +flg: U32, +h: Rr.Hp, +crc: U32, +bad: U32) -> Data:
  Sigma<&2, &2, List<&2, U32>, Yh => Sigma<&2, &2, List<&2, U32>, Yc =>
  Sigma<&2, &2, {Y == BL.app(Yh, Yc) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {Pk.lenn(Yc) == U32.to_nat((Rr.hc_got(flg, Gv.hkh(Y, flg, h)) - Rr.hc_got(flg, h) : U32)) : Nat}, _ =>
  {hcs(Y, flg, h, (crc, bad)) == (crcs(Yh, crc), chk(Yc, Rr.hc_got(flg, h), crcs(Yh, crc), bad)) : U32 & U32}>>>>

def SUBS(x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+k:
      SUBS(k)

def USS(+x: U32) -> {U32.to_nat((x - x : U32)) == 0n : Nat}:
  Equal.trans(Nat, U32.to_nat((x - x : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(x)), 0n, Wf.USUB(x, x, U32.to_nat(x), U32.to_nat(x), {==}, {==}, Pk.lt.irrefl(U32.to_nat(x))), SUBS(U32.to_nat(x)))

# nothing read
def SPLIT.z(+flg: U32, +h: Rr.Hp, +crc: U32, +bad: U32) -> SPL([], flg, h, crc, bad):
  ([], ([], ({==}, (Equal.sym(Nat, U32.to_nat((Rr.hc_got(flg, h) - Rr.hc_got(flg, h) : U32)), 0n, USS(Rr.hc_got(flg, h))), {==}))))

# a byte read before the CRC16, then the rest's split
def SPLIT.s(+b: U32, +t: List<&2, U32>, +flg: U32, +h: Rr.Hp, +crc: U32, +bad: U32, +ecb: {cb(flg, h, b, crc, bad) == (cr1(crc, b), bad) : U32 & U32}, +eg: {Rr.hc_got(flg, h) == 0 : U32}, +h0n: {h0(flg, Rr.hs_byte(flg, h, b)) == True{} : Bool}, ih: SPL(t, flg, Rr.hs_byte(flg, h, b), cr1(crc, b), bad)) -> SPL(Con{b, t}, flg, h, crc, bad):
  match ih:
    case (+Th, r0):
      match r0:
        case (+Tc, r1):
          match r1:
            case (+eT, r2):
              match r2:
                case (+lT, +eH):
                  +h1 = Rr.hs_byte(flg, h, b)
                  +eg1 = Nt.ueq(Rr.hc_got(flg, h1), 0, Arr.BP.and.r(hv(flg, h1), U32.is_eq(Rr.hc_got(flg, h1), 0), h0n))
                  +e10 = Equal.trans(U32, Rr.hc_got(flg, h1), 0, Rr.hc_got(flg, h), eg1, Equal.sym(U32, Rr.hc_got(flg, h), 0, eg))
                  (Con{b, Th}, (Tc, (Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{b, l}, t, BL.app(Th, Tc), eT),
                    (Equal.trans(Nat, Pk.lenn(Tc), U32.to_nat((Rr.hc_got(flg, Gv.hkh(t, flg, h1)) - Rr.hc_got(flg, h1) : U32)), U32.to_nat((Rr.hc_got(flg, Gv.hkh(t, flg, h1)) - Rr.hc_got(flg, h) : U32)), lT,
                       Equal.cong(U32, Nat, x => U32.to_nat((Rr.hc_got(flg, Gv.hkh(t, flg, h1)) - x : U32)), Rr.hc_got(flg, h1), Rr.hc_got(flg, h), e10)),
                     Equal.trans(U32 & U32, hcs(t, flg, h1, cb(flg, h, b, crc, bad)), hcs(t, flg, h1, (cr1(crc, b), bad)), (crcs(Th, cr1(crc, b)), chk(Tc, Rr.hc_got(flg, h), crcs(Th, cr1(crc, b)), bad)),
                       Equal.cong(U32 & U32, U32 & U32, r => hcs(t, flg, h1, r), cb(flg, h, b, crc, bad), (cr1(crc, b), bad), ecb),
                       Equal.trans(U32 & U32, hcs(t, flg, h1, (cr1(crc, b), bad)), (crcs(Th, cr1(crc, b)), chk(Tc, Rr.hc_got(flg, h1), crcs(Th, cr1(crc, b)), bad)), (crcs(Th, cr1(crc, b)), chk(Tc, Rr.hc_got(flg, h), crcs(Th, cr1(crc, b)), bad)), eH,
                         Equal.cong(U32, U32 & U32, x => (crcs(Th, cr1(crc, b)), chk(Tc, x, crcs(Th, cr1(crc, b)), bad)), Rr.hc_got(flg, h1), Rr.hc_got(flg, h), e10)))))))

# the CRC16's last byte
def SPLIT.c1(+b: U32, t: List<&2, U32>, +flg: U32, +crc: U32, +bad: U32, +fh: {U32.is_ne((flg .&. 2 : U32), 0) == True{} : Bool}, +hg: {Gv.gor(Con{b, t}, flg, Rr.HCrc{1}, True{}) == True{} : Bool}) -> SPL(Con{b, t}, flg, Rr.HCrc{1}, crc, bad):
  match t:
    case Nil{}:
      ([], ([b], ({==}, (Equal.sym(Nat, U32.to_nat((Rr.pick(U32.is_ne((flg .&. 2 : U32), 0), 2, 0) - (2 - 1 : U32) : U32)), 1n, Equal.cong(Bool, Nat, x => U32.to_nat((Rr.pick(x, 2, 0) - (2 - 1 : U32) : U32)), U32.is_ne((flg .&. 2 : U32), 0), True{}, fh)), {==}))))
    case Con{+b2, +t2}:
      Nt.clash.ft(SPL(Con{b, Con{b2, t2}}, flg, Rr.HCrc{1}, crc, bad), hg)

# the CRC16's two bytes
def SPLIT.c2(+b: U32, t: List<&2, U32>, +flg: U32, +crc: U32, +bad: U32, +fh: {U32.is_ne((flg .&. 2 : U32), 0) == True{} : Bool}, +hg: {Gv.gor(Con{b, t}, flg, Rr.HCrc{2}, True{}) == True{} : Bool}) -> SPL(Con{b, t}, flg, Rr.HCrc{2}, crc, bad):
  match t:
    case Nil{}:
      ([], ([b], ({==}, ({==}, {==}))))
    case Con{+b2, t2}:
      match t2:
        case Nil{}:
          ([], ([b, b2], ({==}, (Equal.sym(Nat, U32.to_nat((Rr.pick(U32.is_ne((flg .&. 2 : U32), 0), 2, 0) - (2 - 2 : U32) : U32)), 2n, Equal.cong(Bool, Nat, x => U32.to_nat((Rr.pick(x, 2, 0) - (2 - 2 : U32) : U32)), U32.is_ne((flg .&. 2 : U32), 0), True{}, fh)), {==}))))
        case Con{+b3, +t3}:
          Nt.clash.ft(SPL(Con{b, Con{b2, Con{b3, t3}}}, flg, Rr.HCrc{2}, crc, bad), hg)

# a CRC16 phase: 1 or 2 bytes left
def SPLIT.o(c1: Bool, +b: U32, +t: List<&2, U32>, +flg: U32, +l: U32, +crc: U32, +bad: U32, +e1: {U32.is_eq(l, 1) == c1 : Bool}, +fh: {U32.is_ne((flg .&. 2 : U32), 0) == True{} : Bool}, +ho: {Bool.or(c1, U32.is_eq(l, 2)) == True{} : Bool}, +hg: {Gv.gor(Con{b, t}, flg, Rr.HCrc{l}, True{}) == True{} : Bool}) -> SPL(Con{b, t}, flg, Rr.HCrc{l}, crc, bad):
  match c1:
    case True{}:
      +el = Nt.ueq(l, 1, e1)
      +e = Equal.sym(U32, l, 1, el)
      %e : SPL(Con{b, t}, flg, Rr.HCrc{_}, crc, bad)
      SPLIT.c1(b, t, flg, crc, bad, fh, Equal.trans(Bool, Gv.gor(Con{b, t}, flg, Rr.HCrc{1}, True{}), Gv.gor(Con{b, t}, flg, Rr.HCrc{l}, True{}), True{}, Equal.cong(U32, Bool, x => Gv.gor(Con{b, t}, flg, Rr.HCrc{x}, True{}), 1, l, e), hg))
    case False{}:
      +el = Nt.ueq(l, 2, ho)
      +e = Equal.sym(U32, l, 2, el)
      %e : SPL(Con{b, t}, flg, Rr.HCrc{_}, crc, bad)
      SPLIT.c2(b, t, flg, crc, bad, fh, Equal.trans(Bool, Gv.gor(Con{b, t}, flg, Rr.HCrc{2}, True{}), Gv.gor(Con{b, t}, flg, Rr.HCrc{l}, True{}), True{}, Equal.cong(U32, Bool, x => Gv.gor(Con{b, t}, flg, Rr.HCrc{x}, True{}), 2, l, e), hg))

# Exported: the split of a scan of Y from a valid phase h
def SPLIT(Y: List<&2, U32>, +flg: U32, +h: Rr.Hp, +crc: U32, +bad: U32, +hg: {Gv.gor(Y, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hvh: {hv(flg, h) == True{} : Bool}) -> SPL(Y, flg, h, crc, bad):
  match Y:
    case Nil{}:
      SPLIT.z(flg, h, crc, bad)
    case Con{+b, +t}:
      match h:
        case Rr.HCrc{+l}:
          +fh = Arr.BP.and.l(U32.is_ne((flg .&. 2 : U32), 0), Bool.or(U32.is_eq(l, 1), U32.is_eq(l, 2)), hvh)
          SPLIT.o(U32.is_eq(l, 1), b, t, flg, l, crc, bad, {==}, fh, Arr.BP.and.r(U32.is_ne((flg .&. 2 : U32), 0), Bool.or(U32.is_eq(l, 1), U32.is_eq(l, 2)), hvh), hg)
        case Rr.HEnd{}:
          Nt.clash.ft(SPL(Con{b, t}, flg, Rr.HEnd{}, crc, bad), hg)
        case Rr.HFix{+left}:
          +h0n = NG(flg, Rr.HFix{left}, b, {==})
          SPLIT.s(b, t, flg, Rr.HFix{left}, crc, bad, {==}, {==}, h0n, SPLIT(t, flg, Rr.hs_byte(flg, Rr.HFix{left}, b), cr1(crc, b), bad, hg, Arr.BP.and.l(hv(flg, Rr.hs_byte(flg, Rr.HFix{left}, b)), U32.is_eq(Rr.hc_got(flg, Rr.hs_byte(flg, Rr.HFix{left}, b)), 0), h0n)))
        case Rr.HXlo{}:
          +h0n = NG(flg, Rr.HXlo{}, b, {==})
          SPLIT.s(b, t, flg, Rr.HXlo{}, crc, bad, {==}, {==}, h0n, SPLIT(t, flg, Rr.hs_byte(flg, Rr.HXlo{}, b), cr1(crc, b), bad, hg, Arr.BP.and.l(hv(flg, Rr.hs_byte(flg, Rr.HXlo{}, b)), U32.is_eq(Rr.hc_got(flg, Rr.hs_byte(flg, Rr.HXlo{}, b)), 0), h0n)))
        case Rr.HXhi{+lo}:
          +h0n = NG(flg, Rr.HXhi{lo}, b, {==})
          SPLIT.s(b, t, flg, Rr.HXhi{lo}, crc, bad, {==}, {==}, h0n, SPLIT(t, flg, Rr.hs_byte(flg, Rr.HXhi{lo}, b), cr1(crc, b), bad, hg, Arr.BP.and.l(hv(flg, Rr.hs_byte(flg, Rr.HXhi{lo}, b)), U32.is_eq(Rr.hc_got(flg, Rr.hs_byte(flg, Rr.HXhi{lo}, b)), 0), h0n)))
        case Rr.HExt{+left}:
          +h0n = NG(flg, Rr.HExt{left}, b, {==})
          SPLIT.s(b, t, flg, Rr.HExt{left}, crc, bad, {==}, {==}, h0n, SPLIT(t, flg, Rr.hs_byte(flg, Rr.HExt{left}, b), cr1(crc, b), bad, hg, Arr.BP.and.l(hv(flg, Rr.hs_byte(flg, Rr.HExt{left}, b)), U32.is_eq(Rr.hc_got(flg, Rr.hs_byte(flg, Rr.HExt{left}, b)), 0), h0n)))
        case Rr.HName{}:
          +h0n = NG(flg, Rr.HName{}, b, {==})
          SPLIT.s(b, t, flg, Rr.HName{}, crc, bad, {==}, {==}, h0n, SPLIT(t, flg, Rr.hs_byte(flg, Rr.HName{}, b), cr1(crc, b), bad, hg, Arr.BP.and.l(hv(flg, Rr.hs_byte(flg, Rr.HName{}, b)), U32.is_eq(Rr.hc_got(flg, Rr.hs_byte(flg, Rr.HName{}, b)), 0), h0n)))
        case Rr.HCom{}:
          +h0n = NG(flg, Rr.HCom{}, b, {==})
          SPLIT.s(b, t, flg, Rr.HCom{}, crc, bad, {==}, {==}, h0n, SPLIT(t, flg, Rr.hs_byte(flg, Rr.HCom{}, b), cr1(crc, b), bad, hg, Arr.BP.and.l(hv(flg, Rr.hs_byte(flg, Rr.HCom{}, b)), U32.is_eq(Rr.hc_got(flg, Rr.hs_byte(flg, Rr.HCom{}, b)), 0), h0n)))
