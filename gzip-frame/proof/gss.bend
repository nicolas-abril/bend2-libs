# The header scanner (reader.bend's hs_*; laws source_complete /
# source_rejected; gralha-deflate's PROOF-PLAN.md, "Streaming"). hk is the
# scanner as a fold of its per-byte step hs_byte over a byte list: it
# reads while the phase is open (not HEnd) and gives back the phase and
# the bytes it did not read. Over a member's header (SPEC.bend's Member:
# the fixed 10 bytes, then FEXTRA, FNAME, FCOMMENT, FHCRC as FLG says)
# followed by any R, it ends exactly at the header's end: HDR, hk from
# HFix{10} over header ++ R is (HEnd, R). Field by field, each over any
# rest R (the fold over append): FX (the fixed bytes), XF (FEXTRA: XL,
# XLEN; EXTN, its bytes), NF / CF (FNAME / FCOMMENT up to the NUL: ZN,
# ZC), HF (the CRC16); HK0: a closed phase reads nothing.
import Base
import ../reader.bend as Rr
import ../SPEC.bend as G
import ./gch1.bend as H1
import ./gsc.bend as Gc
import ../../deflate/proof/wfill.bend as Wf
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# The fold
# --------

# hs_byte over bs while go (the phase open): the phase reached and the
# bytes not read
def hk(bs: List<&2, U32>, +flg: U32, +hp: Rr.Hp, +go: Bool) -> Rr.Hp & List<&2, U32>:
  match bs:
    case Nil{}:
      (hp, [])
    case Con{+b, t}:
      match go:
        case True{}:
          +h2 = Rr.hs_byte(flg, hp, b)
          hk(t, flg, h2, Rr.hs_open(h2))
        case False{}:
          (hp, Con{b, t})

# Exported: a closed phase reads nothing
def HK0(R: List<&2, U32>, +flg: U32, +hp: Rr.Hp) -> {hk(R, flg, hp, False{}) == (hp, R) : Rr.Hp & List<&2, U32>}:
  match R:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      {==}

# Small facts
# -----------

# not 0: above 0
def NZ(X: Nat, +h: {Nat.is_eq(X, 0n) == False{} : Bool}) -> {Nat.is_lt(0n, X) == True{} : Bool}:
  match X:
    case 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+x):
      {==}

# below its successor
def LTS(x: Nat) -> {Nat.is_lt(x, 1n+x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      LTS(p)

# The fixed 10 bytes
# ------------------

# Exported: HFix{10} reads 10 bytes, then FEXTRA's phase (hs_xlen)
def FX(+flg: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +R: List<&2, U32>) -> {hk(List.append(&2, U32, [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9], R), flg, Rr.HFix{10}, True{}) == hk(R, flg, Rr.hs_xlen(flg), Rr.hs_open(Rr.hs_xlen(flg))) : Rr.Hp & List<&2, U32>}:
  {==}

# FEXTRA
# ------

# Exported: HExt{x} reads the x bytes of data (x at least 1), then FNAME's
# phase
def EXTN(f: Nat, +flg: U32, +x: U32, data: List<&2, U32>, +R: List<&2, U32>, +hf: {Nat.is_lt(List.length(&2, U32, data), 1n+f) == True{} : Bool}, +hl: {List.length(&2, U32, data) == U32.to_nat(x) : Nat}, +h1: {Nat.is_lt(0n, U32.to_nat(x)) == True{} : Bool}) -> {hk(List.append(&2, U32, data, R), flg, Rr.HExt{x}, True{}) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}:
  match f:
    case 0n:
      match data:
        case Nil{}:
          Nt.clash.lt0({hk(List.append(&2, U32, [], R), flg, Rr.HExt{x}, True{}) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}, 0n, Wf.RWR(0n, 0n, U32.to_nat(x), True{}, hl, h1))
        case Con{+b, +t}:
          Nt.clash.lt0({hk(List.append(&2, U32, Con{b, t}, R), flg, Rr.HExt{x}, True{}) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}, List.length(&2, U32, t), hf)
    case 1n+(+f2):
      match data:
        case Nil{}:
          Nt.clash.lt0({hk(List.append(&2, U32, [], R), flg, Rr.HExt{x}, True{}) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}, 0n, Wf.RWR(0n, 0n, U32.to_nat(x), True{}, hl, h1))
        case Con{+b, +t}:
          match t:
            case Nil{}:
              +e1 = Equal.trans(Bool, U32.is_eq(x, 1), Nat.is_eq(U32.to_nat(x), U32.to_nat(1)), True{}, Wf.ueqn(x, 1),
                Equal.cong(Nat, Bool, v => Nat.is_eq(v, U32.to_nat(1)), U32.to_nat(x), 1n, Equal.sym(Nat, 1n, U32.to_nat(x), hl)))
              Equal.cong(Bool, Rr.Hp & List<&2, U32>, c => hk(R, flg, Rr.hs_if(c, Rr.hs_name(flg), Rr.HExt{(x - 1 : U32)}), Rr.hs_open(Rr.hs_if(c, Rr.hs_name(flg), Rr.HExt{(x - 1 : U32)}))), U32.is_eq(x, 1), True{}, e1)
            case Con{+c, +t2}:
              +L = List.length(&2, U32, t2)
              +hx = Equal.sym(Nat, 1n+1n+L, U32.to_nat(x), hl)
              +e0 = Equal.trans(Bool, U32.is_eq(x, 1), Nat.is_eq(U32.to_nat(x), U32.to_nat(1)), False{}, Wf.ueqn(x, 1),
                Equal.cong(Nat, Bool, v => Nat.is_eq(v, U32.to_nat(1)), U32.to_nat(x), 1n+1n+L, hx))
              +hge = Equal.cong(Nat, Bool, v => Nat.is_lt(v, 1n), U32.to_nat(x), 1n+1n+L, hx)
              +hs = Wf.USUB(x, 1, U32.to_nat(x), 1n, {==}, {==}, hge)
              +hl2 = Equal.sym(Nat, U32.to_nat((x - 1 : U32)), 1n+L, Equal.trans(Nat, U32.to_nat((x - 1 : U32)), Nat.sub(U32.to_nat(x), 1n), 1n+L, hs,
                Equal.cong(Nat, Nat, v => Nat.sub(v, 1n), U32.to_nat(x), 1n+1n+L, hx)))
              +h12 = Wf.RWR(0n, U32.to_nat((x - 1 : U32)), 1n+L, True{}, Equal.sym(Nat, 1n+L, U32.to_nat((x - 1 : U32)), hl2), {==})
              Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, Con{b, Con{c, t2}}, R), flg, Rr.HExt{x}, True{}), hk(List.append(&2, U32, Con{c, t2}, R), flg, Rr.HExt{(x - 1 : U32)}, True{}), hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))),
                Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(List.append(&2, U32, Con{c, t2}, R), flg, Rr.hs_if(v, Rr.hs_name(flg), Rr.HExt{(x - 1 : U32)}), Rr.hs_open(Rr.hs_if(v, Rr.hs_name(flg), Rr.HExt{(x - 1 : U32)}))), U32.is_eq(x, 1), False{}, e0),
                EXTN(f2, flg, (x - 1 : U32), Con{c, t2}, R, hf, hl2, h12))

# XLEN = x read: no bytes (x = 0) or x bytes of data
def XL.c(c: Bool, +flg: U32, +x: U32, +data: List<&2, U32>, +R: List<&2, U32>, +ec: {U32.is_eq(x, 0) == c : Bool}, +hl: {List.length(&2, U32, data) == U32.to_nat(x) : Nat}) -> {hk(List.append(&2, U32, data, R), flg, Rr.hs_if(c, Rr.hs_name(flg), Rr.HExt{x}), Rr.hs_open(Rr.hs_if(c, Rr.hs_name(flg), Rr.HExt{x}))) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}:
  match c:
    case True{}:
      match data:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          +hx0 = Equal.cong(U32, Nat, u => U32.to_nat(u), x, 0, Nt.ueq(x, 0, ec))
          Nt.clash0({hk(List.append(&2, U32, Con{b, t}, R), flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}, List.length(&2, U32, t),
            Equal.sym(Nat, 1n+List.length(&2, U32, t), 0n, Equal.trans(Nat, 1n+List.length(&2, U32, t), U32.to_nat(x), 0n, hl, hx0)))
    case False{}:
      +hn0 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), 0n), U32.is_eq(x, 0), False{}, Equal.sym(Bool, U32.is_eq(x, 0), Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), Wf.ueqn(x, 0)), ec)
      EXTN(List.length(&2, U32, data), flg, x, data, R, LTS(List.length(&2, U32, data)), hl, NZ(U32.to_nat(x), hn0))

# Exported: HXlo reads XLEN's two bytes and the XLEN bytes after them (as
# SPEC's extra_ok.go counts them), then FNAME's phase
def XL(+flg: U32, +x0: U32, +x1: U32, +data: List<&2, U32>, +R: List<&2, U32>, +hl: {Nat.is_eq(List.length(&2, U32, data), U32.to_nat((x0 + 256 * x1 : U32))) == True{} : Bool}) -> {hk(Con{x0, Con{x1, List.append(&2, U32, data, R)}}, flg, Rr.HXlo{}, True{}) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}:
  XL.c(U32.is_eq((x0 + 256 * x1 : U32), 0), flg, (x0 + 256 * x1 : U32), data, R, {==}, Pk.eq.true(List.length(&2, U32, data), U32.to_nat((x0 + 256 * x1 : U32)), hl))

def XF.c(c: Bool, +flg: U32, ex: List<&2, U32>, +R: List<&2, U32>, +hx: {G.extra_ok.if(ex, c) == True{} : Bool}) -> {hk(List.append(&2, U32, ex, R), flg, Rr.hs_if(c, Rr.HXlo{}, Rr.hs_name(flg)), Rr.hs_open(Rr.hs_if(c, Rr.HXlo{}, Rr.hs_name(flg)))) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}:
  match c:
    case False{}:
      match ex:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          Nt.clash.ft({hk(List.append(&2, U32, Con{b, t}, R), flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}, hx)
    case True{}:
      match ex:
        case Nil{}:
          Nt.clash.ft({hk(List.append(&2, U32, [], R), flg, Rr.HXlo{}, True{}) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}, hx)
        case Con{+x0, +m}:
          match m:
            case Nil{}:
              Nt.clash.ft({hk(List.append(&2, U32, [x0], R), flg, Rr.HXlo{}, True{}) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}, hx)
            case Con{+x1, +data}:
              XL(flg, x0, x1, data, R, hx)

# Exported: from FEXTRA's phase, the extra field (none when FLG's FEXTRA
# is clear), then FNAME's phase
def XF(+flg: U32, +ex: List<&2, U32>, +R: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}) -> {hk(List.append(&2, U32, ex, R), flg, Rr.hs_xlen(flg), Rr.hs_open(Rr.hs_xlen(flg))) == hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) : Rr.Hp & List<&2, U32>}:
  Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, ex, R), flg, Rr.hs_xlen(flg), Rr.hs_open(Rr.hs_xlen(flg))), hk(List.append(&2, U32, ex, R), flg, Rr.hs_if(G.flag(flg, 2n), Rr.HXlo{}, Rr.hs_name(flg)), Rr.hs_open(Rr.hs_if(G.flag(flg, 2n), Rr.HXlo{}, Rr.hs_name(flg)))), hk(R, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))),
    Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(List.append(&2, U32, ex, R), flg, Rr.hs_if(v, Rr.HXlo{}, Rr.hs_name(flg)), Rr.hs_open(Rr.hs_if(v, Rr.HXlo{}, Rr.hs_name(flg)))), U32.is_ne((flg .&. 4 : U32), 0), G.flag(flg, 2n), H1.FL2(flg)),
    XF.c(G.flag(flg, 2n), flg, ex, R, hx))

# FNAME, FCOMMENT
# ---------------

# Exported: HName reads FNAME's bytes up to its NUL, then FCOMMENT's phase
def ZN(f: Nat, +flg: U32, nm: List<&2, U32>, +R: List<&2, U32>, +hf: {Nat.is_lt(List.length(&2, U32, nm), 1n+f) == True{} : Bool}, +hok: {G.zstr_ok.go(nm) == True{} : Bool}) -> {hk(List.append(&2, U32, nm, R), flg, Rr.HName{}, True{}) == hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) : Rr.Hp & List<&2, U32>}:
  match f:
    case 0n:
      match nm:
        case Nil{}:
          Nt.clash.ft({hk(List.append(&2, U32, [], R), flg, Rr.HName{}, True{}) == hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) : Rr.Hp & List<&2, U32>}, hok)
        case Con{+b, +t}:
          Nt.clash.lt0({hk(List.append(&2, U32, Con{b, t}, R), flg, Rr.HName{}, True{}) == hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) : Rr.Hp & List<&2, U32>}, List.length(&2, U32, t), hf)
    case 1n+(+f2):
      match nm:
        case Nil{}:
          Nt.clash.ft({hk(List.append(&2, U32, [], R), flg, Rr.HName{}, True{}) == hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) : Rr.Hp & List<&2, U32>}, hok)
        case Con{+b, +t}:
          match t:
            case Nil{}:
              +h0 = Arr.BP.and.l(U32.is_eq(b, 0), True{}, Arr.BP.and.l(Bool.and(U32.is_eq(b, 0), True{}), True{}, hok))
              +hne = Equal.cong(Bool, Bool, v => Bool.not(v), U32.is_eq(b, 0), True{}, h0)
              Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(R, flg, Rr.hs_if(v, Rr.HName{}, Rr.hs_com(flg)), Rr.hs_open(Rr.hs_if(v, Rr.HName{}, Rr.hs_com(flg)))), U32.is_ne(b, 0), False{}, hne)
            case Con{+c, +t2}:
              +L2 = List.length(&2, U32, t2)
              +E = G.bytes_eq(List.drop(&2, U32, Con{c, t2}, L2), [0])
              +N = G.all_nonzero(List.take(&2, U32, Con{c, t2}, L2))
              +hE = Arr.BP.and.l(E, Bool.and(U32.is_ne(b, 0), N), hok)
              +h2r = Arr.BP.and.r(E, Bool.and(U32.is_ne(b, 0), N), hok)
              +hne = Arr.BP.and.l(U32.is_ne(b, 0), N, h2r)
              +hN = Arr.BP.and.r(U32.is_ne(b, 0), N, h2r)
              +hok2 = Equal.trans(Bool, Bool.and(G.bytes_eq(List.drop(&2, U32, Con{c, t2}, Nat.sub(L2, 0n)), [0]), G.all_nonzero(List.take(&2, U32, Con{c, t2}, Nat.sub(L2, 0n)))), Bool.and(E, N), True{},
                Equal.cong(Nat, Bool, k => Bool.and(G.bytes_eq(List.drop(&2, U32, Con{c, t2}, k), [0]), G.all_nonzero(List.take(&2, U32, Con{c, t2}, k))), Nat.sub(L2, 0n), L2, Arr.AR.sub0(L2)),
                Equal.trans(Bool, Bool.and(E, N), Bool.and(True{}, N), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, N), E, True{}, hE), hN))
              Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, Con{b, Con{c, t2}}, R), flg, Rr.HName{}, True{}), hk(List.append(&2, U32, Con{c, t2}, R), flg, Rr.HName{}, True{}), hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))),
                Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(List.append(&2, U32, Con{c, t2}, R), flg, Rr.hs_if(v, Rr.HName{}, Rr.hs_com(flg)), Rr.hs_open(Rr.hs_if(v, Rr.HName{}, Rr.hs_com(flg)))), U32.is_ne(b, 0), True{}, hne),
                ZN(f2, flg, Con{c, t2}, R, hf, hok2))

# Exported: HCom reads FCOMMENT's bytes up to its NUL, then FHCRC's phase
def ZC(f: Nat, +flg: U32, nm: List<&2, U32>, +R: List<&2, U32>, +hf: {Nat.is_lt(List.length(&2, U32, nm), 1n+f) == True{} : Bool}, +hok: {G.zstr_ok.go(nm) == True{} : Bool}) -> {hk(List.append(&2, U32, nm, R), flg, Rr.HCom{}, True{}) == hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) : Rr.Hp & List<&2, U32>}:
  match f:
    case 0n:
      match nm:
        case Nil{}:
          Nt.clash.ft({hk(List.append(&2, U32, [], R), flg, Rr.HCom{}, True{}) == hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) : Rr.Hp & List<&2, U32>}, hok)
        case Con{+b, +t}:
          Nt.clash.lt0({hk(List.append(&2, U32, Con{b, t}, R), flg, Rr.HCom{}, True{}) == hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) : Rr.Hp & List<&2, U32>}, List.length(&2, U32, t), hf)
    case 1n+(+f2):
      match nm:
        case Nil{}:
          Nt.clash.ft({hk(List.append(&2, U32, [], R), flg, Rr.HCom{}, True{}) == hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) : Rr.Hp & List<&2, U32>}, hok)
        case Con{+b, +t}:
          match t:
            case Nil{}:
              +h0 = Arr.BP.and.l(U32.is_eq(b, 0), True{}, Arr.BP.and.l(Bool.and(U32.is_eq(b, 0), True{}), True{}, hok))
              +hne = Equal.cong(Bool, Bool, v => Bool.not(v), U32.is_eq(b, 0), True{}, h0)
              Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(R, flg, Rr.hs_if(v, Rr.HCom{}, Rr.hs_crc(flg)), Rr.hs_open(Rr.hs_if(v, Rr.HCom{}, Rr.hs_crc(flg)))), U32.is_ne(b, 0), False{}, hne)
            case Con{+c, +t2}:
              +L2 = List.length(&2, U32, t2)
              +E = G.bytes_eq(List.drop(&2, U32, Con{c, t2}, L2), [0])
              +N = G.all_nonzero(List.take(&2, U32, Con{c, t2}, L2))
              +hE = Arr.BP.and.l(E, Bool.and(U32.is_ne(b, 0), N), hok)
              +h2r = Arr.BP.and.r(E, Bool.and(U32.is_ne(b, 0), N), hok)
              +hne = Arr.BP.and.l(U32.is_ne(b, 0), N, h2r)
              +hN = Arr.BP.and.r(U32.is_ne(b, 0), N, h2r)
              +hok2 = Equal.trans(Bool, Bool.and(G.bytes_eq(List.drop(&2, U32, Con{c, t2}, Nat.sub(L2, 0n)), [0]), G.all_nonzero(List.take(&2, U32, Con{c, t2}, Nat.sub(L2, 0n)))), Bool.and(E, N), True{},
                Equal.cong(Nat, Bool, k => Bool.and(G.bytes_eq(List.drop(&2, U32, Con{c, t2}, k), [0]), G.all_nonzero(List.take(&2, U32, Con{c, t2}, k))), Nat.sub(L2, 0n), L2, Arr.AR.sub0(L2)),
                Equal.trans(Bool, Bool.and(E, N), Bool.and(True{}, N), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, N), E, True{}, hE), hN))
              Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, Con{b, Con{c, t2}}, R), flg, Rr.HCom{}, True{}), hk(List.append(&2, U32, Con{c, t2}, R), flg, Rr.HCom{}, True{}), hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))),
                Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(List.append(&2, U32, Con{c, t2}, R), flg, Rr.hs_if(v, Rr.HCom{}, Rr.hs_crc(flg)), Rr.hs_open(Rr.hs_if(v, Rr.HCom{}, Rr.hs_crc(flg)))), U32.is_ne(b, 0), True{}, hne),
                ZC(f2, flg, Con{c, t2}, R, hf, hok2))

def NF.c(c: Bool, +flg: U32, +nm: List<&2, U32>, +R: List<&2, U32>, +h: {G.zstr_ok.if(nm, c) == True{} : Bool}) -> {hk(List.append(&2, U32, nm, R), flg, Rr.hs_if(c, Rr.HName{}, Rr.hs_com(flg)), Rr.hs_open(Rr.hs_if(c, Rr.HName{}, Rr.hs_com(flg)))) == hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) : Rr.Hp & List<&2, U32>}:
  match c:
    case False{}:
      match nm:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          Nt.clash.ft({hk(List.append(&2, U32, Con{b, t}, R), flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) == hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) : Rr.Hp & List<&2, U32>}, h)
    case True{}:
      ZN(List.length(&2, U32, nm), flg, nm, R, LTS(List.length(&2, U32, nm)), h)

def CF.c(c: Bool, +flg: U32, +nm: List<&2, U32>, +R: List<&2, U32>, +h: {G.zstr_ok.if(nm, c) == True{} : Bool}) -> {hk(List.append(&2, U32, nm, R), flg, Rr.hs_if(c, Rr.HCom{}, Rr.hs_crc(flg)), Rr.hs_open(Rr.hs_if(c, Rr.HCom{}, Rr.hs_crc(flg)))) == hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) : Rr.Hp & List<&2, U32>}:
  match c:
    case False{}:
      match nm:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          Nt.clash.ft({hk(List.append(&2, U32, Con{b, t}, R), flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) == hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) : Rr.Hp & List<&2, U32>}, h)
    case True{}:
      ZC(List.length(&2, U32, nm), flg, nm, R, LTS(List.length(&2, U32, nm)), h)

# Exported: from FNAME's phase, FNAME (none when its flag is clear), then
# FCOMMENT's phase
def NF(+flg: U32, +nm: List<&2, U32>, +R: List<&2, U32>, +h: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}) -> {hk(List.append(&2, U32, nm, R), flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))) == hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) : Rr.Hp & List<&2, U32>}:
  Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, nm, R), flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))), hk(List.append(&2, U32, nm, R), flg, Rr.hs_if(G.flag(flg, 3n), Rr.HName{}, Rr.hs_com(flg)), Rr.hs_open(Rr.hs_if(G.flag(flg, 3n), Rr.HName{}, Rr.hs_com(flg)))), hk(R, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))),
    Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(List.append(&2, U32, nm, R), flg, Rr.hs_if(v, Rr.HName{}, Rr.hs_com(flg)), Rr.hs_open(Rr.hs_if(v, Rr.HName{}, Rr.hs_com(flg)))), U32.is_ne((flg .&. 8 : U32), 0), G.flag(flg, 3n), H1.FL3(flg)),
    NF.c(G.flag(flg, 3n), flg, nm, R, h))

# Exported: from FCOMMENT's phase, FCOMMENT (none when its flag is
# clear), then FHCRC's phase
def CF(+flg: U32, +cm: List<&2, U32>, +R: List<&2, U32>, +h: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}) -> {hk(List.append(&2, U32, cm, R), flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))) == hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) : Rr.Hp & List<&2, U32>}:
  Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, cm, R), flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))), hk(List.append(&2, U32, cm, R), flg, Rr.hs_if(G.flag(flg, 4n), Rr.HCom{}, Rr.hs_crc(flg)), Rr.hs_open(Rr.hs_if(G.flag(flg, 4n), Rr.HCom{}, Rr.hs_crc(flg)))), hk(R, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))),
    Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(List.append(&2, U32, cm, R), flg, Rr.hs_if(v, Rr.HCom{}, Rr.hs_crc(flg)), Rr.hs_open(Rr.hs_if(v, Rr.HCom{}, Rr.hs_crc(flg)))), U32.is_ne((flg .&. 16 : U32), 0), G.flag(flg, 4n), H1.FL4(flg)),
    CF.c(G.flag(flg, 4n), flg, cm, R, h))

# FHCRC
# -----

# the CRC16's two bytes read: HEnd
def HC2(+flg: U32, c16: List<&2, U32>, +R: List<&2, U32>, +hl: {Nat.is_eq(Pk.lenn(c16), 2n) == True{} : Bool}) -> {hk(List.append(&2, U32, c16, R), flg, Rr.HCrc{2}, True{}) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}:
  match c16:
    case Nil{}:
      Nt.clash.ft({hk(List.append(&2, U32, [], R), flg, Rr.HCrc{2}, True{}) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}, hl)
    case Con{+a, +t}:
      match t:
        case Nil{}:
          Nt.clash.ft({hk(List.append(&2, U32, [a], R), flg, Rr.HCrc{2}, True{}) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}, hl)
        case Con{+b, +t2}:
          match t2:
            case Nil{}:
              HK0(R, flg, Rr.HEnd{})
            case Con{+c, +t3}:
              Nt.clash.ft({hk(List.append(&2, U32, Con{a, Con{b, Con{c, t3}}}, R), flg, Rr.HCrc{2}, True{}) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}, hl)

def HF.c(c: Bool, +flg: U32, +hdr: List<&2, U32>, +c16: List<&2, U32>, +R: List<&2, U32>, +h: {G.hcrc_ok.if(hdr, c16, c) == True{} : Bool}) -> {hk(List.append(&2, U32, c16, R), flg, Rr.hs_if(c, Rr.HCrc{2}, Rr.HEnd{}), Rr.hs_open(Rr.hs_if(c, Rr.HCrc{2}, Rr.HEnd{}))) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}:
  match c:
    case False{}:
      match c16:
        case Nil{}:
          HK0(R, flg, Rr.HEnd{})
        case Con{+b, +t}:
          Nt.clash.ft({hk(List.append(&2, U32, Con{b, t}, R), flg, Rr.HEnd{}, False{}) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}, h)
    case True{}:
      +hl = Gc.C16L(c16, (G.crc32(hdr) .&. 65535 : U32), h)
      HC2(flg, c16, R, Equal.cong(Nat, Bool, v => Nat.is_eq(v, 2n), Pk.lenn(c16), 2n, hl))

# Exported: from FHCRC's phase, the CRC16 (none when FHCRC is clear):
# HEnd, R not read
def HF(+flg: U32, +hdr: List<&2, U32>, +c16: List<&2, U32>, +R: List<&2, U32>, +h: {G.hcrc_ok(flg, hdr, c16) == True{} : Bool}) -> {hk(List.append(&2, U32, c16, R), flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}:
  Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, c16, R), flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))), hk(List.append(&2, U32, c16, R), flg, Rr.hs_if(G.flag(flg, 1n), Rr.HCrc{2}, Rr.HEnd{}), Rr.hs_open(Rr.hs_if(G.flag(flg, 1n), Rr.HCrc{2}, Rr.HEnd{}))), (Rr.HEnd{}, R),
    Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(List.append(&2, U32, c16, R), flg, Rr.hs_if(v, Rr.HCrc{2}, Rr.HEnd{}), Rr.hs_open(Rr.hs_if(v, Rr.HCrc{2}, Rr.HEnd{}))), U32.is_ne((flg .&. 2 : U32), 0), G.flag(flg, 1n), H1.FL1(flg)),
    HF.c(G.flag(flg, 1n), flg, hdr, c16, R, h))

# The header
# ----------

# Exported: the scanner from a member's first byte (HFix{10}) reads its
# whole header, fixed bytes and optional fields, and stops right after it
def HDR(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +hdr: List<&2, U32>, +c16: List<&2, U32>, +R: List<&2, U32>,
    +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +h16: {G.hcrc_ok(flg, hdr, c16) == True{} : Bool})
    -> {hk(List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], List.append(&2, U32, ex, List.append(&2, U32, nm, List.append(&2, U32, cm, List.append(&2, U32, c16, R))))), flg, Rr.HFix{10}, True{}) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}:
  +R4 = List.append(&2, U32, c16, R)
  +R3 = List.append(&2, U32, cm, R4)
  +R2 = List.append(&2, U32, nm, R3)
  +R1 = List.append(&2, U32, ex, R2)
  Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], R1), flg, Rr.HFix{10}, True{}), hk(R1, flg, Rr.hs_xlen(flg), Rr.hs_open(Rr.hs_xlen(flg))), (Rr.HEnd{}, R),
    FX(flg, 31, 139, 8, flg, m0, m1, m2, m3, xfl, osb, R1),
    Equal.trans(Rr.Hp & List<&2, U32>, hk(R1, flg, Rr.hs_xlen(flg), Rr.hs_open(Rr.hs_xlen(flg))), hk(R2, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))), (Rr.HEnd{}, R),
      XF(flg, ex, R2, hx),
      Equal.trans(Rr.Hp & List<&2, U32>, hk(R2, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))), hk(R3, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))), (Rr.HEnd{}, R),
        NF(flg, nm, R3, hnm),
        Equal.trans(Rr.Hp & List<&2, U32>, hk(R3, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))), hk(R4, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))), (Rr.HEnd{}, R),
          CF(flg, cm, R4, hcm),
          HF(flg, hdr, c16, R, h16)))))

# Exported: from FHCRC's phase, FHCRC set, two CRC16 bytes c0 c1 (any
# values: law source_rejected's BadHcrc): HEnd, R not read
def HFB(+flg: U32, +c0: U32, +c1: U32, +R: List<&2, U32>, +hs: {G.flag(flg, 1n) == True{} : Bool}) -> {hk(List.append(&2, U32, [c0, c1], R), flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}:
  +e = Equal.trans(Bool, U32.is_ne((flg .&. 2 : U32), 0), G.flag(flg, 1n), True{}, H1.FL1(flg), hs)
  Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, [c0, c1], R), flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))), hk(List.append(&2, U32, [c0, c1], R), flg, Rr.hs_if(True{}, Rr.HCrc{2}, Rr.HEnd{}), Rr.hs_open(Rr.hs_if(True{}, Rr.HCrc{2}, Rr.HEnd{}))), (Rr.HEnd{}, R),
    Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => hk(List.append(&2, U32, [c0, c1], R), flg, Rr.hs_if(v, Rr.HCrc{2}, Rr.HEnd{}), Rr.hs_open(Rr.hs_if(v, Rr.HCrc{2}, Rr.HEnd{}))), U32.is_ne((flg .&. 2 : U32), 0), True{}, e),
    HC2(flg, [c0, c1], R, {==}))

# Exported: HDR for a header whose CRC16 is two bytes c0 c1 (HFB)
def HDRB(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c0: U32, +c1: U32, +R: List<&2, U32>,
    +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool})
    -> {hk(List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], List.append(&2, U32, ex, List.append(&2, U32, nm, List.append(&2, U32, cm, List.append(&2, U32, [c0, c1], R))))), flg, Rr.HFix{10}, True{}) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}:
  +R4 = List.append(&2, U32, [c0, c1], R)
  +R3 = List.append(&2, U32, cm, R4)
  +R2 = List.append(&2, U32, nm, R3)
  +R1 = List.append(&2, U32, ex, R2)
  Equal.trans(Rr.Hp & List<&2, U32>, hk(List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], R1), flg, Rr.HFix{10}, True{}), hk(R1, flg, Rr.hs_xlen(flg), Rr.hs_open(Rr.hs_xlen(flg))), (Rr.HEnd{}, R),
    FX(flg, 31, 139, 8, flg, m0, m1, m2, m3, xfl, osb, R1),
    Equal.trans(Rr.Hp & List<&2, U32>, hk(R1, flg, Rr.hs_xlen(flg), Rr.hs_open(Rr.hs_xlen(flg))), hk(R2, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))), (Rr.HEnd{}, R),
      XF(flg, ex, R2, hx),
      Equal.trans(Rr.Hp & List<&2, U32>, hk(R2, flg, Rr.hs_name(flg), Rr.hs_open(Rr.hs_name(flg))), hk(R3, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))), (Rr.HEnd{}, R),
        NF(flg, nm, R3, hnm),
        Equal.trans(Rr.Hp & List<&2, U32>, hk(R3, flg, Rr.hs_com(flg), Rr.hs_open(Rr.hs_com(flg))), hk(R4, flg, Rr.hs_crc(flg), Rr.hs_open(Rr.hs_crc(flg))), (Rr.HEnd{}, R),
          CF(flg, cm, R4, hcm),
          HFB(flg, c0, c1, R, hs)))))
