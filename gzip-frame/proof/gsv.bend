# The header scanner over the input window (reader.bend's hs_loop; laws
# source_complete / source_rejected; gralha-deflate's PROOF-PLAN.md,
# "Streaming"). hzq is hs_loop's model over the window's bytes from the
# reader's byte p (read as the packed array gives them, masked to a byte):
# where the scan stops and its phase. HSL: hs_loop over z packed at depth
# d (gch2's AZ) from p is hzq over z's bytes from p. Then, over lists:
# hkh (the phase after a byte list), gor (the scan goes on before each of
# its bytes), gof (the go flag after it); ZA (hzq over an append), ZA0 (a
# scan that goes on through the window: it stops at the window's end), ZW
# (a scan that reads the header's last bytes stops right after them), GORA
# / HKHA (gor and hkh over an append), GOF; HKG.g / HKG.h (from gss's hk:
# a fold that ends at R after X went on through X and ends in X's phase),
# with KLEN (hk's rest is no longer than its input), ONT, HKN.
import Base
import ../reader.bend as Rr
import ./gss.bend as Gs
import ./gch2.bend as H2
import ../../deflate/SPEC.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../deflate/proof/wfill.bend as Wf

# The model
# ---------

# the scan of bs (the window's bytes from p, masked to a byte as the array
# reads them) from the phase hp while go: where it stops and its phase
def hzq(bs: List<&2, U32>, +flg: U32, +hp: Rr.Hp, go: Bool, +p: U32) -> U32 & Rr.Hp:
  match bs:
    case Nil{}:
      (p, hp)
    case Con{+b, t}:
      match go:
        case True{}:
          +h2 = Rr.hs_byte(flg, hp, U32.and(b, 255))
          hzq(t, flg, h2, Rr.hs_open(h2), (p + 1 : U32))
        case False{}:
          (p, hp)

# hs_loop's state for a stop
def hzw(a: Array<U32>, r: U32 & Rr.Hp) -> Rr.Hz:
  (q, h) = r
  Rr.Hz{a, q, h, False{}}

# Exported: hs_loop over z packed at depth d, from p (z is pre then Y, p
# at pre's end, fuel for Y's bytes), is hzq over Y
def HSL(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +pre: List<&2, U32>, +Y: List<&2, U32>, +hz: {z == BL.app(pre, Y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hf: {Nat.is_lt(Pk.lenn(Y), 1n+fuel) == True{} : Bool}, +flg: U32, +h: Rr.Hp, o: Bool) -> {Rr.hs_loop(fuel, Rr.Hz{H2.AZ(d, z), p, h, Bool.and(U32.is_lt(p, n), o)}, n, flg) == hzw(H2.AZ(d, z), hzq(Y, flg, h, o, p)) : Rr.Hz}:
  match fuel:
    case 0n:
      match Y:
        case Nil{}:
          +eZ = Equal.trans(List<&2, U32>, z, BL.app(pre, []), pre, hz, Lk.app.nil(pre))
          +hnP = Equal.trans(Nat, U32.to_nat(n), Pk.lenn(z), Pk.lenn(pre), hn, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, pre, eZ))
          +hlt = Equal.trans(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), False{}, Arr.AR.u32.lt(p, n),
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(Pk.lenn(pre), U32.to_nat(n)), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, U32.to_nat(n)), U32.to_nat(p), Pk.lenn(pre), hp),
              Equal.trans(Bool, Nat.is_lt(Pk.lenn(pre), U32.to_nat(n)), Nat.is_lt(Pk.lenn(pre), Pk.lenn(pre)), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Pk.lenn(pre), v), U32.to_nat(n), Pk.lenn(pre), hnP),
                Nt.le.nlt(Pk.lenn(pre), Pk.lenn(pre), Nt.le.refl(Pk.lenn(pre))))))
          Equal.cong(Bool, Rr.Hz, v => Rr.Hz{H2.AZ(d, z), p, h, Bool.and(v, o)}, U32.is_lt(p, n), False{}, hlt)
        case Con{+b, +t}:
          Nt.lt0.no({Rr.hs_loop(0n, Rr.Hz{H2.AZ(d, z), p, h, Bool.and(U32.is_lt(p, n), o)}, n, flg) == hzw(H2.AZ(d, z), hzq(Con{b, t}, flg, h, o, p)) : Rr.Hz}, Pk.lenn(t), hf)
    case 1n+k:
      match Y:
        case Nil{}:
          +eZ = Equal.trans(List<&2, U32>, z, BL.app(pre, []), pre, hz, Lk.app.nil(pre))
          +hnP = Equal.trans(Nat, U32.to_nat(n), Pk.lenn(z), Pk.lenn(pre), hn, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, pre, eZ))
          +hlt = Equal.trans(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), False{}, Arr.AR.u32.lt(p, n),
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(Pk.lenn(pre), U32.to_nat(n)), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, U32.to_nat(n)), U32.to_nat(p), Pk.lenn(pre), hp),
              Equal.trans(Bool, Nat.is_lt(Pk.lenn(pre), U32.to_nat(n)), Nat.is_lt(Pk.lenn(pre), Pk.lenn(pre)), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Pk.lenn(pre), v), U32.to_nat(n), Pk.lenn(pre), hnP),
                Nt.le.nlt(Pk.lenn(pre), Pk.lenn(pre), Nt.le.refl(Pk.lenn(pre))))))
          Equal.cong(Bool, Rr.Hz, v => Rr.hs_loop(1n+k, Rr.Hz{H2.AZ(d, z), p, h, Bool.and(v, o)}, n, flg), U32.is_lt(p, n), False{}, hlt)
        case Con{+b, +t}:
          match o:
            case False{}:
              Equal.cong(Bool, Rr.Hz, v => Rr.hs_loop(1n+k, Rr.Hz{H2.AZ(d, z), p, h, v}, n, flg), Bool.and(U32.is_lt(p, n), False{}), False{}, Nt.andF(U32.is_lt(p, n)))
            case True{}:
              +J = Pk.lenn(pre)
              +hlt0 = H2.LTP(z, pre, b, t, hz)
              +hlt = Equal.trans(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), True{}, Arr.AR.u32.lt(p, n),
                Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(J, U32.to_nat(n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, U32.to_nat(n)), U32.to_nat(p), J, hp),
                  Equal.trans(Bool, Nat.is_lt(J, U32.to_nat(n)), Nat.is_lt(J, Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(J, v), U32.to_nat(n), Pk.lenn(z), hn), hlt0)))
              +e1 = Equal.cong(Bool, Rr.Hz, v => Rr.hs_loop(1n+k, Rr.Hz{H2.AZ(d, z), p, h, Bool.and(v, True{})}, n, flg), U32.is_lt(p, n), True{}, hlt)
              +er = H2.RD(d, hd, h2, z, hL, pre, Con{b, t}, hz, p, hp)
              +e2 = Equal.cong(Array<U32> & U32, Rr.Hz, r => Rr.hs_loop(k, Rr.hs_at(r, p, n, flg, h), n, flg), Words.byte_at(H2.AZ(d, z), p), (H2.AZ(d, z), U32.and(b, 255)), er)
              +P1 = BL.app(pre, [b])
              +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app([b], t)), BL.app(P1, t), hz, Equal.sym(List<&2, U32>, BL.app(P1, t), BL.app(pre, BL.app([b], t)), Lk.app.assoc(pre, [b], t)))
              +eP1 = Equal.trans(Nat, Pk.lenn(P1), Nat.add(J, 1n), 1n+J, Lk.lenn.app(pre, [b]), Nt.add.comm(J, 1n))
              +hJ1 = Nt.lt.st(J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), hlt0, H2.ZU(d, h2, z, hL))
              +hp1 = Nt.succ.gen(p, J, hp, hJ1)
              +hp1b = Equal.trans(Nat, U32.to_nat((p + 1 : U32)), 1n+J, Pk.lenn(P1), hp1, Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1))
              +hb2 = Rr.hs_byte(flg, h, U32.and(b, 255))
              Equal.trans(Rr.Hz, Rr.hs_loop(1n+k, Rr.Hz{H2.AZ(d, z), p, h, Bool.and(U32.is_lt(p, n), True{})}, n, flg), Rr.hs_loop(k, Rr.hs_at(Words.byte_at(H2.AZ(d, z), p), p, n, flg, h), n, flg), hzw(H2.AZ(d, z), hzq(t, flg, hb2, Rr.hs_open(hb2), (p + 1 : U32))),
                e1,
                Equal.trans(Rr.Hz, Rr.hs_loop(k, Rr.hs_at(Words.byte_at(H2.AZ(d, z), p), p, n, flg, h), n, flg), Rr.hs_loop(k, Rr.hs_at((H2.AZ(d, z), U32.and(b, 255)), p, n, flg, h), n, flg), hzw(H2.AZ(d, z), hzq(t, flg, hb2, Rr.hs_open(hb2), (p + 1 : U32))),
                  e2,
                  HSL(k, d, hd, h2, z, hL, n, hn, P1, t, hz1, (p + 1 : U32), hp1b, hf, flg, hb2, Rr.hs_open(hb2))))

# The scan over byte lists
# ------------------------

# the phase after the bytes bs from hp
def hkh(bs: List<&2, U32>, +flg: U32, +hp: Rr.Hp) -> Rr.Hp:
  match bs:
    case Nil{}:
      hp
    case Con{+b, t}:
      hkh(t, flg, Rr.hs_byte(flg, hp, b))

# whether the scan goes on before each byte of bs
def gor(bs: List<&2, U32>, +flg: U32, +hp: Rr.Hp, go: Bool) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, t}:
      +h2 = Rr.hs_byte(flg, hp, b)
      Bool.and(go, gor(t, flg, h2, Rr.hs_open(h2)))

# the go flag after bs
def gof(bs: List<&2, U32>, +flg: U32, +hp: Rr.Hp, go: Bool) -> Bool:
  match bs:
    case Nil{}:
      go
    case Con{+b, t}:
      +h2 = Rr.hs_byte(flg, hp, b)
      gof(t, flg, h2, Rr.hs_open(h2))

# a stopped scan reads nothing
def ZE(Z: List<&2, U32>, +flg: U32, +h: Rr.Hp, +q: U32) -> {hzq(Z, flg, h, False{}, q) == (q, h) : U32 & Rr.Hp}:
  match Z:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      {==}

def ANDA(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# Exported: the scan of Y, then Z, when it goes on through Y's bytes
def ZA(Y: List<&2, U32>, +Z: List<&2, U32>, +flg: U32, +h: Rr.Hp, +o: Bool, +p: U32, +hg: {gor(Y, flg, h, o) == True{} : Bool}, +hb: {Sp.is_bytes(Y) == True{} : Bool}) -> {hzq(BL.app(Y, Z), flg, h, o, p) == hzq(Z, flg, hkh(Y, flg, h), gof(Y, flg, h, o), Lk.posn(Y, p)) : U32 & Rr.Hp}:
  match Y:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +hb1 = Rr.hs_byte(flg, h, b)
      +G = gor(t, flg, hb1, Rr.hs_open(hb1))
      +ho = Arr.BP.and.l(o, G, hg)
      +hgt = Arr.BP.and.r(o, G, hg)
      +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(t), hb)
      +hbt = Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(t), hb)
      Equal.trans(U32 & Rr.Hp, hzq(Con{b, BL.app(t, Z)}, flg, h, o, p), hzq(Con{b, BL.app(t, Z)}, flg, h, True{}, p), hzq(Z, flg, hkh(t, flg, hb1), gof(t, flg, hb1, Rr.hs_open(hb1)), Lk.posn(t, (p + 1 : U32))),
        Equal.cong(Bool, U32 & Rr.Hp, v => hzq(Con{b, BL.app(t, Z)}, flg, h, v, p), o, True{}, ho),
        Equal.trans(U32 & Rr.Hp, hzq(BL.app(t, Z), flg, Rr.hs_byte(flg, h, U32.and(b, 255)), Rr.hs_open(Rr.hs_byte(flg, h, U32.and(b, 255))), (p + 1 : U32)), hzq(BL.app(t, Z), flg, hb1, Rr.hs_open(hb1), (p + 1 : U32)), hzq(Z, flg, hkh(t, flg, hb1), gof(t, flg, hb1, Rr.hs_open(hb1)), Lk.posn(t, (p + 1 : U32))),
          Equal.cong(U32, U32 & Rr.Hp, v => hzq(BL.app(t, Z), flg, Rr.hs_byte(flg, h, v), Rr.hs_open(Rr.hs_byte(flg, h, v)), (p + 1 : U32)), U32.and(b, 255), b, Nt.M255(b, hb0)),
          ZA(t, Z, flg, hb1, Rr.hs_open(hb1), (p + 1 : U32), hgt, hbt)))

# Exported: a scan that goes on through all of Y stops at Y's end
def ZA0(+Y: List<&2, U32>, +flg: U32, +h: Rr.Hp, +o: Bool, +p: U32, +hg: {gor(Y, flg, h, o) == True{} : Bool}, +hb: {Sp.is_bytes(Y) == True{} : Bool}) -> {hzq(Y, flg, h, o, p) == (Lk.posn(Y, p), hkh(Y, flg, h)) : U32 & Rr.Hp}:
  Equal.trans(U32 & Rr.Hp, hzq(Y, flg, h, o, p), hzq(BL.app(Y, []), flg, h, o, p), (Lk.posn(Y, p), hkh(Y, flg, h)),
    Equal.cong(List<&2, U32>, U32 & Rr.Hp, l => hzq(l, flg, h, o, p), Y, BL.app(Y, []), Equal.sym(List<&2, U32>, BL.app(Y, []), Y, Lk.app.nil(Y))),
    ZA(Y, [], flg, h, o, p, hg, hb))

# Exported: the go flag after bs is whether its phase is open
def GOF(bs: List<&2, U32>, +flg: U32, +h: Rr.Hp) -> {gof(bs, flg, h, Rr.hs_open(h)) == Rr.hs_open(hkh(bs, flg, h)) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      GOF(t, flg, Rr.hs_byte(flg, h, b))

# Exported: a scan from h that goes on through X and ends in HEnd stops
# right after X, whatever follows
def ZW(+X: List<&2, U32>, +R: List<&2, U32>, +flg: U32, +h: Rr.Hp, +p: U32, +hg: {gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}) -> {hzq(BL.app(X, R), flg, h, Rr.hs_open(h), p) == (Lk.posn(X, p), Rr.HEnd{}) : U32 & Rr.Hp}:
  +q = Lk.posn(X, p)
  Equal.trans(U32 & Rr.Hp, hzq(BL.app(X, R), flg, h, Rr.hs_open(h), p), hzq(R, flg, hkh(X, flg, h), gof(X, flg, h, Rr.hs_open(h)), q), (q, Rr.HEnd{}),
    ZA(X, R, flg, h, Rr.hs_open(h), p, hg, hb),
    Equal.trans(U32 & Rr.Hp, hzq(R, flg, hkh(X, flg, h), gof(X, flg, h, Rr.hs_open(h)), q), hzq(R, flg, hkh(X, flg, h), Rr.hs_open(hkh(X, flg, h)), q), (q, Rr.HEnd{}),
      Equal.cong(Bool, U32 & Rr.Hp, v => hzq(R, flg, hkh(X, flg, h), v, q), gof(X, flg, h, Rr.hs_open(h)), Rr.hs_open(hkh(X, flg, h)), GOF(X, flg, h)),
      Equal.trans(U32 & Rr.Hp, hzq(R, flg, hkh(X, flg, h), Rr.hs_open(hkh(X, flg, h)), q), hzq(R, flg, Rr.HEnd{}, False{}, q), (q, Rr.HEnd{}),
        Equal.cong(Rr.Hp, U32 & Rr.Hp, v => hzq(R, flg, v, Rr.hs_open(v), q), hkh(X, flg, h), Rr.HEnd{}, he),
        ZE(R, flg, Rr.HEnd{}, q))))

# Exported: gor over an append
def GORA(Y: List<&2, U32>, +W: List<&2, U32>, +flg: U32, +h: Rr.Hp, +o: Bool) -> {gor(BL.app(Y, W), flg, h, o) == Bool.and(gor(Y, flg, h, o), gor(W, flg, hkh(Y, flg, h), gof(Y, flg, h, o))) : Bool}:
  match Y:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +hb1 = Rr.hs_byte(flg, h, b)
      +o1 = Rr.hs_open(hb1)
      Equal.trans(Bool, Bool.and(o, gor(BL.app(t, W), flg, hb1, o1)), Bool.and(o, Bool.and(gor(t, flg, hb1, o1), gor(W, flg, hkh(t, flg, hb1), gof(t, flg, hb1, o1)))), Bool.and(Bool.and(o, gor(t, flg, hb1, o1)), gor(W, flg, hkh(t, flg, hb1), gof(t, flg, hb1, o1))),
        Equal.cong(Bool, Bool, v => Bool.and(o, v), gor(BL.app(t, W), flg, hb1, o1), Bool.and(gor(t, flg, hb1, o1), gor(W, flg, hkh(t, flg, hb1), gof(t, flg, hb1, o1))), GORA(t, W, flg, hb1, o1)),
        ANDA(o, gor(t, flg, hb1, o1), gor(W, flg, hkh(t, flg, hb1), gof(t, flg, hb1, o1))))

# Exported: hkh over an append
def HKHA(Y: List<&2, U32>, +W: List<&2, U32>, +flg: U32, +h: Rr.Hp) -> {hkh(BL.app(Y, W), flg, h) == hkh(W, flg, hkh(Y, flg, h)) : Rr.Hp}:
  match Y:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      HKHA(t, W, flg, Rr.hs_byte(flg, h, b))

# is_bytes over an append
def IBL(a: List<&2, U32>, +b: List<&2, U32>, +h: {Sp.is_bytes(BL.app(a, b)) == True{} : Bool}) -> {Sp.is_bytes(a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h0 = Arr.BP.and.l(U32.is_lt(x, 256), Sp.is_bytes(BL.app(t, b)), h)
      +ht = Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(BL.app(t, b)), h)
      Equal.trans(Bool, Bool.and(U32.is_lt(x, 256), Sp.is_bytes(t)), Bool.and(True{}, Sp.is_bytes(t)), True{},
        Equal.cong(Bool, Bool, v => Bool.and(v, Sp.is_bytes(t)), U32.is_lt(x, 256), True{}, h0), IBL(t, b, ht))

def IBR(a: List<&2, U32>, +b: List<&2, U32>, +h: {Sp.is_bytes(BL.app(a, b)) == True{} : Bool}) -> {Sp.is_bytes(b) == True{} : Bool}:
  match a:
    case Nil{}:
      h
    case Con{+x, +t}:
      IBR(t, b, Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(BL.app(t, b)), h))

# From gss's fold
# ---------------

def snd(r: Rr.Hp & List<&2, U32>) -> List<&2, U32>:
  (h, t) = r
  t

def fst(r: Rr.Hp & List<&2, U32>) -> Rr.Hp:
  (h, t) = r
  h

# Exported: the fold's rest is no longer than its input
def KLEN(bs: List<&2, U32>, +flg: U32, +h: Rr.Hp, go: Bool) -> {Nat.is_lt(Pk.lenn(bs), Pk.lenn(snd(Gs.hk(bs, flg, h, go)))) == False{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      match go:
        case True{}:
          +hb1 = Rr.hs_byte(flg, h, b)
          +L = Pk.lenn(snd(Gs.hk(t, flg, hb1, Rr.hs_open(hb1))))
          Nt.le.nlt(L, 1n+Pk.lenn(t), Nt.lt.succ(L, 1n+Pk.lenn(t), Nt.nlt.le(L, Pk.lenn(t), KLEN(t, flg, hb1, Rr.hs_open(hb1)))))
        case False{}:
          Nt.le.nlt(Pk.lenn(t), Pk.lenn(t), Nt.le.refl(Pk.lenn(t)))

# a fold over x then W that ends at R, no longer than W, went on at x
def ONT(o: Bool, +x: U32, +W: List<&2, U32>, +R: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hk: {Gs.hk(Con{x, W}, flg, h, o) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}, +hl: {Nat.is_lt(Pk.lenn(W), Pk.lenn(R)) == False{} : Bool}) -> {o == True{} : Bool}:
  match o:
    case True{}:
      {==}
    case False{}:
      +eR = Equal.cong(Rr.Hp & List<&2, U32>, List<&2, U32>, r => snd(r), (h, Con{x, W}), (Rr.HEnd{}, R), hk)
      +eL = Equal.sym(Nat, 1n+Pk.lenn(W), Pk.lenn(R), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Con{x, W}, R, eR))
      +hT = Equal.trans(Bool, Nat.is_lt(Pk.lenn(W), Pk.lenn(R)), Nat.is_lt(Pk.lenn(W), 1n+Pk.lenn(W)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Pk.lenn(W), v), Pk.lenn(R), 1n+Pk.lenn(W), eL), Nt.lt.self(Pk.lenn(W)))
      Nt.clash.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Pk.lenn(W), Pk.lenn(R)), True{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(W), Pk.lenn(R)), False{}, hl), hT))

# |t| + |R| is not below |R|
def NLA(+t: List<&2, U32>, +R: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(BL.app(t, R)), Pk.lenn(R)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(BL.app(t, R)), Pk.lenn(R)), Nat.is_lt(Nat.add(Pk.lenn(t), Pk.lenn(R)), Pk.lenn(R)), False{},
    Equal.cong(Nat, Bool, v => Nat.is_lt(v, Pk.lenn(R)), Pk.lenn(BL.app(t, R)), Nat.add(Pk.lenn(t), Pk.lenn(R)), Lk.lenn.app(t, R)),
    Nt.le.nlt(Pk.lenn(R), Nat.add(Pk.lenn(t), Pk.lenn(R)), Nt.le.addl(Pk.lenn(t), Pk.lenn(R))))

# the fold going on over R and ending at R: R is empty, h is HEnd
def HKN.t(R: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hk: {Gs.hk(R, flg, h, True{}) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}) -> {h == Rr.HEnd{} : Rr.Hp}:
  match R:
    case Nil{}:
      Equal.cong(Rr.Hp & List<&2, U32>, Rr.Hp, r => fst(r), (h, []), (Rr.HEnd{}, []), hk)
    case Con{+r, +t}:
      +hb1 = Rr.hs_byte(flg, h, r)
      +eR = Equal.cong(Rr.Hp & List<&2, U32>, List<&2, U32>, x => snd(x), Gs.hk(t, flg, hb1, Rr.hs_open(hb1)), (Rr.HEnd{}, Con{r, t}), hk)
      +hK = KLEN(t, flg, hb1, Rr.hs_open(hb1))
      +hF = Equal.trans(Bool, Nat.is_lt(Pk.lenn(t), 1n+Pk.lenn(t)), Nat.is_lt(Pk.lenn(t), Pk.lenn(snd(Gs.hk(t, flg, hb1, Rr.hs_open(hb1))))), False{},
        Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(t), Pk.lenn(l)), Con{r, t}, snd(Gs.hk(t, flg, hb1, Rr.hs_open(hb1))), Equal.sym(List<&2, U32>, snd(Gs.hk(t, flg, hb1, Rr.hs_open(hb1))), Con{r, t}, eR)), hK)
      Nt.clash.ft({h == Rr.HEnd{} : Rr.Hp}, Equal.trans(Bool, False{}, Nat.is_lt(Pk.lenn(t), 1n+Pk.lenn(t)), True{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(t), 1n+Pk.lenn(t)), False{}, hF), Nt.lt.self(Pk.lenn(t))))

def HKN(o: Bool, +R: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hk: {Gs.hk(R, flg, h, o) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}) -> {h == Rr.HEnd{} : Rr.Hp}:
  match o:
    case False{}:
      Equal.cong(Rr.Hp & List<&2, U32>, Rr.Hp, r => fst(r), (h, R), (Rr.HEnd{}, R), Equal.trans(Rr.Hp & List<&2, U32>, (h, R), Gs.hk(R, flg, h, False{}), (Rr.HEnd{}, R), Equal.sym(Rr.Hp & List<&2, U32>, Gs.hk(R, flg, h, False{}), (h, R), Gs.HK0(R, flg, h)), hk))
    case True{}:
      HKN.t(R, flg, h, hk)

# Exported: a fold over X then R that ends at R in HEnd went on before
# each of X's bytes ...
def HKG.g(X: List<&2, U32>, +R: List<&2, U32>, +flg: U32, +h: Rr.Hp, +o: Bool, +hk: {Gs.hk(BL.app(X, R), flg, h, o) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}) -> {gor(X, flg, h, o) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hb1 = Rr.hs_byte(flg, h, x)
      +ho = ONT(o, x, BL.app(t, R), R, flg, h, hk, NLA(t, R))
      +hk1 = Equal.trans(Rr.Hp & List<&2, U32>, Gs.hk(Con{x, BL.app(t, R)}, flg, h, True{}), Gs.hk(Con{x, BL.app(t, R)}, flg, h, o), (Rr.HEnd{}, R),
        Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => Gs.hk(Con{x, BL.app(t, R)}, flg, h, v), True{}, o, Equal.sym(Bool, o, True{}, ho)), hk)
      Equal.trans(Bool, Bool.and(o, gor(t, flg, hb1, Rr.hs_open(hb1))), Bool.and(True{}, gor(t, flg, hb1, Rr.hs_open(hb1))), True{},
        Equal.cong(Bool, Bool, v => Bool.and(v, gor(t, flg, hb1, Rr.hs_open(hb1))), o, True{}, ho),
        HKG.g(t, R, flg, hb1, Rr.hs_open(hb1), hk1))

# ... and ends in HEnd after X
def HKG.h(X: List<&2, U32>, +R: List<&2, U32>, +flg: U32, +h: Rr.Hp, +o: Bool, +hk: {Gs.hk(BL.app(X, R), flg, h, o) == (Rr.HEnd{}, R) : Rr.Hp & List<&2, U32>}) -> {hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}:
  match X:
    case Nil{}:
      HKN(o, R, flg, h, hk)
    case Con{+x, +t}:
      +hb1 = Rr.hs_byte(flg, h, x)
      +ho = ONT(o, x, BL.app(t, R), R, flg, h, hk, NLA(t, R))
      +hk1 = Equal.trans(Rr.Hp & List<&2, U32>, Gs.hk(Con{x, BL.app(t, R)}, flg, h, True{}), Gs.hk(Con{x, BL.app(t, R)}, flg, h, o), (Rr.HEnd{}, R),
        Equal.cong(Bool, Rr.Hp & List<&2, U32>, v => Gs.hk(Con{x, BL.app(t, R)}, flg, h, v), True{}, o, Equal.sym(Bool, o, True{}, ho)), hk)
      HKG.h(t, R, flg, hb1, Rr.hs_open(hb1), hk1)

# st_scan over the window
# ----------------------

def SUB0(+b: Nat) -> {Nat.sub(b, 0n) == b : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def SUBADD(h: Nat, +b: Nat) -> {Nat.sub(Nat.add(h, b), h) == b : Nat}:
  match h:
    case 0n:
      SUB0(b)
    case 1n+(+p):
      SUBADD(p, b)

# Exported: st_scan with the reader at p, after W, in the window zw = W ++
# Y packed at depth d: the scan of Y (HSL, with fuel |Y|)
def SC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +W: List<&2, U32>, +Y: List<&2, U32>, +hz: {zw == BL.app(W, Y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, -out: Array<U32>, +pos: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, zw), p, n, out, pos), flg, h, crc, cnt, total, eof) == Rr.sc_end(hzw(H2.AZ(d, zw), hzq(Y, flg, h, Rr.hs_open(h), p)), out, p, h, crc, cnt, pos, n, flg, total, eof) : Rr.Rd}:
  +LW = Pk.lenn(W)
  +LY = Pk.lenn(Y)
  +eL = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app(W, Y)), Nat.add(LW, LY), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), zw, BL.app(W, Y), hz), Lk.lenn.app(W, Y))
  +hge = Wf.RWL(Pk.lenn(zw), Nat.add(LW, LY), LW, False{}, eL, Nt.le.nlt(LW, Nat.add(LW, LY), Nt.le.addr(LW, LY)))
  +eS = Equal.trans(Nat, U32.to_nat((n - p : U32)), Nat.sub(Pk.lenn(zw), LW), LY, Wf.USUB(n, p, Pk.lenn(zw), LW, hn, hp, hge),
    Equal.trans(Nat, Nat.sub(Pk.lenn(zw), LW), Nat.sub(Nat.add(LW, LY), LW), LY, Equal.cong(Nat, Nat, v => Nat.sub(v, LW), Pk.lenn(zw), Nat.add(LW, LY), eL), SUBADD(LW, LY)))
  +hf = Nt.le.rwb(LY, LY, U32.to_nat((n - p : U32)), Equal.sym(Nat, U32.to_nat((n - p : U32)), LY, eS), Nt.le.refl(LY))
  Equal.cong(Rr.Hz, Rr.Rd, s => Rr.sc_end(s, out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.hs_loop(U32.to_nat((n - p : U32)), Rr.Hz{H2.AZ(d, zw), p, h, Bool.and(U32.is_lt(p, n), Rr.hs_open(h))}, n, flg), hzw(H2.AZ(d, zw), hzq(Y, flg, h, Rr.hs_open(h), p)),
    HSL(U32.to_nat((n - p : U32)), d, hd, h2, zw, hL, n, hn, W, Y, hz, p, hp, hf, flg, h, Rr.hs_open(h)))

# Exported: the rest X of a header (from the phase h: the scan goes on
# through X and ends in HEnd) whole in the window after W, then anything:
# the scan ends at X's end in HEnd (sc_end there: the header's CRC16
# checked by sc_hc, then the deflate data or more input)
def SC.w(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +W: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +hz: {zw == BL.app(W, BL.app(X, R)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, -out: Array<U32>, +pos: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +hg: {gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, zw), p, n, out, pos), flg, h, crc, cnt, total, eof) == Rr.sc_end(hzw(H2.AZ(d, zw), (Lk.posn(X, p), Rr.HEnd{})), out, p, h, crc, cnt, pos, n, flg, total, eof) : Rr.Rd}:
  Equal.trans(Rr.Rd, Rr.st_scan(Rr.at_byte(H2.AZ(d, zw), p, n, out, pos), flg, h, crc, cnt, total, eof), Rr.sc_end(hzw(H2.AZ(d, zw), hzq(BL.app(X, R), flg, h, Rr.hs_open(h), p)), out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.sc_end(hzw(H2.AZ(d, zw), (Lk.posn(X, p), Rr.HEnd{})), out, p, h, crc, cnt, pos, n, flg, total, eof),
    SC(d, hd, h2, zw, hL, n, hn, W, BL.app(X, R), hz, p, hp, out, pos, flg, h, crc, cnt, total, eof),
    Equal.cong(U32 & Rr.Hp, Rr.Rd, r => Rr.sc_end(hzw(H2.AZ(d, zw), r), out, p, h, crc, cnt, pos, n, flg, total, eof), hzq(BL.app(X, R), flg, h, Rr.hs_open(h), p), (Lk.posn(X, p), Rr.HEnd{}), ZW(X, R, flg, h, p, hg, hb, he)))

# Exported: the window ends inside the header: the scan goes on through
# Y, the window's bytes after W, and stops at the window's end in Y's
# phase (sc_end there: while that is open, more input, the phase, CRC and
# CRC16 check kept)
def SC.c(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +W: List<&2, U32>, +Y: List<&2, U32>, +hz: {zw == BL.app(W, Y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, -out: Array<U32>, +pos: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +hg: {gor(Y, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(Y) == True{} : Bool}) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, zw), p, n, out, pos), flg, h, crc, cnt, total, eof) == Rr.sc_end(hzw(H2.AZ(d, zw), (Lk.posn(Y, p), hkh(Y, flg, h))), out, p, h, crc, cnt, pos, n, flg, total, eof) : Rr.Rd}:
  Equal.trans(Rr.Rd, Rr.st_scan(Rr.at_byte(H2.AZ(d, zw), p, n, out, pos), flg, h, crc, cnt, total, eof), Rr.sc_end(hzw(H2.AZ(d, zw), hzq(Y, flg, h, Rr.hs_open(h), p)), out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.sc_end(hzw(H2.AZ(d, zw), (Lk.posn(Y, p), hkh(Y, flg, h))), out, p, h, crc, cnt, pos, n, flg, total, eof),
    SC(d, hd, h2, zw, hL, n, hn, W, Y, hz, p, hp, out, pos, flg, h, crc, cnt, total, eof),
    Equal.cong(U32 & Rr.Hp, Rr.Rd, r => Rr.sc_end(hzw(H2.AZ(d, zw), r), out, p, h, crc, cnt, pos, n, flg, total, eof), hzq(Y, flg, h, Rr.hs_open(h), p), (Lk.posn(Y, p), hkh(Y, flg, h)), ZA0(Y, flg, h, Rr.hs_open(h), p, hg, hb)))

# A header cut by the window: what the scan keeps
# -----------------------------------------------

# Exported: the rest Y ++ X2 of a header, cut after Y: the scan goes on
# through Y ...
def CK.g(+Y: List<&2, U32>, +X2: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hg: {gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)) == True{} : Bool}) -> {gor(Y, flg, h, Rr.hs_open(h)) == True{} : Bool}:
  Arr.BP.and.l(gor(Y, flg, h, Rr.hs_open(h)), gor(X2, flg, hkh(Y, flg, h), gof(Y, flg, h, Rr.hs_open(h))),
    Equal.trans(Bool, Bool.and(gor(Y, flg, h, Rr.hs_open(h)), gor(X2, flg, hkh(Y, flg, h), gof(Y, flg, h, Rr.hs_open(h)))), gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)), True{},
      Equal.sym(Bool, gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)), Bool.and(gor(Y, flg, h, Rr.hs_open(h)), gor(X2, flg, hkh(Y, flg, h), gof(Y, flg, h, Rr.hs_open(h)))), GORA(Y, X2, flg, h, Rr.hs_open(h))), hg))

# ... and on through X2 from Y's phase ...
def CK.r(+Y: List<&2, U32>, +X2: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hg: {gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)) == True{} : Bool}) -> {gor(X2, flg, hkh(Y, flg, h), Rr.hs_open(hkh(Y, flg, h))) == True{} : Bool}:
  +h1 = hkh(Y, flg, h)
  +g1 = gof(Y, flg, h, Rr.hs_open(h))
  +e = Arr.BP.and.r(gor(Y, flg, h, Rr.hs_open(h)), gor(X2, flg, h1, g1),
    Equal.trans(Bool, Bool.and(gor(Y, flg, h, Rr.hs_open(h)), gor(X2, flg, h1, g1)), gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)), True{},
      Equal.sym(Bool, gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)), Bool.and(gor(Y, flg, h, Rr.hs_open(h)), gor(X2, flg, h1, g1)), GORA(Y, X2, flg, h, Rr.hs_open(h))), hg))
  Equal.trans(Bool, gor(X2, flg, h1, Rr.hs_open(h1)), gor(X2, flg, h1, g1), True{},
    Equal.cong(Bool, Bool, v => gor(X2, flg, h1, v), Rr.hs_open(h1), g1, Equal.sym(Bool, g1, Rr.hs_open(h1), GOF(Y, flg, h))), e)

# ... so Y's phase is open (X2 has a byte to read) ...
def CK.o(+Y: List<&2, U32>, +x: U32, +X3: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hg: {gor(BL.app(Y, Con{x, X3}), flg, h, Rr.hs_open(h)) == True{} : Bool}) -> {Rr.hs_open(hkh(Y, flg, h)) == True{} : Bool}:
  +h1 = hkh(Y, flg, h)
  +hb1 = Rr.hs_byte(flg, h1, x)
  Arr.BP.and.l(Rr.hs_open(h1), gor(X3, flg, hb1, Rr.hs_open(hb1)), CK.r(Y, Con{x, X3}, flg, h, hg))

# ... and X2 ends the header
def CK.h(+Y: List<&2, U32>, +X2: List<&2, U32>, +flg: U32, +h: Rr.Hp, +he: {hkh(BL.app(Y, X2), flg, h) == Rr.HEnd{} : Rr.Hp}) -> {hkh(X2, flg, hkh(Y, flg, h)) == Rr.HEnd{} : Rr.Hp}:
  Equal.trans(Rr.Hp, hkh(X2, flg, hkh(Y, flg, h)), hkh(BL.app(Y, X2), flg, h), Rr.HEnd{}, Equal.sym(Rr.Hp, hkh(BL.app(Y, X2), flg, h), hkh(X2, flg, hkh(Y, flg, h)), HKHA(Y, X2, flg, h)), he)
