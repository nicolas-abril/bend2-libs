# gzip's header walk (law complete, PROOF-PLAN.md in gralha-deflate, "gzip
# against SPEC.bend"): over z packed at depth d with 8 bytes of room, the
# decoder's gz_body reads FLG (byte 3) and skips each optional field
# SPEC.bend's Member allows: FEXTRA by its XLEN (SE), FNAME and FCOMMENT
# up to and past their 0, byte by byte (SN, SKL), FHCRC's two bytes (SK).
# GB: the deflate data starts right after the header and its CRC16. Each
# step ends at a position q of known value (RS).
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../head.bend as Gzh
import ./gch1.bend as H1
import ./gzt.bend as Gt
import ../../deflate/proof/outword.bend as Ow
import ../../deflate/proof/cr8.bend as Cr8
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/bytes.bend as By
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# z packed at depth d
def AZ(+d: Nat, +z: List<&2, U32>) -> Array<U32>:
  Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, [])))

# a read r of a that ends at a position q whose value is J
def RS(-a: Array<U32>, -r: Array<U32> & U32, +J: Nat) -> Data:
  Sigma<&2, &2, U32, q => Sigma<&2, &2, {r == (a, q) : Array<U32> & U32}, _ => {U32.to_nat(q) == J : Nat}>>

def lenL(+xs: List<&2, U32>) -> {List.length(&2, U32, xs) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, t), Pk.lenn(t), lenL(t))

# Bounds
# ------

# a prefix of z is no longer than z
def LEZ(+z: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +hz: {z == BL.app(a, b) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(a), 1n+Pk.lenn(z)) == True{} : Bool}:
  +e = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(a, b)), Nat.add(Pk.lenn(a), Pk.lenn(b)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(a, b), hz), Lk.lenn.app(a, b))
  Nt.le.rwb(Pk.lenn(a), Nat.add(Pk.lenn(a), Pk.lenn(b)), Pk.lenn(z), Equal.sym(Nat, Pk.lenn(z), Nat.add(Pk.lenn(a), Pk.lenn(b)), e), Nt.le.addr(Pk.lenn(a), Pk.lenn(b)))

# a prefix followed by a byte is shorter than z
def LTP(+z: List<&2, U32>, +a: List<&2, U32>, +b: U32, +y: List<&2, U32>, +hz: {z == BL.app(a, Con{b, y}) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(a), Pk.lenn(z)) == True{} : Bool}:
  +e = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(a, Con{b, y})), Nat.add(Pk.lenn(a), 1n+Pk.lenn(y)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(a, Con{b, y}), hz), Lk.lenn.app(a, Con{b, y}))
  Nt.lt.sub2(Pk.lenn(a), Pk.lenn(z), Nat.add(Pk.lenn(a), 1n+Pk.lenn(y)), e,
    Nt.lt.sub2(Pk.lenn(a), Nat.add(Pk.lenn(a), 1n+Pk.lenn(y)), 1n+Nat.add(Pk.lenn(a), Pk.lenn(y)), Arr.C4.Nat.add_succ(Pk.lenn(a), Pk.lenn(y)), Nt.le.addr(Pk.lenn(a), Pk.lenn(y))))

# a prefix of z and 8 more fit
def PB8(+d: Nat, +z: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +hz: {z == BL.app(a, b) : List<&2, U32>}, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(a), 8n), Lk.Bd(d)) == True{} : Bool}:
  Nt.ltB(Nat.add(Pk.lenn(a), 8n), Nat.add(Pk.lenn(z), 8n), Lk.Bd(d), Nt.add.le.l(Pk.lenn(a), Pk.lenn(z), 8n, LEZ(z, a, b, hz)), hL)

# ... so the prefix fits
def PL(+d: Nat, +z: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +hz: {z == BL.app(a, b) : List<&2, U32>}, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(a), Lk.Bd(d)) == True{} : Bool}:
  Arr.V.Lt.mono(Pk.lenn(a), 8n, Lk.Bd(d), PB8(d, z, a, b, hz, hL))

# ... and the prefix and k < 8 more are a U32
def PU(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +hz: {z == BL.app(a, b) : List<&2, U32>}, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, 8n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(a), k), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(Pk.lenn(a), k), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n),
    Arr.BP.lt.trans(Nat.add(Pk.lenn(a), k), Nat.add(Pk.lenn(a), 8n), Lk.Bd(d), Nt.lt.addl(Pk.lenn(a), k, 8n, hk), PB8(d, z, a, b, hz, hL)),
    Lk.Bd.lt(d, h2))

# z's length is a U32
def ZU(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(z), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(Pk.lenn(z), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), Arr.V.Lt.mono(Pk.lenn(z), 8n, Lk.Bd(d), hL), Lk.Bd.lt(d, h2))

# Reading
# -------

# the packed z at k past a prefix pre is byte k of what follows pre
def SPK(+z: List<&2, U32>, +pre: List<&2, U32>, +zs: List<&2, U32>, +hz: {z == BL.app(pre, zs) : List<&2, U32>}, +k: Nat) -> {Pk.Sp(Lk.rev_onto(z, []), Nat.add(k, Pk.lenn(pre))) == Lk.at(zs, k) : U32}:
  Equal.trans(U32, Pk.Sp(Lk.rev_onto(z, []), Nat.add(k, Pk.lenn(pre))), Pk.Sp(Lk.rev_onto(BL.app(pre, zs), []), Nat.add(Pk.lenn(pre), k)), Lk.at(zs, k),
    Equal.trans(U32, Pk.Sp(Lk.rev_onto(z, []), Nat.add(k, Pk.lenn(pre))), Pk.Sp(Lk.rev_onto(BL.app(pre, zs), []), Nat.add(k, Pk.lenn(pre))), Pk.Sp(Lk.rev_onto(BL.app(pre, zs), []), Nat.add(Pk.lenn(pre), k)),
      Equal.cong(List<&2, U32>, U32, l => Pk.Sp(Lk.rev_onto(l, []), Nat.add(k, Pk.lenn(pre))), z, BL.app(pre, zs), hz),
      Equal.cong(Nat, U32, j => Pk.Sp(Lk.rev_onto(BL.app(pre, zs), []), j), Nat.add(k, Pk.lenn(pre)), Nat.add(Pk.lenn(pre), k), Nt.add.comm(k, Pk.lenn(pre)))),
    Lk.SPX(pre, zs, k))

# z reversed fits
def RL(+d: Nat, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.rw(Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.Bd(d), Lk.ro.len0(z), Arr.V.Lt.mono(Pk.lenn(z), 8n, Lk.Bd(d), hL))

# the byte at a position p past pre
def RD(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +zs: List<&2, U32>, +hz: {z == BL.app(pre, zs) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}) -> {Words.byte_at(AZ(d, z), p) == (AZ(d, z), Lk.at(zs, 0n)) : Array<U32> & U32}:
  +rs = Lk.rev_onto(z, [])
  +J = Pk.lenn(pre)
  +hJ = PL(d, z, pre, zs, hz, hL)
  Equal.trans(Array<U32> & U32, Words.byte_at(AZ(d, z), p), (AZ(d, z), Pk.M.byte(d, Pk.packr(d, rs), J)), (AZ(d, z), Lk.at(zs, 0n)),
    Lk.bt(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), p, J, hp, hJ),
    Equal.cong(U32, Array<U32> & U32, v => (AZ(d, z), v), Pk.M.byte(d, Pk.packr(d, rs), J), Lk.at(zs, 0n),
      Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, rs), J), Pk.Sp(rs, J), Lk.at(zs, 0n), Pk.Read(d, rs, J, Pk.q4.lt(J, Arr.AR.P2(d), hJ), RL(d, z, hL)), SPK(z, pre, zs, hz, 0n))))

# the le32 at a position p past pre
def LE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +zs: List<&2, U32>, +hz: {z == BL.app(pre, zs) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}) -> {Words.le32_at(AZ(d, z), p) == (AZ(d, z), By.b4(By.byte0(Lk.at(zs, 0n)), By.byte0(Lk.at(zs, 1n)), By.byte0(Lk.at(zs, 2n)), By.byte0(Lk.at(zs, 3n)))) : Array<U32> & U32}:
  +rs = Lk.rev_onto(z, [])
  +J = Pk.lenn(pre)
  +hb = Nt.lt.rw(Nat.add(4n, J), Nat.add(J, 4n), Lk.Bd(d), Nt.add.comm(4n, J), Arr.BP.lt.trans(Nat.add(J, 4n), Nat.add(J, 8n), Lk.Bd(d), Nt.lt.addl(J, 4n, 8n, {==}), PB8(d, z, pre, zs, hz, hL)))
  Equal.trans(Array<U32> & U32, Words.le32_at(AZ(d, z), p), (AZ(d, z), By.b4(By.byte0(Pk.Sp(rs, J)), By.byte0(Pk.Sp(rs, 1n+J)), By.byte0(Pk.Sp(rs, 2n+J)), By.byte0(Pk.Sp(rs, 3n+J)))), (AZ(d, z), By.b4(By.byte0(Lk.at(zs, 0n)), By.byte0(Lk.at(zs, 1n)), By.byte0(Lk.at(zs, 2n)), By.byte0(Lk.at(zs, 3n)))),
    Ow.le.ok(d, hd, h2, rs, p, J, hp, RL(d, z, hL), hb),
    Equal.cong(U32, Array<U32> & U32, v => (AZ(d, z), v), By.b4(By.byte0(Pk.Sp(rs, J)), By.byte0(Pk.Sp(rs, 1n+J)), By.byte0(Pk.Sp(rs, 2n+J)), By.byte0(Pk.Sp(rs, 3n+J))), By.b4(By.byte0(Lk.at(zs, 0n)), By.byte0(Lk.at(zs, 1n)), By.byte0(Lk.at(zs, 2n)), By.byte0(Lk.at(zs, 3n))),
      Gt.b4c(By.byte0(Pk.Sp(rs, J)), By.byte0(Pk.Sp(rs, 1n+J)), By.byte0(Pk.Sp(rs, 2n+J)), By.byte0(Pk.Sp(rs, 3n+J)), By.byte0(Lk.at(zs, 0n)), By.byte0(Lk.at(zs, 1n)), By.byte0(Lk.at(zs, 2n)), By.byte0(Lk.at(zs, 3n)),
        Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, J), Lk.at(zs, 0n), SPK(z, pre, zs, hz, 0n)),
        Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, 1n+J), Lk.at(zs, 1n), SPK(z, pre, zs, hz, 1n)),
        Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, 2n+J), Lk.at(zs, 2n), SPK(z, pre, zs, hz, 2n)),
        Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, 3n+J), Lk.at(zs, 3n), SPK(z, pre, zs, hz, 3n)))))

# p advanced past xs is pre's and xs's length
def PO(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hb: {Nat.is_lt(Pk.lenn(BL.app(pre, xs)), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(Lk.posn(xs, p)) == Pk.lenn(BL.app(pre, xs)) : Nat}:
  +R = Lk.rev_onto(pre, [])
  +ERO = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(xs, R)), Pk.lenn(Lk.rev_onto(BL.app(pre, xs), [])), Pk.lenn(BL.app(pre, xs)),
    Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.rev_onto(xs, R), Lk.rev_onto(BL.app(pre, xs), []), Equal.sym(List<&2, U32>, Lk.rev_onto(BL.app(pre, xs), []), Lk.rev_onto(xs, R), Lk.ro.app(pre, xs, []))),
    Lk.ro.len0(BL.app(pre, xs)))
  +hP = Equal.trans(Nat, U32.to_nat(p), Pk.lenn(pre), Pk.lenn(R), hp, Equal.sym(Nat, Pk.lenn(R), Pk.lenn(pre), Lk.ro.len0(pre)))
  Equal.trans(Nat, U32.to_nat(Lk.posn(xs, p)), Pk.lenn(Lk.rev_onto(xs, R)), Pk.lenn(BL.app(pre, xs)), Lk.posn.ok(d, h2, xs, R, p, hP, Nt.lt.rw(Pk.lenn(Lk.rev_onto(xs, R)), Pk.lenn(BL.app(pre, xs)), Lk.Bd(d), ERO, hb)), ERO)

# FEXTRA
# ------

def SE.x(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +x0: U32, +x1: U32, +data: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(Con{x0, Con{x1, data}}, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hx: {Nat.is_eq(List.length(&2, U32, data), U32.to_nat((x0 + 256 * x1 : U32))) == True{} : Bool}, +hb: {Sp.is_bytes(Con{x0, Con{x1, data}}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_extra((AZ(d, z), p), True{}), Nat.add(Pk.lenn(pre), 2n+Pk.lenn(data))):
  +zs = BL.app(Con{x0, Con{x1, data}}, post)
  +J = Pk.lenn(pre)
  +W = By.b4(By.byte0(U32.and(x0, 255)), By.byte0(U32.and(x1, 255)), By.byte0(Lk.at(zs, 2n)), By.byte0(Lk.at(zs, 3n)))
  +X = (x0 + 256 * x1 : U32)
  +h0 = Arr.BP.and.l(U32.is_lt(x0, 256), Sp.is_bytes(Con{x1, data}), hb)
  +h1 = Arr.BP.and.l(U32.is_lt(x1, 256), Sp.is_bytes(data), Arr.BP.and.r(U32.is_lt(x0, 256), Sp.is_bytes(Con{x1, data}), hb))
  +eW = Equal.trans(U32, U32.and(W, 65535), (U32.and(x0, 255) + 256 * U32.and(x1, 255) : U32), X, H1.XL(U32.and(x0, 255), U32.and(x1, 255), Lk.at(zs, 2n), Lk.at(zs, 3n), Cr8.mask.lt(x0), Cr8.mask.lt(x1)),
    Equal.trans(U32, (U32.and(x0, 255) + 256 * U32.and(x1, 255) : U32), (x0 + 256 * U32.and(x1, 255) : U32), X,
      Equal.cong(U32, U32, v => (v + 256 * U32.and(x1, 255) : U32), U32.and(x0, 255), x0, Nt.M255(x0, h0)),
      Equal.cong(U32, U32, v => (x0 + 256 * v : U32), U32.and(x1, 255), x1, Nt.M255(x1, h1))))
  +eL = Equal.trans(Nat, U32.to_nat(X), List.length(&2, U32, data), Pk.lenn(data), Equal.sym(Nat, List.length(&2, U32, data), U32.to_nat(X), Pk.eq.true(List.length(&2, U32, data), U32.to_nat(X), hx)), lenL(data))
  +hb2 = Nt.lt.rw(Nat.add(U32.to_nat(p), U32.to_nat(2)), Nat.add(J, 2n), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, w => Nat.add(w, 2n), U32.to_nat(p), J, hp), PU(d, h2, z, pre, zs, hz, hL, 2n, {==}))
  +e2 = Equal.trans(Nat, U32.to_nat((p + 2 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(2)), Nat.add(J, 2n), Arr.BP.U.add(p, 2, hb2), Equal.cong(Nat, Nat, w => Nat.add(w, 2n), U32.to_nat(p), J, hp))
  +eM = Equal.trans(Nat, U32.to_nat(U32.and(W, 65535)), U32.to_nat(X), Pk.lenn(data), Equal.cong(U32, Nat, v => U32.to_nat(v), U32.and(W, 65535), X, eW), eL)
  +eS = Equal.trans(Nat, Nat.add(U32.to_nat((p + 2 : U32)), U32.to_nat(U32.and(W, 65535))), Nat.add(Nat.add(J, 2n), U32.to_nat(U32.and(W, 65535))), Nat.add(J, 2n+Pk.lenn(data)),
    Equal.cong(Nat, Nat, w => Nat.add(w, U32.to_nat(U32.and(W, 65535))), U32.to_nat((p + 2 : U32)), Nat.add(J, 2n), e2),
    Equal.trans(Nat, Nat.add(Nat.add(J, 2n), U32.to_nat(U32.and(W, 65535))), Nat.add(Nat.add(J, 2n), Pk.lenn(data)), Nat.add(J, 2n+Pk.lenn(data)),
      Equal.cong(Nat, Nat, w => Nat.add(Nat.add(J, 2n), w), U32.to_nat(U32.and(W, 65535)), Pk.lenn(data), eM),
      Arr.C4.Nat.add_assoc(J, 2n, Pk.lenn(data))))
  +P1 = BL.app(pre, Con{x0, Con{x1, data}})
  +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app(Con{x0, Con{x1, data}}, post)), BL.app(P1, post), hz, Equal.sym(List<&2, U32>, BL.app(P1, post), BL.app(pre, BL.app(Con{x0, Con{x1, data}}, post)), Lk.app.assoc(pre, Con{x0, Con{x1, data}}, post)))
  +hbig = Arr.BP.lt.trans(Nat.add(J, 2n+Pk.lenn(data)), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n),
    Nt.lt.rw(Nat.add(J, 2n+Pk.lenn(data)), Pk.lenn(P1), Lk.Bd(d), Equal.sym(Nat, Pk.lenn(P1), Nat.add(J, 2n+Pk.lenn(data)), Lk.lenn.app(pre, Con{x0, Con{x1, data}})), PL(d, z, P1, post, hz1, hL)),
    Lk.Bd.lt(d, h2))
  +eQ = Equal.trans(Nat, U32.to_nat(U32.add((p + 2 : U32), U32.and(W, 65535))), Nat.add(U32.to_nat((p + 2 : U32)), U32.to_nat(U32.and(W, 65535))), Nat.add(J, 2n+Pk.lenn(data)),
    Arr.BP.U.add((p + 2 : U32), U32.and(W, 65535), Nt.lt.rw(Nat.add(U32.to_nat((p + 2 : U32)), U32.to_nat(U32.and(W, 65535))), Nat.add(J, 2n+Pk.lenn(data)), Arr.C4.Nat.up(32n, 1n), eS, hbig)),
    eS)
  +er = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gzh.skip_xlen(r, p), Words.le32_at(AZ(d, z), p), (AZ(d, z), W), LE(d, hd, h2, z, hL, pre, zs, hz, p, hp))
  (U32.add((p + 2 : U32), U32.and(W, 65535)), (er, eQ))

def SE.m(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +x0: U32, +m: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(Con{x0, m}, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hx: {G.extra_ok.if(Con{x0, m}, True{}) == True{} : Bool}, +hb: {Sp.is_bytes(Con{x0, m}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_extra((AZ(d, z), p), True{}), Nat.add(Pk.lenn(pre), 1n+Pk.lenn(m))):
  match m:
    case Nil{}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_extra((AZ(d, z), p), True{}), Nat.add(Pk.lenn(pre), 1n)), hx)
    case Con{+x1, +data}:
      SE.x(d, hd, h2, z, hL, pre, x0, x1, data, post, hz, p, hp, hx, hb)

# FEXTRA unset: nothing
def SE.f(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +ex: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(ex, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hx: {G.extra_ok.if(ex, False{}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_extra((AZ(d, z), p), False{}), Nat.add(Pk.lenn(pre), Pk.lenn(ex))):
  match ex:
    case Nil{}:
      (p, ({==}, Equal.trans(Nat, U32.to_nat(p), Pk.lenn(pre), Nat.add(Pk.lenn(pre), 0n), hp, Equal.sym(Nat, Nat.add(Pk.lenn(pre), 0n), Pk.lenn(pre), Arr.C4.Nat.add_zero(Pk.lenn(pre))))))
    case Con{+x, +t}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_extra((AZ(d, z), p), False{}), Nat.add(Pk.lenn(pre), Pk.lenn(Con{x, t}))), hx)

# FEXTRA set: XLEN, then XLEN bytes
def SE.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +ex: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(ex, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hx: {G.extra_ok.if(ex, True{}) == True{} : Bool}, +hb: {Sp.is_bytes(ex) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_extra((AZ(d, z), p), True{}), Nat.add(Pk.lenn(pre), Pk.lenn(ex))):
  match ex:
    case Nil{}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_extra((AZ(d, z), p), True{}), Nat.add(Pk.lenn(pre), 0n)), hx)
    case Con{+x0, +m}:
      SE.m(d, hd, h2, z, hL, pre, x0, m, post, hz, p, hp, hx, hb)

# FEXTRA, when FLG says so
def SE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +ex: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(ex, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +on: Bool, +hx: {G.extra_ok.if(ex, on) == True{} : Bool}, +hb: {Sp.is_bytes(ex) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_extra((AZ(d, z), p), on), Nat.add(Pk.lenn(pre), Pk.lenn(ex))):
  match on:
    case False{}:
      SE.f(d, hd, h2, z, hL, pre, ex, post, hz, p, hp, hx)
    case True{}:
      SE.t(d, hd, h2, z, hL, pre, ex, post, hz, p, hp, hx, hb)

# FNAME, FCOMMENT
# ---------------

# a finished walk stays where it is
def SKF(f: Nat, -a: Array<U32>, +q: U32, +n: U32) -> {Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{a, q, False{}}, n)) == (a, q) : Array<U32> & U32}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      {==}

# one step: read the byte b at p, move to p + 1
def SKA(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +f: Nat, +pre: List<&2, U32>, +b: U32, +y: List<&2, U32>, +hz: {z == BL.app(pre, Con{b, y}) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hb0: {U32.is_lt(b, 256) == True{} : Bool}) -> {Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{AZ(d, z), p, True{}}, n)) == Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))}, n)) : Array<U32> & U32}:
  +er = Equal.trans(Array<U32> & U32, Words.byte_at(AZ(d, z), p), (AZ(d, z), U32.and(b, 255)), (AZ(d, z), b), RD(d, hd, h2, z, hL, pre, Con{b, y}, hz, p, hp), Equal.cong(U32, Array<U32> & U32, v => (AZ(d, z), v), U32.and(b, 255), b, Nt.M255(b, hb0)))
  Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gzh.sk_of(Gzh.sk_loop(f, Gzh.sk_at(r, p, n), n)), Words.byte_at(AZ(d, z), p), (AZ(d, z), b), er)

# the last byte, 0: the walk stops past it
def SKL.n(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +f: Nat, +pre: List<&2, U32>, +b: U32, +post: List<&2, U32>, +hz: {z == BL.app(pre, Con{b, post}) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hok: {G.zstr_ok.go(Con{b, Nil{}}) == True{} : Bool}, +hb: {Sp.is_bytes(Con{b, Nil{}}) == True{} : Bool}) -> {Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{AZ(d, z), p, True{}}, n)) == (AZ(d, z), (p + 1 : U32)) : Array<U32> & U32}:
  +hz0 = Arr.BP.and.l(U32.is_eq(b, 0), True{}, Arr.BP.and.l(Bool.and(U32.is_eq(b, 0), True{}), True{}, hok))
  +hne = Equal.cong(Bool, Bool, c => Bool.not(c), U32.is_eq(b, 0), True{}, hz0)
  +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), True{}, hb)
  Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))}, n)), (AZ(d, z), (p + 1 : U32)),
    SKA(d, hd, h2, z, hL, n, f, pre, b, post, hz, p, hp, hb0),
    Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), False{}}, n)), (AZ(d, z), (p + 1 : U32)),
      Equal.cong(Bool, Array<U32> & U32, c => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), Bool.and(c, U32.is_lt((p + 1 : U32), n))}, n)), U32.is_ne(b, 0), False{}, hne),
      SKF(f, AZ(d, z), (p + 1 : U32), n)))

# the walk over a field of bytes other than 0, then a 0, from p with
# enough fuel ends past it
def SKL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +fuel: Nat, +pre: List<&2, U32>, +nm: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(nm, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hf: {Nat.is_lt(Pk.lenn(nm), 1n+fuel) == True{} : Bool}, +hok: {G.zstr_ok.go(nm) == True{} : Bool}, +hb: {Sp.is_bytes(nm) == True{} : Bool}) -> {Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{AZ(d, z), p, True{}}, n)) == (AZ(d, z), Lk.posn(nm, p)) : Array<U32> & U32}:
  match fuel:
    case 0n:
      match nm:
        case Nil{}:
          Nt.clash.ft({Gzh.sk_of(Gzh.sk_loop(0n, Gzh.Sk{AZ(d, z), p, True{}}, n)) == (AZ(d, z), p) : Array<U32> & U32}, hok)
        case Con{+b, +t}:
          Nt.lt0.no({Gzh.sk_of(Gzh.sk_loop(0n, Gzh.Sk{AZ(d, z), p, True{}}, n)) == (AZ(d, z), Lk.posn(t, (p + 1 : U32))) : Array<U32> & U32}, Pk.lenn(t), hf)
    case 1n+(+f):
      match nm:
        case Nil{}:
          Nt.clash.ft({Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{AZ(d, z), p, True{}}, n)) == (AZ(d, z), p) : Array<U32> & U32}, hok)
        case Con{+b, +t}:
          match t:
            case Nil{}:
              SKL.n(d, hd, h2, z, hL, n, f, pre, b, post, hz, p, hp, hok, hb)
            case Con{+c, +t2}:
              +L2 = List.length(&2, U32, t2)
              +E = G.bytes_eq(List.drop(&2, U32, Con{c, t2}, L2), [0])
              +N = G.all_nonzero(List.take(&2, U32, Con{c, t2}, L2))
              +hE = Arr.BP.and.l(E, Bool.and(U32.is_ne(b, 0), N), hok)
              +h2r = Arr.BP.and.r(E, Bool.and(U32.is_ne(b, 0), N), hok)
              +hne = Arr.BP.and.l(U32.is_ne(b, 0), N, h2r)
              +hN = Arr.BP.and.r(U32.is_ne(b, 0), N, h2r)
              +hok2 = Equal.trans(Bool, Bool.and(G.bytes_eq(List.drop(&2, U32, Con{c, t2}, Nat.sub(L2, 0n)), [0]), G.all_nonzero(List.take(&2, U32, Con{c, t2}, Nat.sub(L2, 0n)))), Bool.and(E, N), True{},
                Equal.cong(Nat, Bool, k => Bool.and(G.bytes_eq(List.drop(&2, U32, Con{c, t2}, k), [0]), G.all_nonzero(List.take(&2, U32, Con{c, t2}, k))), Nat.sub(L2, 0n), L2, Lk.sub0(L2)),
                Equal.trans(Bool, Bool.and(E, N), Bool.and(True{}, N), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, N), E, True{}, hE), hN))
              +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(Con{c, t2}), hb)
              +hbt = Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(Con{c, t2}), hb)
              +J = Pk.lenn(pre)
              +Y = BL.app(Con{c, t2}, post)
              +P1 = BL.app(pre, [b])
              +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app([b], Y)), BL.app(P1, Y), hz, Equal.sym(List<&2, U32>, BL.app(P1, Y), BL.app(pre, BL.app([b], Y)), Lk.app.assoc(pre, [b], Y)))
              +eP1 = Equal.trans(Nat, Pk.lenn(P1), Nat.add(J, 1n), 1n+J, Lk.lenn.app(pre, [b]), Nt.add.comm(J, 1n))
              +hlt = LTP(z, P1, c, BL.app(t2, post), hz1)
              +h1J = Nt.lt.rw(1n+J, Pk.lenn(P1), Pk.lenn(z), Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1), hlt)
              +hp1 = Nt.succ.gen(p, J, hp, Arr.BP.lt.trans(1n+J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), h1J, ZU(d, h2, z, hL)))
              +hp1b = Equal.trans(Nat, U32.to_nat((p + 1 : U32)), 1n+J, Pk.lenn(P1), hp1, Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1))
              +hlt2 = Equal.trans(Bool, U32.is_lt((p + 1 : U32), n), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), True{}, Arr.AR.u32.lt((p + 1 : U32), n),
                Equal.trans(Bool, Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Nat.is_lt(1n+J, U32.to_nat(n)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, U32.to_nat(n)), U32.to_nat((p + 1 : U32)), 1n+J, hp1),
                  Equal.trans(Bool, Nat.is_lt(1n+J, U32.to_nat(n)), Nat.is_lt(1n+J, Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(1n+J, w), U32.to_nat(n), Pk.lenn(z), hn), h1J)))
              +ek = Equal.trans(Bool, Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)), Bool.and(True{}, U32.is_lt((p + 1 : U32), n)), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, U32.is_lt((p + 1 : U32), n)), U32.is_ne(b, 0), True{}, hne), hlt2)
              Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))}, n)), (AZ(d, z), Lk.posn(Con{c, t2}, (p + 1 : U32))),
                SKA(d, hd, h2, z, hL, n, f, pre, b, Y, hz, p, hp, hb0),
                Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), True{}}, n)), (AZ(d, z), Lk.posn(Con{c, t2}, (p + 1 : U32))),
                  Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{AZ(d, z), (p + 1 : U32), x}, n)), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)), True{}, ek),
                  SKL(d, hd, h2, z, hL, n, hn, f, P1, Con{c, t2}, post, hz1, (p + 1 : U32), hp1b, hf, hok2, hbt)))

# FNAME or FCOMMENT unset: nothing
def SN.f(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +pre: List<&2, U32>, +nm: List<&2, U32>, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hok: {G.zstr_ok.if(nm, False{}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_nul((AZ(d, z), p), n, False{}), Nat.add(Pk.lenn(pre), Pk.lenn(nm))):
  match nm:
    case Nil{}:
      (p, ({==}, Equal.trans(Nat, U32.to_nat(p), Pk.lenn(pre), Nat.add(Pk.lenn(pre), 0n), hp, Equal.sym(Nat, Nat.add(Pk.lenn(pre), 0n), Pk.lenn(pre), Arr.C4.Nat.add_zero(Pk.lenn(pre))))))
    case Con{+x, +t}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_nul((AZ(d, z), p), n, False{}), Nat.add(Pk.lenn(pre), Pk.lenn(Con{x, t}))), hok)

def SN.c(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +pre: List<&2, U32>, +b: U32, +t: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(Con{b, t}, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hok: {G.zstr_ok.go(Con{b, t}) == True{} : Bool}, +hb: {Sp.is_bytes(Con{b, t}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_nul((AZ(d, z), p), n, True{}), Nat.add(Pk.lenn(pre), Pk.lenn(Con{b, t}))):
  +P1 = BL.app(pre, Con{b, t})
  +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app(Con{b, t}, post)), BL.app(P1, post), hz, Equal.sym(List<&2, U32>, BL.app(P1, post), BL.app(pre, BL.app(Con{b, t}, post)), Lk.app.assoc(pre, Con{b, t}, post)))
  +eT = Equal.trans(Nat, U32.to_nat(Lk.posn(Con{b, t}, p)), Pk.lenn(P1), Nat.add(Pk.lenn(pre), Pk.lenn(Con{b, t})), PO(d, h2, Con{b, t}, pre, p, hp, PL(d, z, P1, post, hz1, hL)), Lk.lenn.app(pre, Con{b, t}))
  +hlen = Nt.le.trans(Pk.lenn(Con{b, t}), Pk.lenn(P1), Pk.lenn(z),
    Nt.le.rwb(Pk.lenn(Con{b, t}), Nat.add(Pk.lenn(pre), Pk.lenn(Con{b, t})), Pk.lenn(P1), Equal.sym(Nat, Pk.lenn(P1), Nat.add(Pk.lenn(pre), Pk.lenn(Con{b, t})), Lk.lenn.app(pre, Con{b, t})), Nt.le.addl(Pk.lenn(pre), Pk.lenn(Con{b, t}))),
    LEZ(z, P1, post, hz1))
  +hlt = Equal.trans(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), True{}, Arr.AR.u32.lt(p, n),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(Pk.lenn(pre), U32.to_nat(n)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, U32.to_nat(n)), U32.to_nat(p), Pk.lenn(pre), hp),
      Equal.trans(Bool, Nat.is_lt(Pk.lenn(pre), U32.to_nat(n)), Nat.is_lt(Pk.lenn(pre), Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Pk.lenn(pre), w), U32.to_nat(n), Pk.lenn(z), hn),
        LTP(z, pre, b, BL.app(t, post), hz))))
  +hf = Equal.trans(Bool, Nat.is_lt(1n+Pk.lenn(t), 1n+U32.to_nat(n)), Nat.is_lt(1n+Pk.lenn(t), 1n+Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(1n+Pk.lenn(t), 1n+w), U32.to_nat(n), Pk.lenn(z), hn), hlen)
  +es = Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{AZ(d, z), p, U32.is_lt(p, n)}, n)), Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{AZ(d, z), p, True{}}, n)), (AZ(d, z), Lk.posn(Con{b, t}, p)),
    Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{AZ(d, z), p, x}, n)), U32.is_lt(p, n), True{}, hlt),
    SKL(d, hd, h2, z, hL, n, hn, U32.to_nat(n), pre, Con{b, t}, post, hz, p, hp, hf, hok, hb))
  (Lk.posn(Con{b, t}, p), (es, eT))

# FNAME or FCOMMENT set: past the field's 0
def SN.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +pre: List<&2, U32>, +nm: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(nm, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hok: {G.zstr_ok.go(nm) == True{} : Bool}, +hb: {Sp.is_bytes(nm) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_nul((AZ(d, z), p), n, True{}), Nat.add(Pk.lenn(pre), Pk.lenn(nm))):
  match nm:
    case Nil{}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_nul((AZ(d, z), p), n, True{}), Nat.add(Pk.lenn(pre), 0n)), hok)
    case Con{+b, +t}:
      SN.c(d, hd, h2, z, hL, n, hn, pre, b, t, post, hz, p, hp, hok, hb)

# FNAME or FCOMMENT, when FLG says so
def SN(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +pre: List<&2, U32>, +nm: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(nm, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +on: Bool, +hok: {G.zstr_ok.if(nm, on) == True{} : Bool}, +hb: {Sp.is_bytes(nm) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_nul((AZ(d, z), p), n, on), Nat.add(Pk.lenn(pre), Pk.lenn(nm))):
  match on:
    case False{}:
      SN.f(d, hd, h2, z, hL, n, pre, nm, p, hp, hok)
    case True{}:
      SN.t(d, hd, h2, z, hL, n, hn, pre, nm, post, hz, p, hp, hok, hb)

# FHCRC
# -----

# FHCRC
# -----

# FHCRC unset: nothing
def SK.f(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +c16: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(c16, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hdr: List<&2, U32>, +h16: {G.hcrc_ok.if(hdr, c16, False{}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, False{}), Nat.add(Pk.lenn(pre), Pk.lenn(c16))):
  match c16:
    case Nil{}:
      +hb = Nt.lt.rw(Nat.add(U32.to_nat(p), U32.to_nat(0)), Nat.add(Pk.lenn(pre), 0n), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, w => Nat.add(w, 0n), U32.to_nat(p), Pk.lenn(pre), hp), PU(d, h2, z, pre, post, hz, hL, 0n, {==}))
      (U32.add(p, 0), ({==}, Equal.trans(Nat, U32.to_nat(U32.add(p, 0)), Nat.add(U32.to_nat(p), U32.to_nat(0)), Nat.add(Pk.lenn(pre), 0n), Arr.BP.U.add(p, 0, hb), Equal.cong(Nat, Nat, w => Nat.add(w, 0n), U32.to_nat(p), Pk.lenn(pre), hp))))
    case Con{+x, +t}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, False{}), Nat.add(Pk.lenn(pre), Pk.lenn(Con{x, t}))), h16)

# FHCRC set: two bytes
def SK.t(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +c16: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(c16, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hdr: List<&2, U32>, +h16: {G.hcrc_ok.if(hdr, c16, True{}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, True{}), Nat.add(Pk.lenn(pre), Pk.lenn(c16))):
  match c16:
    case Nil{}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, True{}), Nat.add(Pk.lenn(pre), 0n)), h16)
    case Con{+a, +r}:
      match r:
        case Nil{}:
          Nt.clash.ft(RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, True{}), Nat.add(Pk.lenn(pre), 1n)), Equal.trans(Bool, False{}, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), False{}), True{}, Equal.sym(Bool, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), False{}), False{}, Nt.andF(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)))), h16))
        case Con{+b2, +r2}:
          match r2:
            case Nil{}:
              +hb = Nt.lt.rw(Nat.add(U32.to_nat(p), U32.to_nat(2)), Nat.add(Pk.lenn(pre), 2n), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, w => Nat.add(w, 2n), U32.to_nat(p), Pk.lenn(pre), hp), PU(d, h2, z, pre, BL.app([a, b2], post), hz, hL, 2n, {==}))
              (U32.add(p, 2), ({==}, Equal.trans(Nat, U32.to_nat(U32.add(p, 2)), Nat.add(U32.to_nat(p), U32.to_nat(2)), Nat.add(Pk.lenn(pre), 2n), Arr.BP.U.add(p, 2, hb), Equal.cong(Nat, Nat, w => Nat.add(w, 2n), U32.to_nat(p), Pk.lenn(pre), hp))))
            case Con{+c, +r3}:
              +e1 = Nt.andF(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)))
              +e2 = Equal.trans(Bool, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), Bool.and(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)), False{})), Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), False{}), False{}, Equal.cong(Bool, Bool, x => Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), x), Bool.and(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)), False{}), False{}, e1), Nt.andF(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255))))
              Nt.clash.ft(RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, True{}), Nat.add(Pk.lenn(pre), 3n+Pk.lenn(r3))), Equal.trans(Bool, False{}, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), Bool.and(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)), False{})), True{}, Equal.sym(Bool, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), Bool.and(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)), False{})), False{}, e2), h16))

# the CRC16's shape: nothing, or (FHCRC set) two bytes, whatever they are
def C2(c16: List<&2, U32>, on: Bool) -> Bool:
  match on:
    case False{}:
      List.is_empty(&2, U32, c16)
    case True{}:
      Nat.is_eq(List.length(&2, U32, c16), 2n)

# SPEC's hcrc_ok.if has that shape
def C2.of.f(+hdr: List<&2, U32>, +c16: List<&2, U32>, +h: {G.hcrc_ok.if(hdr, c16, False{}) == True{} : Bool}) -> {C2(c16, False{}) == True{} : Bool}:
  match c16:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Nt.clash.ft({C2(Con{x, t}, False{}) == True{} : Bool}, h)

def C2.of.t(+hdr: List<&2, U32>, +c16: List<&2, U32>, +h: {G.hcrc_ok.if(hdr, c16, True{}) == True{} : Bool}) -> {C2(c16, True{}) == True{} : Bool}:
  match c16:
    case Nil{}:
      Nt.clash.ft({C2(Nil{}, True{}) == True{} : Bool}, h)
    case Con{+a, +r}:
      match r:
        case Nil{}:
          Nt.clash.ft({C2(Con{a, Nil{}}, True{}) == True{} : Bool}, Equal.trans(Bool, False{}, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), False{}), True{}, Equal.sym(Bool, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), False{}), False{}, Nt.andF(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)))), h))
        case Con{+b2, +r2}:
          match r2:
            case Nil{}:
              {==}
            case Con{+c, +r3}:
              +e1 = Nt.andF(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)))
              +e2 = Equal.trans(Bool, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), Bool.and(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)), False{})), Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), False{}), False{}, Equal.cong(Bool, Bool, x => Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), x), Bool.and(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)), False{}), False{}, e1), Nt.andF(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255))))
              Nt.clash.ft({C2(Con{a, Con{b2, Con{c, r3}}}, True{}) == True{} : Bool}, Equal.trans(Bool, False{}, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), Bool.and(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)), False{})), True{}, Equal.sym(Bool, Bool.and(U32.is_eq(a, U32.and(U32.and(G.crc32(hdr), 65535), 255)), Bool.and(U32.is_eq(b2, U32.and(U32.shrn(U32.and(G.crc32(hdr), 65535), 8n), 255)), False{})), False{}, e2), h))

def C2.of(+hdr: List<&2, U32>, c16: List<&2, U32>, on: Bool, +h: {G.hcrc_ok.if(hdr, c16, on) == True{} : Bool}) -> {C2(c16, on) == True{} : Bool}:
  match on:
    case False{}:
      C2.of.f(hdr, c16, h)
    case True{}:
      C2.of.t(hdr, c16, h)

# FHCRC unset, by the shape: nothing
def SK2.f(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +c16: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(c16, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +h16: {C2(c16, False{}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, False{}), Nat.add(Pk.lenn(pre), Pk.lenn(c16))):
  match c16:
    case Nil{}:
      +hb = Nt.lt.rw(Nat.add(U32.to_nat(p), U32.to_nat(0)), Nat.add(Pk.lenn(pre), 0n), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, w => Nat.add(w, 0n), U32.to_nat(p), Pk.lenn(pre), hp), PU(d, h2, z, pre, post, hz, hL, 0n, {==}))
      (U32.add(p, 0), ({==}, Equal.trans(Nat, U32.to_nat(U32.add(p, 0)), Nat.add(U32.to_nat(p), U32.to_nat(0)), Nat.add(Pk.lenn(pre), 0n), Arr.BP.U.add(p, 0, hb), Equal.cong(Nat, Nat, w => Nat.add(w, 0n), U32.to_nat(p), Pk.lenn(pre), hp))))
    case Con{+x, +t}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, False{}), Nat.add(Pk.lenn(pre), Pk.lenn(Con{x, t}))), h16)

# FHCRC set, by the shape: two bytes
def SK2.t(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +c16: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(c16, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +h16: {C2(c16, True{}) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, True{}), Nat.add(Pk.lenn(pre), Pk.lenn(c16))):
  match c16:
    case Nil{}:
      Nt.clash.ft(RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, True{}), Nat.add(Pk.lenn(pre), 0n)), h16)
    case Con{+a, +r}:
      match r:
        case Nil{}:
          Nt.clash.ft(RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, True{}), Nat.add(Pk.lenn(pre), 1n)), h16)
        case Con{+b2, +r2}:
          match r2:
            case Nil{}:
              +hb = Nt.lt.rw(Nat.add(U32.to_nat(p), U32.to_nat(2)), Nat.add(Pk.lenn(pre), 2n), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, w => Nat.add(w, 2n), U32.to_nat(p), Pk.lenn(pre), hp), PU(d, h2, z, pre, BL.app([a, b2], post), hz, hL, 2n, {==}))
              (U32.add(p, 2), ({==}, Equal.trans(Nat, U32.to_nat(U32.add(p, 2)), Nat.add(U32.to_nat(p), U32.to_nat(2)), Nat.add(Pk.lenn(pre), 2n), Arr.BP.U.add(p, 2, hb), Equal.cong(Nat, Nat, w => Nat.add(w, 2n), U32.to_nat(p), Pk.lenn(pre), hp))))
            case Con{+c, +r3}:
              Nt.clash.ft(RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, True{}), Nat.add(Pk.lenn(pre), 3n+Pk.lenn(r3))), h16)

# FHCRC, when FLG says so, by the CRC16's shape
def SK2(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +c16: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(c16, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +on: Bool, +h16: {C2(c16, on) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, on), Nat.add(Pk.lenn(pre), Pk.lenn(c16))):
  match on:
    case False{}:
      SK2.f(d, h2, z, hL, pre, c16, post, hz, p, hp, h16)
    case True{}:
      SK2.t(d, h2, z, hL, pre, c16, post, hz, p, hp, h16)

# FHCRC, when FLG says so
def SK(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +c16: List<&2, U32>, +post: List<&2, U32>, +hz: {z == BL.app(pre, BL.app(c16, post)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hdr: List<&2, U32>, +on: Bool, +h16: {G.hcrc_ok.if(hdr, c16, on) == True{} : Bool}) -> RS(AZ(d, z), Gzh.skip_n((AZ(d, z), p), 2, on), Nat.add(Pk.lenn(pre), Pk.lenn(c16))):
  match on:
    case False{}:
      SK.f(d, h2, z, hL, pre, c16, post, hz, p, hp, hdr, h16)
    case True{}:
      SK.t(d, h2, z, hL, pre, c16, post, hz, p, hp, hdr, h16)
