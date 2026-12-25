# The streaming reader's header walk over an input window (law
# source_complete; PROOF-PLAN.md in gralha-deflate, "Streaming", gzip-frame
# part). The window holds the input's first N bytes from some byte on (zw,
# its array H2.AZ(d, zw), zero past zw); a member's header starts at byte w
# of it. When the whole header is in the window, gch5's GB reads it (its
# end Qt). When it is cut by the window's end (N < Qt), the walk still
# ends at a position q with N <= q < Qt + 512: past the window, so the
# reader asks for more input (hd_fits fails). Pieces: SNP (a NUL field
# from past the window's end is skipped as empty), LE0 (le32 past the end
# is 0), SKC (a field of non-zero bytes cut by the end is read to the end).
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../head.bend as Gzh
import ./gch1.bend as H1
import ./gch2.bend as H2
import ./gzt.bend as Gt
import ../../deflate/proof/outword.bend as Ow
import ../../deflate/proof/cr8.bend as Cr8
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/bytes.bend as By
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# a NUL-terminated field from a position at or past n: nothing read
def SNP(-a: Array<U32>, +p: U32, +n: U32, +h: {U32.is_lt(p, n) == False{} : Bool}, +on: Bool) -> {Gzh.skip_nul((a, p), n, on) == (a, p) : Array<U32> & U32}:
  match on:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{a, p, U32.is_lt(p, n)}, n)), Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{a, p, False{}}, n)), (a, p),
        Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{a, p, x}, n)), U32.is_lt(p, n), False{}, h),
        H2.SKF(U32.to_nat(n), a, p, n))

# the le32 at a position J at or past z's end (and 4 bytes within the
# array) is 0
def LE0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +p: U32, +J: Nat, +hp: {U32.to_nat(p) == J : Nat}, +hz: {Nat.is_lt(J, Pk.lenn(z)) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, J), Lk.Bd(d)) == True{} : Bool}) -> {Words.le32_at(H2.AZ(d, z), p) == (H2.AZ(d, z), 0) : Array<U32> & U32}:
  +rs = Lk.rev_onto(z, [])
  +eL = Lk.ro.len0(z)
  +hl = Nt.lt.rw(Pk.lenn(rs), Pk.lenn(z), Lk.Bd(d), eL, Nt.le.lt(Pk.lenn(z), J, Lk.Bd(d), Nt.ge.lt(J, Pk.lenn(z), hz), Nt.lt.addr(4n, J, Lk.Bd(d), hb)))
  +g0 = Equal.trans(Bool, Nat.is_lt(J, Pk.lenn(rs)), Nat.is_lt(J, Pk.lenn(z)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(J, x), Pk.lenn(rs), Pk.lenn(z), eL), hz)
  +g1 = Lk.ge.s(J, Pk.lenn(rs), g0)
  +g2 = Lk.ge.s(1n+J, Pk.lenn(rs), g1)
  +g3 = Lk.ge.s(2n+J, Pk.lenn(rs), g2)
  Equal.trans(Array<U32> & U32, Words.le32_at(H2.AZ(d, z), p), (H2.AZ(d, z), By.b4(By.byte0(Pk.Sp(rs, J)), By.byte0(Pk.Sp(rs, 1n+J)), By.byte0(Pk.Sp(rs, 2n+J)), By.byte0(Pk.Sp(rs, 3n+J)))), (H2.AZ(d, z), 0),
    Ow.le.ok(d, hd, h2, rs, p, J, hp, hl, hb),
    Equal.cong(U32, Array<U32> & U32, v => (H2.AZ(d, z), v), By.b4(By.byte0(Pk.Sp(rs, J)), By.byte0(Pk.Sp(rs, 1n+J)), By.byte0(Pk.Sp(rs, 2n+J)), By.byte0(Pk.Sp(rs, 3n+J))), 0,
      Equal.trans(U32, By.b4(By.byte0(Pk.Sp(rs, J)), By.byte0(Pk.Sp(rs, 1n+J)), By.byte0(Pk.Sp(rs, 2n+J)), By.byte0(Pk.Sp(rs, 3n+J))), By.b4(By.byte0(0), By.byte0(0), By.byte0(0), By.byte0(0)), 0,
        Gt.b4c(By.byte0(Pk.Sp(rs, J)), By.byte0(Pk.Sp(rs, 1n+J)), By.byte0(Pk.Sp(rs, 2n+J)), By.byte0(Pk.Sp(rs, 3n+J)), By.byte0(0), By.byte0(0), By.byte0(0), By.byte0(0),
          Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, J), 0, Pk.Sp.high(rs, J, g0)),
          Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, 1n+J), 0, Pk.Sp.high(rs, 1n+J, g1)),
          Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, 2n+J), 0, Pk.Sp.high(rs, 2n+J, g2)),
          Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, 3n+J), 0, Pk.Sp.high(rs, 3n+J, g3))),
        {==})))

# an RS moved along an equation of the reads
def RSX(-a: Array<U32>, -r1: Array<U32> & U32, -r2: Array<U32> & U32, +J: Nat, +e: {r1 == r2 : Array<U32> & U32}, +s: H2.RS(a, r2, J)) -> H2.RS(a, r1, J):
  match s:
    case (+q, +rest):
      match rest:
        case (+eq, +ej):
          (q, (Equal.trans(Array<U32> & U32, r1, r2, (a, q), e, eq), ej))

# the walk over bytes other than 0 that run to z's end (a field cut by
# the window's end) stops at the end
def SKC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +fuel: Nat, +pre: List<&2, U32>, +xs: List<&2, U32>, +hz: {z == BL.app(pre, xs) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hf: {Nat.is_lt(Pk.lenn(xs), 1n+fuel) == True{} : Bool}, +hnz: {G.all_nonzero(xs) == True{} : Bool}, +hb: {Sp.is_bytes(xs) == True{} : Bool}, +hne: {Nat.is_lt(0n, Pk.lenn(xs)) == True{} : Bool}) -> H2.RS(H2.AZ(d, z), Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Pk.lenn(z)):
  match fuel:
    case 0n:
      match xs:
        case Nil{}:
          Nt.clash.ft(H2.RS(H2.AZ(d, z), Gzh.sk_of(Gzh.sk_loop(0n, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Pk.lenn(z)), hne)
        case Con{+b, +t}:
          Nt.lt0.no(H2.RS(H2.AZ(d, z), Gzh.sk_of(Gzh.sk_loop(0n, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Pk.lenn(z)), Pk.lenn(t), hf)
    case 1n+(+f):
      match xs:
        case Nil{}:
          Nt.clash.ft(H2.RS(H2.AZ(d, z), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Pk.lenn(z)), hne)
        case Con{+b, +t}:
          match t:
            case Nil{}:
              +J = Pk.lenn(pre)
              +hne0 = Arr.BP.and.l(U32.is_ne(b, 0), G.all_nonzero(t), hnz)
              +hnzt = Arr.BP.and.r(U32.is_ne(b, 0), G.all_nonzero(t), hnz)
              +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(t), hb)
              +hbt = Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(t), hb)
              +P1 = BL.app(pre, [b])
              +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app([b], t)), BL.app(P1, t), hz, Equal.sym(List<&2, U32>, BL.app(P1, t), BL.app(pre, BL.app([b], t)), Lk.app.assoc(pre, [b], t)))
              +eP1 = Equal.trans(Nat, Pk.lenn(P1), Nat.add(J, 1n), 1n+J, Lk.lenn.app(pre, [b]), Nt.add.comm(J, 1n))
              +eZ = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(P1, t)), Nat.add(Pk.lenn(P1), Pk.lenn(t)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(P1, t), hz1), Lk.lenn.app(P1, t))
              +hP1z = Nt.le.rwb(Pk.lenn(P1), Nat.add(Pk.lenn(P1), Pk.lenn(t)), Pk.lenn(z), Equal.sym(Nat, Pk.lenn(z), Nat.add(Pk.lenn(P1), Pk.lenn(t)), eZ), Nt.le.addr(Pk.lenn(P1), Pk.lenn(t)))
              +h1J = Nt.le.lt(1n+J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), Nt.le.rw(1n+J, Pk.lenn(P1), Pk.lenn(z), Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1), hP1z), H2.ZU(d, h2, z, hL))
              +hp1 = Nt.succ.gen(p, J, hp, h1J)
              +hp1b = Equal.trans(Nat, U32.to_nat((p + 1 : U32)), 1n+J, Pk.lenn(P1), hp1, Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1))
              +ek = Equal.cong(Bool, Bool, x => Bool.and(x, U32.is_lt((p + 1 : U32), n)), U32.is_ne(b, 0), True{}, hne0)
              +hc = Equal.trans(Bool, U32.is_lt((p + 1 : U32), n), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), Arr.AR.u32.lt((p + 1 : U32), n),
                Equal.trans(Bool, Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Nat.is_lt(Pk.lenn(P1), U32.to_nat(n)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), Equal.cong(Nat, Bool, w => Nat.is_lt(w, U32.to_nat(n)), U32.to_nat((p + 1 : U32)), Pk.lenn(P1), hp1b), Equal.cong(Nat, Bool, w => Nat.is_lt(Pk.lenn(P1), w), U32.to_nat(n), Pk.lenn(z), hn)))
              +e1 = Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z))}, n)),
                H2.SKA(d, hd, h2, z, hL, n, f, pre, b, t, hz, p, hp, hb0),
                Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), x}, n)), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), Equal.trans(Bool, Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)), U32.is_lt((p + 1 : U32), n), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), ek, hc)))
              +eZ0 = Equal.trans(Nat, Pk.lenn(z), Nat.add(Pk.lenn(P1), 0n), Pk.lenn(P1), eZ, Arr.C4.Nat.add_zero(Pk.lenn(P1)))
              +hF = Equal.trans(Bool, Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(P1)), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Pk.lenn(P1), w), Pk.lenn(z), Pk.lenn(P1), eZ0), Pk.lt.irrefl(Pk.lenn(P1)))
              ((p + 1 : U32), (Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z))}, n)), (H2.AZ(d, z), (p + 1 : U32)), e1,
                Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z))}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), False{}}, n)), (H2.AZ(d, z), (p + 1 : U32)),
                  Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), x}, n)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), False{}, hF),
                  H2.SKF(f, H2.AZ(d, z), (p + 1 : U32), n))),
                Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Pk.lenn(P1), Pk.lenn(z), hp1b, Equal.sym(Nat, Pk.lenn(z), Pk.lenn(P1), eZ0))))
            case Con{+c, +t2}:
              +J = Pk.lenn(pre)
              +hne0 = Arr.BP.and.l(U32.is_ne(b, 0), G.all_nonzero(t), hnz)
              +hnzt = Arr.BP.and.r(U32.is_ne(b, 0), G.all_nonzero(t), hnz)
              +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(t), hb)
              +hbt = Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(t), hb)
              +P1 = BL.app(pre, [b])
              +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app([b], t)), BL.app(P1, t), hz, Equal.sym(List<&2, U32>, BL.app(P1, t), BL.app(pre, BL.app([b], t)), Lk.app.assoc(pre, [b], t)))
              +eP1 = Equal.trans(Nat, Pk.lenn(P1), Nat.add(J, 1n), 1n+J, Lk.lenn.app(pre, [b]), Nt.add.comm(J, 1n))
              +eZ = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(P1, t)), Nat.add(Pk.lenn(P1), Pk.lenn(t)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(P1, t), hz1), Lk.lenn.app(P1, t))
              +hP1z = Nt.le.rwb(Pk.lenn(P1), Nat.add(Pk.lenn(P1), Pk.lenn(t)), Pk.lenn(z), Equal.sym(Nat, Pk.lenn(z), Nat.add(Pk.lenn(P1), Pk.lenn(t)), eZ), Nt.le.addr(Pk.lenn(P1), Pk.lenn(t)))
              +h1J = Nt.le.lt(1n+J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), Nt.le.rw(1n+J, Pk.lenn(P1), Pk.lenn(z), Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1), hP1z), H2.ZU(d, h2, z, hL))
              +hp1 = Nt.succ.gen(p, J, hp, h1J)
              +hp1b = Equal.trans(Nat, U32.to_nat((p + 1 : U32)), 1n+J, Pk.lenn(P1), hp1, Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1))
              +ek = Equal.cong(Bool, Bool, x => Bool.and(x, U32.is_lt((p + 1 : U32), n)), U32.is_ne(b, 0), True{}, hne0)
              +hc = Equal.trans(Bool, U32.is_lt((p + 1 : U32), n), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), Arr.AR.u32.lt((p + 1 : U32), n),
                Equal.trans(Bool, Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Nat.is_lt(Pk.lenn(P1), U32.to_nat(n)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), Equal.cong(Nat, Bool, w => Nat.is_lt(w, U32.to_nat(n)), U32.to_nat((p + 1 : U32)), Pk.lenn(P1), hp1b), Equal.cong(Nat, Bool, w => Nat.is_lt(Pk.lenn(P1), w), U32.to_nat(n), Pk.lenn(z), hn)))
              +e1 = Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z))}, n)),
                H2.SKA(d, hd, h2, z, hL, n, f, pre, b, t, hz, p, hp, hb0),
                Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), x}, n)), Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), Equal.trans(Bool, Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)), U32.is_lt((p + 1 : U32), n), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), ek, hc)))
              +hT = H2.LTP(z, P1, c, t2, hz1)
              +ih = SKC(d, hd, h2, z, hL, n, hn, f, P1, Con{c, t2}, hz1, (p + 1 : U32), hp1b, hf, hnzt, hbt, {==})
              RSX(H2.AZ(d, z), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), True{}}, n)), Pk.lenn(z),
                Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z))}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), True{}}, n)), e1,
                  Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), x}, n)), Nat.is_lt(Pk.lenn(P1), Pk.lenn(z)), True{}, hT)),
                ih)

# Numbers
# -------

def c2(b: Bool) -> Nat:
  match b:
    case True{}:
      2n
    case False{}:
      0n

def C2L(b: Bool) -> {Nat.is_lt(c2(b), 3n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# to_nat of a U32 sum without overflow
def UA(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(A, B) : Nat}:
  +e = Nt.uaeq(a, b, A, B, ha, hb)
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.BP.U.add(a, b, Nt.lt.sub(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.C4.Nat.up(32n, 1n), e, h)), e)

# skip_n's 2 bytes (or none)
def SKN(+q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +fh: Bool, +hb: {Nat.is_lt(Nat.add(Q, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((q + Gzh.pick(fh, 2, 0) : U32)) == Nat.add(Q, c2(fh)) : Nat}:
  match fh:
    case True{}:
      UA(q, 2, Q, 2n, hq, {==}, hb)
    case False{}:
      UA(q, 0, Q, 0n, hq, {==}, Arr.BP.lt.trans(Nat.add(Q, 0n), Nat.add(Q, 2n), Arr.C4.Nat.up(32n, 1n), Nt.lt.addl(Q, 0n, 2n, {==}), hb))

# a at or past n as U32 from Nat
def GEU(+q: U32, +n: U32, +Q: Nat, +N: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +h: {Nat.is_lt(Q, N) == False{} : Bool}) -> {U32.is_lt(q, n) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(q, n), Nat.is_lt(U32.to_nat(q), U32.to_nat(n)), False{}, Arr.AR.u32.lt(q, n),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(q), U32.to_nat(n)), Nat.is_lt(Q, U32.to_nat(n)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(n)), U32.to_nat(q), Q, hq),
      Equal.trans(Bool, Nat.is_lt(Q, U32.to_nat(n)), Nat.is_lt(Q, N), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Q, x), U32.to_nat(n), N, hn), h)))

# a + b at or past k when a is
def GER(+a: Nat, +b: Nat, +k: Nat, +h: {Nat.is_lt(a, k) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), k) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), k), Nat.is_lt(Nat.add(b, a), k), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, k), Nat.add(a, b), Nat.add(b, a), Arr.C4.Nat.add_comm(a, b)), Lk.ge.addl(b, a, k, h))

# J0 + S below Qt + K when J0 <= Qt and S < K
def LTA(+J0: Nat, +Qt: Nat, +S: Nat, +K: Nat, +hq: {Nat.is_lt(Qt, J0) == False{} : Bool}, +hs: {Nat.is_lt(S, K) == True{} : Bool}) -> {Nat.is_lt(Nat.add(J0, S), Nat.add(Qt, K)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(J0, S), Nat.add(Qt, K)), Nat.is_lt(Nat.add(S, J0), Nat.add(K, Qt)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(J0, S), Nat.add(Qt, K)), Nat.is_lt(Nat.add(S, J0), Nat.add(Qt, K)), Nat.is_lt(Nat.add(S, J0), Nat.add(K, Qt)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(Qt, K)), Nat.add(J0, S), Nat.add(S, J0), Arr.C4.Nat.add_comm(J0, S)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(S, J0), x), Nat.add(Qt, K), Nat.add(K, Qt), Arr.C4.Nat.add_comm(Qt, K))),
    Nt.lt.add2(S, K, J0, Qt, hs, Nt.nlt.le(J0, Qt, hq)))

# The walk's tail past n
# ---------------------

def TL1(-a: Array<U32>, +q: U32, +n: U32, +fc: Bool, +fh: Bool, +h: {U32.is_lt(q, n) == False{} : Bool}) -> {Gzh.skip_n(Gzh.skip_nul((a, q), n, fc), 2, fh) == (a, (q + Gzh.pick(fh, 2, 0) : U32)) : Array<U32> & U32}:
  Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gzh.skip_n(r, 2, fh), Gzh.skip_nul((a, q), n, fc), (a, q), SNP(a, q, n, h, fc))

def TL2(-a: Array<U32>, +q: U32, +n: U32, +fn: Bool, +fc: Bool, +fh: Bool, +h: {U32.is_lt(q, n) == False{} : Bool}) -> {Gzh.skip_n(Gzh.skip_nul(Gzh.skip_nul((a, q), n, fn), n, fc), 2, fh) == (a, (q + Gzh.pick(fh, 2, 0) : U32)) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, Gzh.skip_n(Gzh.skip_nul(Gzh.skip_nul((a, q), n, fn), n, fc), 2, fh), Gzh.skip_n(Gzh.skip_nul((a, q), n, fc), 2, fh), (a, (q + Gzh.pick(fh, 2, 0) : U32)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gzh.skip_n(Gzh.skip_nul(r, n, fc), 2, fh), Gzh.skip_nul((a, q), n, fn), (a, q), SNP(a, q, n, h, fn)),
    TL1(a, q, n, fc, fh, h))

# the walk's result: a position past the window, below Qt + 512
def HQ(-a: Array<U32>, -r: Array<U32> & U32, +N: Nat, +Qt: Nat) -> Data:
  Sigma<&2, &2, U32, q => Sigma<&2, &2, {r == (a, q) : Array<U32> & U32}, _ => Sigma<&2, &2, {Nat.is_lt(U32.to_nat(q), N) == False{} : Bool}, _ => {Nat.is_lt(U32.to_nat(q), Nat.add(Qt, 512n)) == True{} : Bool}>>>

# from the field cut by the window's end on: the field's end Q1 at or
# past the window's end N, below Qt + 510; then the rest of the walk
def HQT(-a: Array<U32>, -r: Array<U32> & U32, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +Qt: Nat, +q1: U32, +Q1: Nat, +hq1: {U32.to_nat(q1) == Q1 : Nat}, +fh: Bool, +e: {r == (a, (q1 + Gzh.pick(fh, 2, 0) : U32)) : Array<U32> & U32}, +lo: {Nat.is_lt(Q1, N) == False{} : Bool}, +hi: {Nat.is_lt(Nat.add(Q1, 2n), Nat.add(Qt, 512n)) == True{} : Bool}, +hU: {Nat.is_lt(Nat.add(Qt, 512n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> HQ(a, r, N, Qt):
  +ek = SKN(q1, Q1, hq1, fh, Arr.BP.lt.trans(Nat.add(Q1, 2n), Nat.add(Qt, 512n), Arr.C4.Nat.up(32n, 1n), hi, hU))
  +hc = Nt.le.lt(Nat.add(Q1, c2(fh)), Nat.add(Q1, 2n), Nat.add(Qt, 512n), Nt.add.le.r(Q1, c2(fh), 2n, C2L(fh)), hi)
  ((q1 + Gzh.pick(fh, 2, 0) : U32), (e, (Equal.trans(Bool, Nat.is_lt(U32.to_nat((q1 + Gzh.pick(fh, 2, 0) : U32)), N), Nat.is_lt(Nat.add(Q1, c2(fh)), N), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, N), U32.to_nat((q1 + Gzh.pick(fh, 2, 0) : U32)), Nat.add(Q1, c2(fh)), ek), GER(Q1, c2(fh), N, lo)),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((q1 + Gzh.pick(fh, 2, 0) : U32)), Nat.add(Qt, 512n)), Nat.is_lt(Nat.add(Q1, c2(fh)), Nat.add(Qt, 512n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(Qt, 512n)), U32.to_nat((q1 + Gzh.pick(fh, 2, 0) : U32)), Nat.add(Q1, c2(fh)), ek), hc))))

# a NUL field from p over the window's bytes xs to its end, all other
# than 0 (none, or a field cut by the end): read to the end
def SNZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +pre: List<&2, U32>, +xs: List<&2, U32>, +hz: {z == BL.app(pre, xs) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hnz: {G.all_nonzero(xs) == True{} : Bool}, +hb: {Sp.is_bytes(xs) == True{} : Bool}) -> H2.RS(H2.AZ(d, z), Gzh.skip_nul((H2.AZ(d, z), p), n, True{}), Pk.lenn(z)):
  match xs:
    case Nil{}:
      +ez = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(pre, [])), Pk.lenn(pre), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(pre, []), hz), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.app(pre, []), pre, Lk.app.nil(pre)))
      +hpz = Equal.trans(Nat, U32.to_nat(p), Pk.lenn(pre), Pk.lenn(z), hp, Equal.sym(Nat, Pk.lenn(z), Pk.lenn(pre), ez))
      (p, (SNP(H2.AZ(d, z), p, n, GEU(p, n, Pk.lenn(z), Pk.lenn(z), hpz, hn, Pk.lt.irrefl(Pk.lenn(z))), True{}), hpz))
    case Con{+b, +t}:
      +hlt = H2.LTP(z, pre, b, t, hz)
      +hc = Equal.trans(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), True{}, Arr.AR.u32.lt(p, n),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(Pk.lenn(pre), U32.to_nat(n)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, U32.to_nat(n)), U32.to_nat(p), Pk.lenn(pre), hp),
          Equal.trans(Bool, Nat.is_lt(Pk.lenn(pre), U32.to_nat(n)), Nat.is_lt(Pk.lenn(pre), Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Pk.lenn(pre), w), U32.to_nat(n), Pk.lenn(z), hn), hlt)))
      +ez = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(pre, Con{b, t})), Nat.add(Pk.lenn(pre), Pk.lenn(Con{b, t})), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(pre, Con{b, t}), hz), Lk.lenn.app(pre, Con{b, t}))
      +hle = Nt.le.rwb(Pk.lenn(Con{b, t}), Nat.add(Pk.lenn(pre), Pk.lenn(Con{b, t})), Pk.lenn(z), Equal.sym(Nat, Pk.lenn(z), Nat.add(Pk.lenn(pre), Pk.lenn(Con{b, t})), ez), Nt.le.addl(Pk.lenn(pre), Pk.lenn(Con{b, t})))
      +hf = Nt.le.rwb(Pk.lenn(Con{b, t}), Pk.lenn(z), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(z), hn), hle)
      RSX(H2.AZ(d, z), Gzh.skip_nul((H2.AZ(d, z), p), n, True{}), Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Pk.lenn(z),
        Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, z), p, x}, n)), U32.is_lt(p, n), True{}, hc),
        SKC(d, hd, h2, z, hL, n, hn, U32.to_nat(n), pre, Con{b, t}, hz, p, hp, hf, hnz, hb, {==}))

# Lists
# -----

# take past a prefix (ustar's sl.bend TKA)
def TKA(X: List<&2, U32>, +Y: List<&2, U32>, +j: Nat) -> {List.take(&2, U32, BL.app(X, Y), Nat.add(Pk.lenn(X), j)) == BL.app(X, List.take(&2, U32, Y, j)) : List<&2, U32>}:
  match X:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %TKA(t, Y, j) : {Con{h, List.take(&2, U32, BL.app(t, Y), Nat.add(Pk.lenn(t), j))} == Con{h, _} : List<&2, U32>}
      {==}

def TK0(Y: List<&2, U32>) -> {List.take(&2, U32, Y, 0n) == [] : List<&2, U32>}:
  match Y:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

# take within the first part
def TKB(X: List<&2, U32>, +Y: List<&2, U32>, k: Nat, +h: {Nat.is_lt(Pk.lenn(X), k) == False{} : Bool}) -> {List.take(&2, U32, BL.app(X, Y), k) == List.take(&2, U32, X, k) : List<&2, U32>}:
  match X k:
    case Nil{} 0n:
      TK0(Y)
    case Nil{} 1n+j:
      Nt.clash.ft({List.take(&2, U32, BL.app(Nil{}, Y), 1n+j) == List.take(&2, U32, Nil{}, 1n+j) : List<&2, U32>}, Equal.sym(Bool, True{}, False{}, h))
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+j:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, BL.app(t, Y), j), List.take(&2, U32, t, j), TKB(t, Y, j, h))

# the window cut inside the field X after PX: PX, then X's first k bytes
def CUT(+PX: List<&2, U32>, +X: List<&2, U32>, +post: List<&2, U32>, +k: Nat, +hk: {Nat.is_lt(Pk.lenn(X), k) == False{} : Bool}) -> {List.take(&2, U32, BL.app(PX, BL.app(X, post)), Nat.add(Pk.lenn(PX), k)) == BL.app(PX, List.take(&2, U32, X, k)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(PX, BL.app(X, post)), Nat.add(Pk.lenn(PX), k)), BL.app(PX, List.take(&2, U32, BL.app(X, post), k)), BL.app(PX, List.take(&2, U32, X, k)),
    TKA(PX, BL.app(X, post), k), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(PX, l), List.take(&2, U32, BL.app(X, post), k), List.take(&2, U32, X, k), TKB(X, post, k, hk)))

# the window past the field X after PX: PX, X, then post's first k bytes
def FULL(+PX: List<&2, U32>, +X: List<&2, U32>, +post: List<&2, U32>, +k: Nat) -> {List.take(&2, U32, BL.app(PX, BL.app(X, post)), Nat.add(Pk.lenn(PX), Nat.add(Pk.lenn(X), k))) == BL.app(PX, BL.app(X, List.take(&2, U32, post, k))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(PX, BL.app(X, post)), Nat.add(Pk.lenn(PX), Nat.add(Pk.lenn(X), k))), BL.app(PX, List.take(&2, U32, BL.app(X, post), Nat.add(Pk.lenn(X), k))), BL.app(PX, BL.app(X, List.take(&2, U32, post, k))),
    TKA(PX, BL.app(X, post), Nat.add(Pk.lenn(X), k)), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(PX, l), List.take(&2, U32, BL.app(X, post), Nat.add(Pk.lenn(X), k)), BL.app(X, List.take(&2, U32, post, k)), TKA(X, post, k)))

# a NUL field's first k bytes, k below its NUL's place L, are not 0
def NZT(xs: List<&2, U32>, k: Nat, L: Nat, +h: {G.all_nonzero(List.take(&2, U32, xs, L)) == True{} : Bool}, +hk: {Nat.is_lt(L, k) == False{} : Bool}) -> {G.all_nonzero(List.take(&2, U32, xs, k)) == True{} : Bool}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+j:
      match L:
        case 0n:
          Nt.clash.ft({G.all_nonzero(List.take(&2, U32, Con{x, t}, 1n+j)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hk))
        case 1n+(+M):
          +h0 = Arr.BP.and.l(U32.is_ne(x, 0), G.all_nonzero(List.take(&2, U32, t, M)), h)
          +h1 = Arr.BP.and.r(U32.is_ne(x, 0), G.all_nonzero(List.take(&2, U32, t, M)), h)
          Equal.trans(Bool, Bool.and(U32.is_ne(x, 0), G.all_nonzero(List.take(&2, U32, t, j))), Bool.and(True{}, G.all_nonzero(List.take(&2, U32, t, j))), True{},
            Equal.cong(Bool, Bool, b => Bool.and(b, G.all_nonzero(List.take(&2, U32, t, j))), U32.is_ne(x, 0), True{}, h0), NZT(t, j, M, h1, hk))

# a take of bytes is bytes
def BYT(xs: List<&2, U32>, k: Nat, +h: {Sp.is_bytes(xs) == True{} : Bool}) -> {Sp.is_bytes(List.take(&2, U32, xs, k)) == True{} : Bool}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+j:
      +h0 = Arr.BP.and.l(U32.is_lt(x, 256), Sp.is_bytes(t), h)
      +h1 = Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(t), h)
      Equal.trans(Bool, Bool.and(U32.is_lt(x, 256), Sp.is_bytes(List.take(&2, U32, t, j))), Bool.and(True{}, Sp.is_bytes(List.take(&2, U32, t, j))), True{},
        Equal.cong(Bool, Bool, b => Bool.and(b, Sp.is_bytes(List.take(&2, U32, t, j))), U32.is_lt(x, 256), True{}, h0), BYT(t, j, h1))

# Dispatcher helpers
# ------------------

# an HQ moved along an equation of the reads
def HQX(-a: Array<U32>, -r1: Array<U32> & U32, -r2: Array<U32> & U32, +N: Nat, +Qt: Nat, +e: {r1 == r2 : Array<U32> & U32}, +s: HQ(a, r2, N, Qt)) -> HQ(a, r1, N, Qt):
  match s:
    case (+q, +r):
      match r:
        case (+eq, +rr):
          (q, (Equal.trans(Array<U32> & U32, r1, r2, (a, q), e, eq), rr))

# a field that is not empty is one FLG says is there
def ON.e(b: Bool, +xs: List<&2, U32>, +h: {G.extra_ok.if(xs, b) == True{} : Bool}, +hne: {Nat.is_lt(0n, Pk.lenn(xs)) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      match xs:
        case Nil{}:
          Nt.clash.ft({False{} == True{} : Bool}, hne)
        case Con{+x, +t}:
          Nt.clash.ft({False{} == True{} : Bool}, h)

def ON.z(b: Bool, +xs: List<&2, U32>, +h: {G.zstr_ok.if(xs, b) == True{} : Bool}, +hne: {Nat.is_lt(0n, Pk.lenn(xs)) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      match xs:
        case Nil{}:
          Nt.clash.ft({False{} == True{} : Bool}, hne)
        case Con{+x, +t}:
          Nt.clash.ft({False{} == True{} : Bool}, h)

def ON.h(b: Bool, +hdr: List<&2, U32>, +xs: List<&2, U32>, +h: {G.hcrc_ok.if(hdr, xs, b) == True{} : Bool}, +hne: {Nat.is_lt(0n, Pk.lenn(xs)) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      match xs:
        case Nil{}:
          Nt.clash.ft({False{} == True{} : Bool}, hne)
        case Con{+x, +t}:
          Nt.clash.ft({False{} == True{} : Bool}, h)

# FHCRC's field equal to two bytes has two
def C16(+c16: List<&2, U32>, +a: U32, +b: U32, +h: {G.bytes_eq(c16, [a, b]) == True{} : Bool}) -> {Pk.lenn(c16) == 2n : Nat}:
  match c16:
    case Nil{}:
      Nt.clash.ft({0n == 2n : Nat}, h)
    case Con{+c0, +t}:
      match t:
        case Nil{}:
          Nt.clash.ft({1n == 2n : Nat}, Equal.trans(Bool, False{}, Bool.and(U32.is_eq(c0, a), False{}), True{}, Equal.sym(Bool, Bool.and(U32.is_eq(c0, a), False{}), False{}, Nt.andF(U32.is_eq(c0, a))), h))
        case Con{+c1, +t2}:
          match t2:
            case Nil{}:
              {==}
            case Con{+c2, +t3}:
              Nt.clash.ft({3n+Pk.lenn(t3) == 2n : Nat}, Equal.trans(Bool, False{}, Bool.and(U32.is_eq(c0, a), Bool.and(U32.is_eq(c1, b), False{})), True{},
                Equal.sym(Bool, Bool.and(U32.is_eq(c0, a), Bool.and(U32.is_eq(c1, b), False{})), False{}, Equal.trans(Bool, Bool.and(U32.is_eq(c0, a), Bool.and(U32.is_eq(c1, b), False{})), Bool.and(U32.is_eq(c0, a), False{}), False{}, Equal.cong(Bool, Bool, x => Bool.and(U32.is_eq(c0, a), x), Bool.and(U32.is_eq(c1, b), False{}), False{}, Nt.andF(U32.is_eq(c1, b))), Nt.andF(U32.is_eq(c0, a)))), h))

# a prefix is no longer than the list
def GEA(+X: List<&2, U32>, +Y: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(BL.app(X, Y)), Pk.lenn(X)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(BL.app(X, Y)), Pk.lenn(X)), Nat.is_lt(Nat.add(Pk.lenn(X), Pk.lenn(Y)), Pk.lenn(X)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Pk.lenn(X)), Pk.lenn(BL.app(X, Y)), Nat.add(Pk.lenn(X), Pk.lenn(Y)), Lk.lenn.app(X, Y)), GER(Pk.lenn(X), Pk.lenn(Y), Pk.lenn(X), Pk.lt.irrefl(Pk.lenn(X))))

# a < z < a + b: b is not 0
def NE0(+a: Nat, +z: Nat, +b: Nat, +h1: {Nat.is_lt(a, z) == True{} : Bool}, +h2: {Nat.is_lt(z, Nat.add(a, b)) == True{} : Bool}) -> {Nat.is_lt(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      +h3 = Equal.trans(Bool, Nat.is_lt(z, a), Nat.is_lt(z, Nat.add(a, 0n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(z, x), a, Nat.add(a, 0n), Equal.sym(Nat, Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a))), h2)
      Nt.clash.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, z), True{}, Equal.sym(Bool, Nat.is_lt(a, z), False{}, Nt.le.nlt(z, a, Nt.lt.le1(z, a, h3))), h1))
    case 1n+c:
      {==}

# k < M: M - 1 is not below k
def SUB1(+k: Nat, +M: Nat, +h: {Nat.is_lt(k, M) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(M, 1n), k) == False{} : Bool}:
  match M:
    case 0n:
      Nt.lt0.no({Nat.is_lt(Nat.sub(0n, 1n), k) == False{} : Bool}, k, h)
    case 1n+(+m):
      Equal.trans(Bool, Nat.is_lt(Nat.sub(m, 0n), k), Nat.is_lt(m, k), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, k), Nat.sub(m, 0n), m, Lk.sub0(m)), Nt.le.nlt(k, m, h))

# room: |z| + 15 < B gives |z| + 8 < B, and |W| + 4 <= |z| gives |W| + 14 < B
def L15(+Z: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(Z, 15n), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Z, 8n), B) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(Z, 8n), Nat.add(Z, 15n), B, Nt.lt.addl(Z, 8n, 15n, {==}), h)

def W14(+Wl: Nat, +Z: Nat, +B: Nat, +h4: {Nat.is_lt(Z, Nat.add(Wl, 4n)) == False{} : Bool}, +h: {Nat.is_lt(Nat.add(Z, 15n), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Wl, 14n), B) == True{} : Bool}:
  +a = Nt.add.le.l(Nat.add(Wl, 4n), Z, 10n, Nt.nlt.le(Nat.add(Wl, 4n), Z, h4))
  +b = Nt.le.rw(Nat.add(Wl, 14n), Nat.add(Nat.add(Wl, 4n), 10n), Nat.add(Z, 10n), Equal.sym(Nat, Nat.add(Nat.add(Wl, 4n), 10n), Nat.add(Wl, 14n), Arr.C4.Nat.add_assoc(Wl, 4n, 10n)), a)
  Nt.le.lt(Nat.add(Wl, 14n), Nat.add(Z, 10n), B, b, Arr.BP.lt.trans(Nat.add(Z, 10n), Nat.add(Z, 15n), B, Nt.lt.addl(Z, 10n, 15n, {==}), h))

# k < M: M is not 0
def POS(+k: Nat, +M: Nat, +h: {Nat.is_lt(k, M) == True{} : Bool}) -> {Nat.is_lt(0n, M) == True{} : Bool}:
  match M:
    case 0n:
      Nt.lt0.no({Nat.is_lt(0n, 0n) == True{} : Bool}, k, h)
    case 1n+m:
      {==}

# a < z, z <= a + 1: z is a + 1
def EQ1(+a: Nat, +z: Nat, +h1: {Nat.is_lt(a, z) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(a, 1n), z) == False{} : Bool}) -> {z == Nat.add(a, 1n) : Nat}:
  +e = Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a, Arr.C4.Nat.add_succ(a, 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a)))
  +g = Equal.trans(Bool, Nat.is_lt(1n+a, z), Nat.is_lt(Nat.add(a, 1n), z), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, z), 1n+a, Nat.add(a, 1n), Equal.sym(Nat, Nat.add(a, 1n), 1n+a, e)), h2)
  Equal.trans(Nat, z, 1n+a, Nat.add(a, 1n), Nt.antisym(z, 1n+a, Nt.le.nlt(1n+a, z, h1), g), Equal.sym(Nat, Nat.add(a, 1n), 1n+a, e))

# a + 1 < z: a + 2 <= z
def GE2(+a: Nat, +z: Nat, +h: {Nat.is_lt(Nat.add(a, 1n), z) == True{} : Bool}) -> {Nat.is_lt(z, Nat.add(a, 2n)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(z, Nat.add(a, 2n)), Nat.is_lt(z, 1n+Nat.add(a, 1n)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(z, x), Nat.add(a, 2n), 1n+Nat.add(a, 1n), Arr.C4.Nat.add_succ(a, 1n)), Nt.le.nlt(1n+Nat.add(a, 1n), z, h))

# Window shapes: z the first |z| bytes of PX ++ X ++ post
def RE(+z: List<&2, U32>, +P: List<&2, U32>, +X: List<&2, U32>, +post: List<&2, U32>, +hz: {z == List.take(&2, U32, BL.app(P, BL.app(X, post)), Pk.lenn(z)) : List<&2, U32>}) -> {z == List.take(&2, U32, BL.app(BL.app(P, X), post), Pk.lenn(z)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, z, List.take(&2, U32, BL.app(P, BL.app(X, post)), Pk.lenn(z)), List.take(&2, U32, BL.app(BL.app(P, X), post), Pk.lenn(z)), hz, Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, Pk.lenn(z)), BL.app(P, BL.app(X, post)), BL.app(BL.app(P, X), post), Equal.sym(List<&2, U32>, BL.app(BL.app(P, X), post), BL.app(P, BL.app(X, post)), Lk.app.assoc(P, X, post))))

# the field X wholly in the window
def WFULL(+z: List<&2, U32>, +P: List<&2, U32>, +X: List<&2, U32>, +post: List<&2, U32>, +hz: {z == List.take(&2, U32, BL.app(P, BL.app(X, post)), Pk.lenn(z)) : List<&2, U32>}, +g: {Nat.is_lt(Pk.lenn(z), Pk.lenn(BL.app(P, X))) == False{} : Bool}) -> {z == BL.app(P, BL.app(X, List.take(&2, U32, post, Nat.sub(Pk.lenn(z), Pk.lenn(BL.app(P, X)))))) : List<&2, U32>}:
  +k = Nat.sub(Pk.lenn(z), Pk.lenn(BL.app(P, X)))
  +ek = Equal.trans(Nat, Pk.lenn(z), Nat.add(Pk.lenn(BL.app(P, X)), k), Nat.add(Pk.lenn(P), Nat.add(Pk.lenn(X), k)), Equal.sym(Nat, Nat.add(Pk.lenn(BL.app(P, X)), k), Pk.lenn(z), DM.add_sub(Pk.lenn(BL.app(P, X)), Pk.lenn(z), g)),
    Equal.trans(Nat, Nat.add(Pk.lenn(BL.app(P, X)), k), Nat.add(Nat.add(Pk.lenn(P), Pk.lenn(X)), k), Nat.add(Pk.lenn(P), Nat.add(Pk.lenn(X), k)), Equal.cong(Nat, Nat, x => Nat.add(x, k), Pk.lenn(BL.app(P, X)), Nat.add(Pk.lenn(P), Pk.lenn(X)), Lk.lenn.app(P, X)), Arr.C4.Nat.add_assoc(Pk.lenn(P), Pk.lenn(X), k)))
  Equal.trans(List<&2, U32>, z, List.take(&2, U32, BL.app(P, BL.app(X, post)), Pk.lenn(z)), BL.app(P, BL.app(X, List.take(&2, U32, post, k))), hz,
    Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(P, BL.app(X, post)), Pk.lenn(z)), List.take(&2, U32, BL.app(P, BL.app(X, post)), Nat.add(Pk.lenn(P), Nat.add(Pk.lenn(X), k))), BL.app(P, BL.app(X, List.take(&2, U32, post, k))),
      Equal.cong(Nat, List<&2, U32>, j => List.take(&2, U32, BL.app(P, BL.app(X, post)), j), Pk.lenn(z), Nat.add(Pk.lenn(P), Nat.add(Pk.lenn(X), k)), ek), FULL(P, X, post, k)))

# the window ends inside the field X: its first k bytes, k below |X|
def WK(+z: List<&2, U32>, +P: List<&2, U32>, +X: List<&2, U32>, +g: {Nat.is_lt(Pk.lenn(z), Pk.lenn(P)) == False{} : Bool}, +e: {Nat.is_lt(Pk.lenn(z), Pk.lenn(BL.app(P, X))) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(Pk.lenn(z), Pk.lenn(P)), Pk.lenn(X)) == True{} : Bool}:
  +k = Nat.sub(Pk.lenn(z), Pk.lenn(P))
  +ek = DM.add_sub(Pk.lenn(P), Pk.lenn(z), g)
  Nt.lt.addl.inv(Pk.lenn(P), k, Pk.lenn(X), Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(P), k), Nat.add(Pk.lenn(P), Pk.lenn(X))), Nat.is_lt(Pk.lenn(z), Pk.lenn(BL.app(P, X))), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(P), k), Nat.add(Pk.lenn(P), Pk.lenn(X))), Nat.is_lt(Pk.lenn(z), Nat.add(Pk.lenn(P), Pk.lenn(X))), Nat.is_lt(Pk.lenn(z), Pk.lenn(BL.app(P, X))),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(Pk.lenn(P), Pk.lenn(X))), Nat.add(Pk.lenn(P), k), Pk.lenn(z), ek),
      Equal.cong(Nat, Bool, x => Nat.is_lt(Pk.lenn(z), x), Nat.add(Pk.lenn(P), Pk.lenn(X)), Pk.lenn(BL.app(P, X)), Equal.sym(Nat, Pk.lenn(BL.app(P, X)), Nat.add(Pk.lenn(P), Pk.lenn(X)), Lk.lenn.app(P, X)))), e))

def WCUT(+z: List<&2, U32>, +P: List<&2, U32>, +X: List<&2, U32>, +post: List<&2, U32>, +hz: {z == List.take(&2, U32, BL.app(P, BL.app(X, post)), Pk.lenn(z)) : List<&2, U32>}, +g: {Nat.is_lt(Pk.lenn(z), Pk.lenn(P)) == False{} : Bool}, +e: {Nat.is_lt(Pk.lenn(z), Pk.lenn(BL.app(P, X))) == True{} : Bool}) -> {z == BL.app(P, List.take(&2, U32, X, Nat.sub(Pk.lenn(z), Pk.lenn(P)))) : List<&2, U32>}:
  +k = Nat.sub(Pk.lenn(z), Pk.lenn(P))
  +hkt = WK(z, P, X, g, e)
  Equal.trans(List<&2, U32>, z, List.take(&2, U32, BL.app(P, BL.app(X, post)), Pk.lenn(z)), BL.app(P, List.take(&2, U32, X, k)), hz,
    Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(P, BL.app(X, post)), Pk.lenn(z)), List.take(&2, U32, BL.app(P, BL.app(X, post)), Nat.add(Pk.lenn(P), k)), BL.app(P, List.take(&2, U32, X, k)),
      Equal.cong(Nat, List<&2, U32>, j => List.take(&2, U32, BL.app(P, BL.app(X, post)), j), Pk.lenn(z), Nat.add(Pk.lenn(P), k), Equal.sym(Nat, Nat.add(Pk.lenn(P), k), Pk.lenn(z), DM.add_sub(Pk.lenn(P), Pk.lenn(z), g))),
      CUT(P, X, post, k, Nt.le.nlt(k, Pk.lenn(X), Nt.lt.le1(k, Pk.lenn(X), hkt)))))
