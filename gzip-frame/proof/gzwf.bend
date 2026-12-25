# Multi-member gzip, part 15: no member where one must start (PROOF-PLAN.md
# in gralha-deflate, "Multi-member gzip"). Bytes t at w that do not begin
# a member as the decoder checks it (hd_ok false: SPEC.bend's ids_ok false,
# fewer than two bytes reading as zeros past the end; or ID1 ID2 then a CM
# other than 8 or a FLG with a reserved bit set) fail magic_at (MAGF): its
# 16-bit word 35615 would make t's first bytes 31 and 139, its third and
# fourth bytes are CM and FLG (bytes, so their own values). So no bytes, or
# members then such bytes, are GzBadData: at 0 (decode_verified's magic)
# or where dm's first pass reaches them (gzwe's walk over Members).
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../head.bend as Gzh
import ./gch1.bend as H1
import ./gch2.bend as H2
import ./gch4.bend as Gh4
import ./gzt.bend as Gt
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/bytes.bend as By
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# a word's low byte, as a word
def A255(+x: U32) -> {U32.and(x, 255) == By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}:
  Equal.trans(U32, U32.and(x, 255), U32.and(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 255), By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)),
    Equal.cong(U32, U32, u => U32.and(u, 255), x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), By.split(x)),
    By.get0(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)))

# a byte x whose (masked) low byte is c is c
def BYV(+x: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}, +c: Word(8n), +h: {By.byte0(U32.and(x, 255)) == c : Word(8n)}) -> {x == By.b4(c, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}:
  Equal.trans(U32, x, U32.and(x, 255), By.b4(c, Word.zero(8n), Word.zero(8n), Word.zero(8n)),
    Equal.sym(U32, U32.and(x, 255), x, Nt.M255(x, hx)),
    Equal.trans(U32, U32.and(x, 255), By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(c, Word.zero(8n), Word.zero(8n), Word.zero(8n)),
      A255(x),
      Equal.cong(Word(8n), U32, b => By.b4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.byte0(x), c,
        Equal.trans(Word(8n), By.byte0(x), By.byte0(U32.and(x, 255)), c, Equal.sym(Word(8n), By.byte0(U32.and(x, 255)), By.byte0(x), Gt.b0m(x)), h))))

# the magic's two bytes of t, if its word is 35615, are ID1 ID2
def MB.t(-A: Type, +t: List<&2, U32>, +hb: {Sp.is_bytes(t) == True{} : Bool}, +hid: {G.ids_ok(t) == False{} : Bool}, +hv: {By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)) == 35615 : U32}) -> A:
  match t:
    case Nil{}:
      Nt.clash.ft(A, Equal.sym(Bool, U32.is_eq(By.b4(By.byte0(0), By.byte0(0), Word.zero(8n), Word.zero(8n)), 0), U32.is_eq(35615, 0), Equal.cong(U32, Bool, u => U32.is_eq(u, 0), By.b4(By.byte0(0), By.byte0(0), Word.zero(8n), Word.zero(8n)), 35615, hv)))
    case Con{+x, +r}:
      match r:
        case Nil{}:
          +V = By.b4(By.byte0(U32.and(x, 255)), By.byte0(0), Word.zero(8n), Word.zero(8n))
          +e1 = Equal.trans(Word(8n), By.byte0(0), By.byte1(V), By.byte1(35615), Equal.sym(Word(8n), By.byte1(V), By.byte0(0), By.byte1_b4(By.byte0(U32.and(x, 255)), By.byte0(0), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), u => By.byte1(u), V, 35615, hv))
          Nt.clash.ft(A, Equal.sym(Bool, U32.is_eq(By.b4(By.byte0(0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0), U32.is_eq(By.b4(By.byte1(35615), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0), Equal.cong(Word(8n), Bool, b => U32.is_eq(By.b4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0), By.byte0(0), By.byte1(35615), e1)))
        case Con{+y, +s}:
          +V = By.b4(By.byte0(U32.and(x, 255)), By.byte0(U32.and(y, 255)), Word.zero(8n), Word.zero(8n))
          +hx = Arr.BP.and.l(U32.is_lt(x, 256), Sp.is_bytes(Con{y, s}), hb)
          +hy = Arr.BP.and.l(U32.is_lt(y, 256), Sp.is_bytes(s), Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(Con{y, s}), hb))
          +e0 = Equal.trans(Word(8n), By.byte0(U32.and(x, 255)), By.byte0(V), By.byte0(35615), Equal.sym(Word(8n), By.byte0(V), By.byte0(U32.and(x, 255)), By.byte0_b4(By.byte0(U32.and(x, 255)), By.byte0(U32.and(y, 255)), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), u => By.byte0(u), V, 35615, hv))
          +e1 = Equal.trans(Word(8n), By.byte0(U32.and(y, 255)), By.byte1(V), By.byte1(35615), Equal.sym(Word(8n), By.byte1(V), By.byte0(U32.and(y, 255)), By.byte1_b4(By.byte0(U32.and(x, 255)), By.byte0(U32.and(y, 255)), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), u => By.byte1(u), V, 35615, hv))
          +ex = BYV(x, hx, By.byte0(35615), e0)
          +ey = BYV(y, hy, By.byte1(35615), e1)
          +ok = Equal.trans(Bool, Bool.and(U32.is_eq(x, 31), U32.is_eq(y, 139)), U32.is_eq(y, 139), True{},
            Equal.cong(U32, Bool, u => Bool.and(U32.is_eq(u, 31), U32.is_eq(y, 139)), x, By.b4(By.byte0(35615), Word.zero(8n), Word.zero(8n), Word.zero(8n)), ex),
            Equal.cong(U32, Bool, u => U32.is_eq(u, 139), y, By.b4(By.byte1(35615), Word.zero(8n), Word.zero(8n), Word.zero(8n)), ey))
          Nt.clash.ft(A, Equal.trans(Bool, False{}, Bool.and(U32.is_eq(x, 31), U32.is_eq(y, 139)), True{}, Equal.sym(Bool, Bool.and(U32.is_eq(x, 31), U32.is_eq(y, 139)), False{}, hid), ok))

def MB.go(b: Bool, +t: List<&2, U32>, +hb: {Sp.is_bytes(t) == True{} : Bool}, +hid: {G.ids_ok(t) == False{} : Bool}, +he: {U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      MB.t({True{} == False{} : Bool}, t, hb, hid, Nt.ueq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615, he))

# A member's start as the decoder checks it (Gzh.gz_head): ID1 ID2, CM 8,
# FLG's reserved bits clear. hd_cf: CM and FLG, when t has them (a shorter
# t: True); hd_ok: both. Bytes t with hd_ok(t) False are SPEC.bend's Stray
# (ids_ok False: IDH) or BadHeader's (BHH).
def hd_cf(t: List<&2, U32>) -> Bool:
  match t:
    case Nil{}:
      True{}
    case Con{x, r}:
      match r:
        case Nil{}:
          True{}
        case Con{y, s}:
          match s:
            case Nil{}:
              True{}
            case Con{c, u}:
              match u:
                case Nil{}:
                  True{}
                case Con{f, v}:
                  Bool.and(U32.is_eq(c, 8), U32.is_lt(f, 32))

def hd_ok(+t: List<&2, U32>) -> Bool:
  Bool.and(G.ids_ok(t), hd_cf(t))

# Exported: SPEC.bend's Stray bytes fail hd_ok
def IDH(+t: List<&2, U32>, +h: {G.ids_ok(t) == False{} : Bool}) -> {hd_ok(t) == False{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.and(b, hd_cf(t)), G.ids_ok(t), False{}, h)

# Exported: BadHeader's bytes fail hd_ok
def BHH(+t: List<&2, U32>, +cm: U32, +flg: U32, +rest: List<&2, U32>, +ht: {t == List.append(&2, U32, [31, 139, cm, flg], rest) : List<&2, U32>}, +bad: {Bool.and(U32.is_eq(cm, 8), U32.is_lt(flg, 32)) == False{} : Bool}) -> {hd_ok(t) == False{} : Bool}:
  Equal.trans(Bool, hd_ok(t), hd_ok(List.append(&2, U32, [31, 139, cm, flg], rest)), False{}, Equal.cong(List<&2, U32>, Bool, l => hd_ok(l), t, List.append(&2, U32, [31, 139, cm, flg], rest), ht), bad)

# a conjunction whose second part is False
def ANDF(a: Bool, +b: Bool, +h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

# t's first four bytes, as gz_head sees them (zeros past t's end), fail
# when CM or FLG does (t, bytes, has all four)
def HC(+t: List<&2, U32>, +hb: {Sp.is_bytes(t) == True{} : Bool}, +hcf: {hd_cf(t) == False{} : Bool}) -> {Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32))) == False{} : Bool}:
  match t:
    case Nil{}:
      Nt.clash.ft({Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32))) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hcf))
    case Con{+x, +r}:
      match r:
        case Nil{}:
          Nt.clash.ft({Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32))) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hcf))
        case Con{+y, +s}:
          match s:
            case Nil{}:
              Nt.clash.ft({Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32))) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hcf))
            case Con{+c, +u}:
              match u:
                case Nil{}:
                  Nt.clash.ft({Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32))) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hcf))
                case Con{+f, +v}:
                  +hr2 = Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(Con{y, Con{c, Con{f, v}}}), hb)
                  +hr3 = Arr.BP.and.r(U32.is_lt(y, 256), Sp.is_bytes(Con{c, Con{f, v}}), hr2)
                  +hc = Arr.BP.and.l(U32.is_lt(c, 256), Sp.is_bytes(Con{f, v}), hr3)
                  +hf = Arr.BP.and.l(U32.is_lt(f, 256), Sp.is_bytes(v), Arr.BP.and.r(U32.is_lt(c, 256), Sp.is_bytes(Con{f, v}), hr3))
                  +ec = BYV(c, hc, By.byte0(U32.and(c, 255)), {==})
                  +ef = BYV(f, hf, By.byte0(U32.and(f, 255)), {==})
                  +V2 = By.b4(By.byte0(U32.and(x, 255)), By.byte0(U32.and(y, 255)), Word.zero(8n), Word.zero(8n))
                  +ein = Equal.trans(Bool, Bool.and(U32.is_eq(By.b4(By.byte0(U32.and(c, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(U32.and(f, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32)), Bool.and(U32.is_eq(c, 8), U32.is_lt(By.b4(By.byte0(U32.and(f, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32)), False{},
                    Equal.cong(U32, Bool, w => Bool.and(U32.is_eq(w, 8), U32.is_lt(By.b4(By.byte0(U32.and(f, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32)), By.b4(By.byte0(U32.and(c, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), c, Equal.sym(U32, c, By.b4(By.byte0(U32.and(c, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), ec)),
                    Equal.trans(Bool, Bool.and(U32.is_eq(c, 8), U32.is_lt(By.b4(By.byte0(U32.and(f, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32)), Bool.and(U32.is_eq(c, 8), U32.is_lt(f, 32)), False{},
                      Equal.cong(U32, Bool, w => Bool.and(U32.is_eq(c, 8), U32.is_lt(w, 32)), By.b4(By.byte0(U32.and(f, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), f, Equal.sym(U32, f, By.b4(By.byte0(U32.and(f, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), ef)),
                      hcf))
                  ANDF(U32.is_eq(V2, 35615), Bool.and(U32.is_eq(By.b4(By.byte0(U32.and(c, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(U32.and(f, 255)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32)), ein)

def HB.go(b: Bool, +t: List<&2, U32>, +hb: {Sp.is_bytes(t) == True{} : Bool}, +hid: {hd_ok(t) == False{} : Bool}, +he: {G.ids_ok(t) == b : Bool}) -> {Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32))) == False{} : Bool}:
  match b:
    case False{}:
      Equal.cong(Bool, Bool, x => Bool.and(x, Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32))), U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), False{}, MB.go(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), t, hb, he, {==}))
    case True{}:
      HC(t, hb, Equal.trans(Bool, hd_cf(t), Bool.and(G.ids_ok(t), hd_cf(t)), False{}, Equal.cong(Bool, Bool, x => Bool.and(x, hd_cf(t)), True{}, G.ids_ok(t), Equal.sym(Bool, G.ids_ok(t), True{}, he)), hid))

# Exported: t at w, bytes that do not begin a member (hd_ok False: not ID1
# ID2, or a bad CM or FLG), fail the decoder's check (magic_at)
def MAGF(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +t: List<&2, U32>, +hz: {z == BL.app(W, t) : List<&2, U32>}, +hb: {Sp.is_bytes(t) == True{} : Bool}, +hid: {hd_ok(t) == False{} : Bool}) -> {Gzh.magic_at(H2.AZ(d, z), w) == (H2.AZ(d, z), False{}) : Array<U32> & Bool}:
  +b0 = By.byte0(Lk.at(t, 0n))
  +b1 = By.byte0(Lk.at(t, 1n))
  +b2 = By.byte0(Lk.at(t, 2n))
  +b3 = By.byte0(Lk.at(t, 3n))
  +B4 = By.b4(b0, b1, b2, b3)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gzh.gz_head(r), Words.le32_at(H2.AZ(d, z), w), (H2.AZ(d, z), B4), H2.LE(d, hd, h2, z, hL, W, t, hz, w, hw))
  +ea = Equal.cong(U32, Array<U32> & Bool, u => (H2.AZ(d, z), Bool.and(U32.is_eq(u, 35615), Bool.and(U32.is_eq(U32.and(U32.shrn(B4, 16n), 255), 8), U32.is_lt(U32.and(U32.shrn(B4, 24n), 255), 32)))), U32.and(B4, 65535), By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), H1.AND16(b0, b1, b2, b3))
  +eb = Equal.cong(U32, Array<U32> & Bool, u => (H2.AZ(d, z), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(u, 8), U32.is_lt(U32.and(U32.shrn(B4, 24n), 255), 32)))), U32.and(U32.shrn(B4, 16n), 255), By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get2(b0, b1, b2, b3))
  +ec = Equal.cong(U32, Array<U32> & Bool, u => (H2.AZ(d, z), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(u, 32)))), U32.and(U32.shrn(B4, 24n), 255), By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get3(b0, b1, b2, b3))
  +ed = Equal.cong(Bool, Array<U32> & Bool, x => (H2.AZ(d, z), x), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32))), False{}, HB.go(G.ids_ok(t), t, hb, hid, {==}))
  Equal.trans(Array<U32> & Bool, Gzh.magic_at(H2.AZ(d, z), w), Gzh.gz_head((H2.AZ(d, z), B4)), (H2.AZ(d, z), False{}), e1,
    Equal.trans(Array<U32> & Bool, Gzh.gz_head((H2.AZ(d, z), B4)), (H2.AZ(d, z), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(U32.and(U32.shrn(B4, 16n), 255), 8), U32.is_lt(U32.and(U32.shrn(B4, 24n), 255), 32)))), (H2.AZ(d, z), False{}), ea,
      Equal.trans(Array<U32> & Bool, (H2.AZ(d, z), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(U32.and(U32.shrn(B4, 16n), 255), 8), U32.is_lt(U32.and(U32.shrn(B4, 24n), 255), 32)))), (H2.AZ(d, z), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(U32.and(U32.shrn(B4, 24n), 255), 32)))), (H2.AZ(d, z), False{}), eb,
        Equal.trans(Array<U32> & Bool, (H2.AZ(d, z), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(U32.and(U32.shrn(B4, 24n), 255), 32)))), (H2.AZ(d, z), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 0n)), By.byte0(Lk.at(t, 1n)), Word.zero(8n), Word.zero(8n)), 35615), Bool.and(U32.is_eq(By.b4(By.byte0(Lk.at(t, 2n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8), U32.is_lt(By.b4(By.byte0(Lk.at(t, 3n)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 32)))), (H2.AZ(d, z), False{}), ec, ed))))

# the bytes after W, of bytes z
def IBR(+z: List<&2, U32>, +W: List<&2, U32>, +t: List<&2, U32>, +hz: {z == BL.app(W, t) : List<&2, U32>}, +isb: {Sp.is_bytes(z) == True{} : Bool}) -> {Sp.is_bytes(t) == True{} : Bool}:
  Gh4.IAR(W, t, Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, W, t)), Sp.is_bytes(z), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, W, t), z, Equal.trans(List<&2, U32>, List.append(&2, U32, W, t), BL.app(W, t), z, Gh4.LA(W, t), Equal.sym(List<&2, U32>, z, BL.app(W, t), hz))), isb))
