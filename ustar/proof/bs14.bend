# head_spec, part 14: block pieces. A U32 & 511 is the Nat mod 512 (MOD:
# the low bits of a word, DEC/LO), a clipped id's strict field (CLIP),
# Hd.block from its pieces' equations (BLKG, printed by gen_blkg2.py: a
# chain of congs over BLK).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Nx
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./cf2.bend as C2
import ./bs2.bend as B2
import ./bs3.bend as B3
import ./bs4.bend as B4
import ./bs6.bend as B6
import ./bs7.bend as B7
import ./bs8.bend as B8
import ./bs10.bend as B10
import ./bs12.bend as B12
import ./bs13.bend as B13

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# the low j bits of a word
# ------------------------

# j ones, then zeros
def mk(n: Nat, j: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+(+p):
      match j:
        case 0n:
          WCon{False{}, mk(p, 0n)}
        case 1n+(+q):
          WCon{True{}, mk(p, q)}

# the bits past the low j
def hi(n: Nat, j: Nat, w: Word(n)) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+p):
      match j:
        case 0n:
          Word.to_nat(1n+p, w)
        case 1n+(+q):
          match w:
            case WCon{b, t}:
              hi(p, q, t)

def UP0(k: Nat) -> {Arr.C4.Nat.up(k, 0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, 0n), 0n, UP0(p))

def DBA(x: Nat, +y: Nat) -> {Nat.double(Nat.add(x, y)) == Nat.add(Nat.double(x), Nat.double(y)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 2n+z, Nat.double(Nat.add(p, y)), Nat.add(Nat.double(p), Nat.double(y)), DBA(p, y))

def Z(n: Nat, +w: Word(n)) -> {Word.to_nat(n, Word.and(n, w, mk(n, 0n))) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          +A = Word.and(p, t, mk(p, 0n))
          Equal.trans(Nat, Word.to_nat(1n+p, WCon{Bool.and(b, False{}), A}), Word.to_nat(1n+p, WCon{False{}, A}), 0n,
            Equal.cong(Bool, Nat, z => Word.to_nat(1n+p, WCon{z, A}), Bool.and(b, False{}), False{}, Nt.andF(b)),
            Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, A), 0n, Z(p, t)))

# the step of DEC, from its hypothesis for the bits after the first
def DECc(+p: Nat, +q: Nat, +t: Word(p), +ih: {Word.to_nat(p, t) == Nat.add(Arr.C4.Nat.up(q, hi(p, q, t)), Word.to_nat(p, Word.and(p, t, mk(p, q)))) : Nat}) -> {Nat.double(Word.to_nat(p, t)) == Nat.add(Nat.double(Arr.C4.Nat.up(q, hi(p, q, t))), Nat.double(Word.to_nat(p, Word.and(p, t, mk(p, q))))) : Nat}:
  +H = Arr.C4.Nat.up(q, hi(p, q, t))
  +A = Word.to_nat(p, Word.and(p, t, mk(p, q)))
  Equal.trans(Nat, Nat.double(Word.to_nat(p, t)), Nat.double(Nat.add(H, A)), Nat.add(Nat.double(H), Nat.double(A)), Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, t), Nat.add(H, A), ih), DBA(H, A))

def DEC(n: Nat, j: Nat, +w: Word(n)) -> {Word.to_nat(n, w) == Nat.add(Arr.C4.Nat.up(j, hi(n, j, w)), Word.to_nat(n, Word.and(n, w, mk(n, j)))) : Nat}:
  match n j:
    case 0n j:
      Equal.sym(Nat, Nat.add(Arr.C4.Nat.up(j, 0n), 0n), 0n, Equal.cong(Nat, Nat, z => Nat.add(z, 0n), Arr.C4.Nat.up(j, 0n), 0n, UP0(j)))
    case 1n+(+p) 0n:
      +X = Word.to_nat(1n+p, w)
      Equal.sym(Nat, Nat.add(X, Word.to_nat(1n+p, Word.and(1n+p, w, mk(1n+p, 0n)))), X,
        Equal.trans(Nat, Nat.add(X, Word.to_nat(1n+p, Word.and(1n+p, w, mk(1n+p, 0n)))), Nat.add(X, 0n), X, Equal.cong(Nat, Nat, z => Nat.add(X, z), Word.to_nat(1n+p, Word.and(1n+p, w, mk(1n+p, 0n))), 0n, Z(1n+p, w)), Arr.C4.Nat.add_zero(X)))
    case 1n+(+p) 1n+(+q):
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              DECc(p, q, t, DEC(p, q, t))
            case True{}:
              +H = Arr.C4.Nat.up(q, hi(p, q, t))
              +A = Word.to_nat(p, Word.and(p, t, mk(p, q)))
              Equal.trans(Nat, 1n+Nat.double(Word.to_nat(p, t)), 1n+Nat.add(Nat.double(H), Nat.double(A)), Nat.add(Nat.double(H), 1n+Nat.double(A)), Equal.cong(Nat, Nat, z => 1n+z, Nat.double(Word.to_nat(p, t)), Nat.add(Nat.double(H), Nat.double(A)), DECc(p, q, t, DEC(p, q, t))), Equal.sym(Nat, Nat.add(Nat.double(H), 1n+Nat.double(A)), 1n+Nat.add(Nat.double(H), Nat.double(A)), Arr.C4.Nat.add_succ(Nat.double(H), Nat.double(A))))

def DP(x: Nat, h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.double(x)) == True{} : Bool}:
  match x:
    case 0n:
      Nt.clash.ft({Nat.is_lt(0n, Nat.double(0n)) == True{} : Bool}, h)
    case 1n+(+y):
      {==}

def UPP(q: Nat) -> {Nat.is_lt(0n, Arr.C4.Nat.up(q, 1n)) == True{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      DP(Arr.C4.Nat.up(p, 1n), UPP(p))

def DLT1(A: Nat, X: Nat, h: {Nat.is_lt(A, X) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(A), Nat.double(X)) == True{} : Bool}:
  match A X:
    case a 0n:
      Nt.lt0.no({Nat.is_lt(1n+Nat.double(a), Nat.double(0n)) == True{} : Bool}, a, h)
    case 0n 1n+(+x):
      {==}
    case 1n+(+a) 1n+(+x):
      DLT1(a, x, h)

def LO(n: Nat, j: Nat, +w: Word(n)) -> {Nat.is_lt(Word.to_nat(n, Word.and(n, w, mk(n, j))), Arr.C4.Nat.up(j, 1n)) == True{} : Bool}:
  match n j:
    case 0n j:
      UPP(j)
    case 1n+(+p) 0n:
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), Word.to_nat(1n+p, Word.and(1n+p, w, mk(1n+p, 0n))), 0n, Z(1n+p, w))
    case 1n+(+p) 1n+(+q):
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              +A = Word.to_nat(p, Word.and(p, t, mk(p, q)))
              +X = Arr.C4.Nat.up(q, 1n)
              Equal.trans(Bool, Nat.is_lt(Nat.double(A), Nat.double(X)), Nat.is_lt(A, X), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Nat.double(A), Nat.double(X)), Nat.cmp(A, X), Nt.dbl.cmp(A, X)), LO(p, q, t))
            case True{}:
              DLT1(Word.to_nat(p, Word.and(p, t, mk(p, q))), Arr.C4.Nat.up(q, 1n), LO(p, q, t))

# x & 511 is x mod 512
def MOD(v: U32) -> {U32.to_nat((v .&. 511 : U32)) == Nat.mod(U32.to_nat(v), 512n) : Nat}:
  match v:
    case U32{+x}:
      +H = hi(32n, 9n, x)
      +R = Word.to_nat(32n, Word.and(32n, x, mk(32n, 9n)))
      +hR = LO(32n, 9n, x)
      Equal.sym(Nat, Nat.mod(Word.to_nat(32n, x), 512n), R,
        Equal.trans(Nat, Nat.mod(Word.to_nat(32n, x), 512n), Nat.mod(Nat.add(U64.up(9n, H), R), 512n), R,
          Equal.trans(Nat, Nat.mod(Word.to_nat(32n, x), 512n), Nat.mod(Nat.add(Arr.C4.Nat.up(9n, H), R), 512n), Nat.mod(Nat.add(U64.up(9n, H), R), 512n),
            Equal.cong(Nat, Nat, z => Nat.mod(z, 512n), Word.to_nat(32n, x), Nat.add(Arr.C4.Nat.up(9n, H), R), DEC(32n, 9n, x)),
            Equal.cong(Nat, Nat, z => Nat.mod(Nat.add(z, R), 512n), Arr.C4.Nat.up(9n, H), U64.up(9n, H), Equal.sym(Nat, U64.up(9n, H), Arr.C4.Nat.up(9n, H), Nx.upE(9n, H)))),
          Equal.trans(Nat, Nat.mod.go(Nat.divmod.go(Nat.add(U64.up(9n, H), R), 511n, 0n, 0n)), Nat.mod.go(Nat.divmod.go(R, 511n, Nat.add(H, 0n), 0n)), R,
            Equal.cong(Nat & Nat, Nat, z => Nat.mod.go(z), Nat.divmod.go(Nat.add(U64.up(9n, H), R), 511n, 0n, 0n), Nat.divmod.go(R, 511n, Nat.add(H, 0n), 0n), C2.CYCk(H, R, 0n)),
            Equal.cong(Nat & Nat, Nat, z => Nat.mod.go(z), Nat.divmod.go(R, 511n, Nat.add(H, 0n), 0n), (Nat.add(H, 0n), R), C2.DMS(R, Nat.add(H, 0n), hR)))))

# a clipped id's strict field
def CLc(c: Bool, +v: U32, +ec: {U32.is_lt(v, 262144) == c : Bool}) -> {BL.str_bytes(Hd.f_id_strict(Hd.pick(c, v, 262143))) == U.f_ids(U32.to_nat(v)) : List<&2, U32>}:
  match c:
    case True{}:
      B2.FIDS(v)
    case False{}:
      +R = List.append(&2, U32, List.replicate(U32, 6n, 55), U.SP_NUL())
      +O = U.odig(6n, U32.to_nat(v), U.SP_NUL())
      Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_id_strict(262143)), U.bpick(False{}, O, R), U.f_ids(U32.to_nat(v)), {==},
        Equal.cong(Bool, List<&2, U32>, z => U.bpick(z, O, R), False{}, U.ofits(6n, U32.to_nat(v)), Equal.sym(Bool, U.ofits(6n, U32.to_nat(v)), False{}, Equal.trans(Bool, U.ofits(6n, U32.to_nat(v)), U32.is_lt(v, 262144), False{}, B2.OF6(v), ec))))

def CLIP(+v: U32) -> {BL.str_bytes(Hd.f_id_strict(Hd.pick(U32.is_lt(v, 262144), v, 262143))) == U.f_ids(U32.to_nat(v)) : List<&2, U32>}:
  CLc(U32.is_lt(v, 262144), v, {==})

def BLKG(sp: Hd.Sp, +m: String, +u: String, +g: String, +s: String, +mt: String, +t: U32, +l: String, +un: String, +gn: String, +mj: String, +mn: String, +SP: U.Split, +esp: {B7.spm(sp) == SP : U.Split}, +M: List<&2, U32>, +Uu: List<&2, U32>, +G: List<&2, U32>, +S: List<&2, U32>, +MT: List<&2, U32>, +L: List<&2, U32>, +UN: List<&2, U32>, +GN: List<&2, U32>, +MJ: List<&2, U32>, +MN: List<&2, U32>, +em: {BL.str_bytes(m) == M : List<&2, U32>}, +eu: {BL.str_bytes(u) == Uu : List<&2, U32>}, +eg: {BL.str_bytes(g) == G : List<&2, U32>}, +es: {BL.str_bytes(s) == S : List<&2, U32>}, +emt: {BL.str_bytes(mt) == MT : List<&2, U32>}, +el: {BL.str_bytes(l) == L : List<&2, U32>}, +eun: {BL.str_bytes(un) == UN : List<&2, U32>}, +egn: {BL.str_bytes(gn) == GN : List<&2, U32>}, +emj: {BL.str_bytes(mj) == MJ : List<&2, U32>}, +emn: {BL.str_bytes(mn) == MN : List<&2, U32>}) -> {BL.str_bytes(Hd.block(sp, m, u, g, s, mt, t, l, un, gn, mj, mn)) == U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN) : List<&2, U32>}:
  match sp:
    case Hd.Sp{+f, +p, +n}:
      Equal.trans(List<&2, U32>, BL.str_bytes(Hd.block(Hd.Sp{f, p, n}, m, u, g, s, mt, t, l, un, gn, mj, mn)), U.bsd_block(U.Split{f, BL.str_bytes(p), BL.str_bytes(n)}, BL.str_bytes(m), BL.str_bytes(u), BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), B6.BLK(f, f, n, m, u, g, s, mt, t, l, un, gn, mj, mn, p), Equal.trans(List<&2, U32>, U.bsd_block(U.Split{f, BL.str_bytes(p), BL.str_bytes(n)}, BL.str_bytes(m), BL.str_bytes(u), BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, BL.str_bytes(m), BL.str_bytes(u), BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(U.Split, List<&2, U32>, z => U.bsd_block(z, BL.str_bytes(m), BL.str_bytes(u), BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.Split{f, BL.str_bytes(p), BL.str_bytes(n)}, SP, esp), Equal.trans(List<&2, U32>, U.bsd_block(SP, BL.str_bytes(m), BL.str_bytes(u), BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, BL.str_bytes(u), BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, z, BL.str_bytes(u), BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), BL.str_bytes(m), M, em), Equal.trans(List<&2, U32>, U.bsd_block(SP, M, BL.str_bytes(u), BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, z, BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), BL.str_bytes(u), Uu, eu), Equal.trans(List<&2, U32>, U.bsd_block(SP, M, Uu, BL.str_bytes(g), BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, Uu, z, BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), BL.str_bytes(g), G, eg), Equal.trans(List<&2, U32>, U.bsd_block(SP, M, Uu, G, BL.str_bytes(s), BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, Uu, G, z, BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), BL.str_bytes(s), S, es), Equal.trans(List<&2, U32>, U.bsd_block(SP, M, Uu, G, S, BL.str_bytes(mt), t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, Uu, G, S, z, t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), BL.str_bytes(mt), MT, emt), Equal.trans(List<&2, U32>, U.bsd_block(SP, M, Uu, G, S, MT, t, BL.str_bytes(l), BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, Uu, G, S, MT, t, z, BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), BL.str_bytes(l), L, el), Equal.trans(List<&2, U32>, U.bsd_block(SP, M, Uu, G, S, MT, t, L, BL.str_bytes(un), BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, Uu, G, S, MT, t, L, z, BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), BL.str_bytes(un), UN, eun), Equal.trans(List<&2, U32>, U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, BL.str_bytes(gn), BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, z, BL.str_bytes(mj), BL.str_bytes(mn)), BL.str_bytes(gn), GN, egn), Equal.trans(List<&2, U32>, U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, BL.str_bytes(mj), BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, BL.str_bytes(mn)), U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, MN), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, z, BL.str_bytes(mn)), BL.str_bytes(mj), MJ, emj), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block(SP, M, Uu, G, S, MT, t, L, UN, GN, MJ, z), BL.str_bytes(mn), MN, emn))))))))))))
