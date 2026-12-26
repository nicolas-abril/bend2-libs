# The bytes a drive writes (PAR-PLAN.md 12, task 5a): get_bytes over a
# piece's array toArr(y), with lres's OB (y perfect at depth e, 2 + e < 32,
# the bytes no more than y holds, BA), reads the piece's bytes back, so the
# pieces lround's OU lists (newest first), put out in order as drive.bend's
# oc_onto does over their reverse, give OU's bytes W from the bytes Wb
# before them (OUB), when W is bytes.
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/wdrive.bend as Wd
import ../../../deflate/proof/wget.bend as Wg
import ../../../byte-words/words.bend as Words
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ../drive.bend as Dv
import ./lres.bend as Rs
import ./lround.bend as Lr

# Numbers
# -------

def LTO(j: Nat, k: Nat, +h: {Nat.is_lt(j, 1n+k) == True{} : Bool}, +ne: {Nat.is_eq(j, k) == False{} : Bool}) -> {Nat.is_lt(j, k) == True{} : Bool}:
  match j k:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, ne)
    case 0n 1n+k:
      {==}
    case 1n+j 0n:
      Nt.nolt0({Nat.is_lt(1n+j, 0n) == True{} : Bool}, j, h)
    case 1n+(+j) 1n+(+k):
      LTO(j, k, h, ne)

# the next index, below 1 + Bd(d) (Bd(d) < 2^32: no wrap)
def SUC(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h: {Nat.is_lt(1n+n, 1n+Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+n : Nat}:
  +h1 = Nt.le.lt(1n+n, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), h, Lk.Bd.lt(d, h2))
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), U32.to_nat(1), 1n, Nt.one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(1)), Nat.add(U32.to_nat(p), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(p), 1n), 1n+U32.to_nat(p), 1n+n, Arr.BP.add.one(U32.to_nat(p)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(p), n, hP)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, Arr.BP.U.add(p, 1, hs), e1)

# Lists
# -----

def LLEN(X: List<&2, U32>, +Y: List<&2, U32>) -> {Pk.lenn(Lk.lapp(X, Y)) == Nat.add(Pk.lenn(X), Pk.lenn(Y)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(Lk.lapp(t, Y)), Nat.add(Pk.lenn(t), Pk.lenn(Y)), LLEN(t, Y))

# bytes masked are themselves
def MMB(Y: List<&2, U32>, +h: {Sp.is_bytes(Y) == True{} : Bool}) -> {Wg.MM(Y) == Y : List<&2, U32>}:
  match Y:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +e1 = Nt.M255(b, Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(r), h))
      +e2 = MMB(r, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(r), h))
      Equal.trans(List<&2, U32>, Con{U32.and(b, 255), Wg.MM(r)}, Con{b, Wg.MM(r)}, Con{b, r},
        Equal.cong(U32, List<&2, U32>, x => Con{x, Wg.MM(r)}, U32.and(b, 255), b, e1),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{b, l}, Wg.MM(r), r, e2))

# the parts of bytes are bytes
def IBL(X: List<&2, U32>, +Y: List<&2, U32>, +h: {Sp.is_bytes(Lk.lapp(X, Y)) == True{} : Bool}) -> {Sp.is_bytes(X) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      Arr.BP.and.mk(U32.is_lt(b, 256), Sp.is_bytes(r), Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(Lk.lapp(r, Y)), h), IBL(r, Y, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(Lk.lapp(r, Y)), h)))

def IBR(X: List<&2, U32>, +Y: List<&2, U32>, +h: {Sp.is_bytes(Lk.lapp(X, Y)) == True{} : Bool}) -> {Sp.is_bytes(Y) == True{} : Bool}:
  match X:
    case Nil{}:
      h
    case Con{+b, +r}:
      IBR(r, Y, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(Lk.lapp(r, Y)), h))

# Reading a piece
# ---------------

def BAH(q: Bool, +e: Nat, +y: Arr.D.BT, +b: U32, +r: List<&2, U32>, +k: Nat, +hq: {Nat.is_eq(k, Pk.lenn(r)) == q : Bool}, +hk: {Nat.is_lt(k, 1n+Pk.lenn(r)) == True{} : Bool}, +h: {Rs.BA(e, y, Con{b, r}) == True{} : Bool}, ih: {Nat.is_lt(k, Pk.lenn(r)) == True{} : Bool} -> {Pk.M.byte(e, y, k) == Pk.Sp(r, k) : U32}) -> {Pk.M.byte(e, y, k) == Bool.pick(U32, q, U32.and(b, 255), Pk.Sp(r, k)) : U32}:
  match q:
    case True{}:
      %Equal.sym(Nat, k, Pk.lenn(r), Pk.eq.true(k, Pk.lenn(r), hq)) : {Pk.M.byte(e, y, _) == U32.and(b, 255) : U32}
      Nt.ueq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255), Arr.BP.and.l(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), Rs.BA(e, y, r), h))
    case False{}:
      ih(LTO(k, Pk.lenn(r), hk, hq))

# byte k of an array that holds os
def BAAT(+e: Nat, +y: Arr.D.BT, os: List<&2, U32>, +h: {Rs.BA(e, y, os) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Pk.lenn(os)) == True{} : Bool}) -> {Pk.M.byte(e, y, k) == Pk.Sp(os, k) : U32}:
  match os:
    case Nil{}:
      Nt.nolt0({Pk.M.byte(e, y, k) == 0 : U32}, k, hk)
    case Con{+b, +r}:
      BAH(Nat.is_eq(k, Pk.lenn(r)), e, y, b, r, k, {==}, hk, h, hh => BAAT(e, y, r, Arr.BP.and.r(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), Rs.BA(e, y, r), h), k, hh))

# get_bytes over an array that holds L reads L's bytes (wget's GU for any
# perfect y with BA, not only a packed list)
def GG(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +L: List<&2, U32>, +hL: {Nat.is_lt(Pk.lenn(L), 1n+Lk.Bd(e)) == True{} : Bool}, +hb: {Rs.BA(e, y, L) == True{} : Bool},
    k: Nat, +J: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == J : Nat}, +hk: {Nat.is_lt(Nat.add(k, J), 1n+Pk.lenn(L)) == True{} : Bool})
    -> {Wd.get_bytes(k, Wd.Gb{Arr.AR.toArr(y), acc}, j) == Wd.Gb{Arr.AR.toArr(y), Wg.GL(L, k, J, acc)} : Wd.Gb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hd = Nt.lelt(e, 2n+e, 32n, Nt.le.addl(2n, e), h2)
      +hJL = Nt.lelt(J, Nat.add(p, J), Pk.lenn(L), Nt.le.addl(p, J), hk)
      +hJB = Nt.lelt(1n+J, Pk.lenn(L), 1n+Lk.Bd(e), hJL, hL)
      +b = Lk.bt(e, hd, y, hy, j, J, hj, hJB)
      +m = BAAT(e, y, L, hb, J, hJL)
      +c = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(y), j), (Arr.AR.toArr(y), Pk.M.byte(e, y, J)), (Arr.AR.toArr(y), Pk.Sp(L, J)), b,
        Equal.cong(U32, Array<U32> & U32, x => (Arr.AR.toArr(y), x), Pk.M.byte(e, y, J), Pk.Sp(L, J), m))
      +hk2 = Nt.lt.sub(Nat.add(p, 1n+J), 1n+Nat.add(p, J), 1n+Pk.lenn(L), Arr.C4.Nat.add_succ(p, J), hk)
      +hj2 = SUC(e, h2, j, J, hj, Nt.le.trans(1n+J, Pk.lenn(L), Lk.Bd(e), hJL, hL))
      Equal.trans(Wd.Gb, Wd.get_bytes(p, Wd.gb_cons(Words.byte_at(Arr.AR.toArr(y), j), acc), (j + 1 : U32)), Wd.get_bytes(p, Wd.Gb{Arr.AR.toArr(y), Con{Pk.Sp(L, J), acc}}, (j + 1 : U32)), Wd.Gb{Arr.AR.toArr(y), Wg.GL(L, p, 1n+J, Con{Pk.Sp(L, J), acc})},
        Equal.cong(Array<U32> & U32, Wd.Gb, r => Wd.get_bytes(p, Wd.gb_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(y), j), (Arr.AR.toArr(y), Pk.Sp(L, J)), c),
        GG(e, h2, y, hy, L, hL, hb, p, 1n+J, Con{Pk.Sp(L, J), acc}, (j + 1 : U32), hj2, hk2))

# reading Y's bytes off Y ++ o0 from |o0| on puts Y (masked) on top
def GLY(Y: List<&2, U32>, +o0: List<&2, U32>, +acc: List<&2, U32>) -> {Wg.GL(Lk.lapp(Y, o0), Pk.lenn(Y), Pk.lenn(o0), acc) == Lk.lapp(Wg.MM(Y), acc) : List<&2, U32>}:
  match Y:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +R = Lk.lapp(r, o0)
      +J = Pk.lenn(o0)
      +eL = Equal.sym(Nat, Pk.lenn(R), Nat.add(Pk.lenn(r), J), LLEN(r, o0))
      +eq = Equal.trans(Bool, Nat.is_eq(Nat.add(Pk.lenn(r), J), Pk.lenn(R)), Nat.is_eq(Pk.lenn(R), Pk.lenn(R)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_eq(x, Pk.lenn(R)), Nat.add(Pk.lenn(r), J), Pk.lenn(R), eL), Pk.eq.refl(Pk.lenn(R)))
      +e1 = Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(R, Nat.add(Pk.lenn(r), J))), Nat.is_eq(Nat.add(Pk.lenn(r), J), Pk.lenn(R)), True{}, eq)
      +hc : {Nat.is_lt(Nat.add(Pk.lenn(r), J), 1n+Pk.lenn(R)) == True{} : Bool} = (%eL : {Nat.is_lt(Nat.add(Pk.lenn(r), J), 1n+_) == True{} : Bool}; Lk.lt.self(Nat.add(Pk.lenn(r), J)))
      +e2 = Equal.trans(List<&2, U32>, Wg.GL(Con{b, R}, Pk.lenn(r), J, acc), Wg.GL(R, Pk.lenn(r), J, acc), Lk.lapp(Wg.MM(r), acc), Wg.GL.c(b, R, Pk.lenn(r), J, acc, hc), GLY(r, o0, acc))
      Equal.trans(List<&2, U32>, Wg.GL(Con{b, R}, 1n+Pk.lenn(r), J, acc), Con{Pk.Sp(Con{b, R}, Nat.add(Pk.lenn(r), J)), Wg.GL(Con{b, R}, Pk.lenn(r), J, acc)}, Con{U32.and(b, 255), Lk.lapp(Wg.MM(r), acc)},
        Wg.GL.s(Con{b, R}, Pk.lenn(r), J, acc),
        Equal.trans(List<&2, U32>, Con{Pk.Sp(Con{b, R}, Nat.add(Pk.lenn(r), J)), Wg.GL(Con{b, R}, Pk.lenn(r), J, acc)}, Con{U32.and(b, 255), Wg.GL(Con{b, R}, Pk.lenn(r), J, acc)}, Con{U32.and(b, 255), Lk.lapp(Wg.MM(r), acc)},
          Equal.cong(U32, List<&2, U32>, x => Con{x, Wg.GL(Con{b, R}, Pk.lenn(r), J, acc)}, Pk.Sp(Con{b, R}, Nat.add(Pk.lenn(r), J)), U32.and(b, 255), e1),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(b, 255), l}, Wg.GL(Con{b, R}, Pk.lenn(r), J, acc), Lk.lapp(Wg.MM(r), acc), e2)))

# Exported: one piece: y holds Y ++ o0 (OB), Y bytes: get_bytes of |Y|
# bytes from |o0| on puts Y on acc
def PC(+ey: Nat, +y: Arr.D.BT, +Y: List<&2, U32>, +o0: List<&2, U32>, +hob: {Rs.OB(ey, y, Lk.lapp(Y, o0)) == True{} : Bool}, +s: U32, +hs: {U32.to_nat(s) == Pk.lenn(o0) : Nat}, +hY: {Sp.is_bytes(Y) == True{} : Bool}, +acc: List<&2, U32>)
    -> {Wd.get_bytes(Pk.lenn(Y), Wd.Gb{Arr.AR.toArr(y), acc}, s) == Wd.Gb{Arr.AR.toArr(y), Lk.lapp(Y, acc)} : Wd.Gb}:
  +L = Lk.lapp(Y, o0)
  +B3 = Bool.and(Nat.is_lt(Pk.lenn(L), 1n+Lk.Bd(ey)), Rs.BA(ey, y, L))
  +B2 = Bool.and(Nat.is_lt(2n+ey, 32n), B3)
  +hy = Arr.BP.and.l(Arr.AR.perf(ey, y), B2, hob)
  +r1 = Arr.BP.and.r(Arr.AR.perf(ey, y), B2, hob)
  +h2 = Arr.BP.and.l(Nat.is_lt(2n+ey, 32n), B3, r1)
  +r2 = Arr.BP.and.r(Nat.is_lt(2n+ey, 32n), B3, r1)
  +hL = Arr.BP.and.l(Nat.is_lt(Pk.lenn(L), 1n+Lk.Bd(ey)), Rs.BA(ey, y, L), r2)
  +hb = Arr.BP.and.r(Nat.is_lt(Pk.lenn(L), 1n+Lk.Bd(ey)), Rs.BA(ey, y, L), r2)
  +hk : {Nat.is_lt(Nat.add(Pk.lenn(Y), Pk.lenn(o0)), 1n+Pk.lenn(L)) == True{} : Bool} = (%Equal.sym(Nat, Pk.lenn(L), Nat.add(Pk.lenn(Y), Pk.lenn(o0)), LLEN(Y, o0)) : {Nat.is_lt(Nat.add(Pk.lenn(Y), Pk.lenn(o0)), 1n+_) == True{} : Bool}; Lk.lt.self(Nat.add(Pk.lenn(Y), Pk.lenn(o0))))
  +g = GG(ey, h2, y, hy, L, hL, hb, Pk.lenn(Y), Pk.lenn(o0), acc, s, hs, hk)
  +m = Equal.trans(List<&2, U32>, Wg.GL(L, Pk.lenn(Y), Pk.lenn(o0), acc), Lk.lapp(Wg.MM(Y), acc), Lk.lapp(Y, acc), GLY(Y, o0, acc),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, acc), Wg.MM(Y), Y, MMB(Y, hY)))
  Equal.trans(Wd.Gb, Wd.get_bytes(Pk.lenn(Y), Wd.Gb{Arr.AR.toArr(y), acc}, s), Wd.Gb{Arr.AR.toArr(y), Wg.GL(L, Pk.lenn(Y), Pk.lenn(o0), acc)}, Wd.Gb{Arr.AR.toArr(y), Lk.lapp(Y, acc)}, g,
    Equal.cong(List<&2, U32>, Wd.Gb, l => Wd.Gb{Arr.AR.toArr(y), l}, Wg.GL(L, Pk.lenn(Y), Pk.lenn(o0), acc), Lk.lapp(Y, acc), m))

# The pieces put out
# ------------------

# one piece's bytes, as oc_onto reads them
def PCA(-a: Array<U32>, +s: U32, +l: U32, +W: List<&2, U32>, +W0: List<&2, U32>, +y: Arr.D.BT, +ey: Nat, +Y: List<&2, U32>, +o0: List<&2, U32>,
    +ea: {a == Arr.AR.toArr(y) : Array<U32>}, +hob: {Rs.OB(ey, y, Lk.lapp(Y, o0)) == True{} : Bool}, +hs: {U32.to_nat(s) == Pk.lenn(o0) : Nat}, +hl: {U32.to_nat(l) == Pk.lenn(Y) : Nat}, +eW: {W == Lk.lapp(Y, W0) : List<&2, U32>}, +hY: {Sp.is_bytes(Y) == True{} : Bool})
    -> {Dv.gb_acc(Wd.get_bytes(U32.to_nat(l), Wd.Gb{a, W0}, s)) == W : List<&2, U32>}:
  +p = Equal.cong(Wd.Gb, List<&2, U32>, g => Dv.gb_acc(g), Wd.get_bytes(Pk.lenn(Y), Wd.Gb{Arr.AR.toArr(y), W0}, s), Wd.Gb{Arr.AR.toArr(y), Lk.lapp(Y, W0)}, PC(ey, y, Y, o0, hob, s, hs, hY, W0))
  %Equal.sym(List<&2, U32>, W, Lk.lapp(Y, W0), eW) : {Dv.gb_acc(Wd.get_bytes(U32.to_nat(l), Wd.Gb{a, W0}, s)) == _ : List<&2, U32>}
  %Equal.sym(Array<U32>, a, Arr.AR.toArr(y), ea) : {Dv.gb_acc(Wd.get_bytes(U32.to_nat(l), Wd.Gb{_, W0}, s)) == Lk.lapp(Y, W0) : List<&2, U32>}
  %Equal.sym(Nat, U32.to_nat(l), Pk.lenn(Y), hl) : {Dv.gb_acc(Wd.get_bytes(_, Wd.Gb{Arr.AR.toArr(y), W0}, s)) == Lk.lapp(Y, W0) : List<&2, U32>}
  p

# OU's pieces, put out after xs's onto Wb, as xs's onto W
def OUG(oc: List<&1, C.Oc>, +W: List<&2, U32>, +Wb: List<&2, U32>, -xs: List<&1, C.Oc>, +ou: Lr.OU(oc, W, Wb), +hw: {Sp.is_bytes(W) == True{} : Bool})
    -> {Dv.oc_onto(List.reverse.go(&1, C.Oc, oc, xs), Wb) == Dv.oc_onto(xs, W) : List<&2, U32>}:
  match oc:
    case Nil{}:
      %Equal.sym(List<&2, U32>, W, Wb, ou) : {Dv.oc_onto(xs, Wb) == Dv.oc_onto(xs, _) : List<&2, U32>}
      {==}
    case Con{o, t}:
      match o:
        case C.Oc{a, +s, +l}:
          match ou:
            case (+y, +u1):
              match u1:
                case (+ey, +u2):
                  match u2:
                    case (+Y, +u3):
                      match u3:
                        case (+o0, +u4):
                          match u4:
                            case (+W0, +u5):
                              match u5:
                                case (+ea, +u6):
                                  match u6:
                                    case (+hob, +u7):
                                      match u7:
                                        case (+hs, +u8):
                                          match u8:
                                            case (+hl, +u9):
                                              match u9:
                                                case (+eW, +ou2):
                                                  +hw2 : {Sp.is_bytes(Lk.lapp(Y, W0)) == True{} : Bool} = (%eW : {Sp.is_bytes(_) == True{} : Bool}; hw)
                                                  +ih = OUG(t, W0, Wb, Con{C.Oc{a, s, l}, xs}, ou2, IBR(Y, W0, hw2))
                                                  %PCA(a, s, l, W, W0, y, ey, Y, o0, ea, hob, hs, hl, eW, IBL(Y, W0, hw2)) : {Dv.oc_onto(List.reverse.go(&1, C.Oc, t, Con{C.Oc{a, s, l}, xs}), Wb) == Dv.oc_onto(xs, _) : List<&2, U32>}
                                                  ih

# Exported: the pieces OU lists (newest first), put out in order after the
# bytes Wb, are W's bytes (W bytes)
def OUB(oc: List<&1, C.Oc>, +W: List<&2, U32>, +Wb: List<&2, U32>, +ou: Lr.OU(oc, W, Wb), +hw: {Sp.is_bytes(W) == True{} : Bool})
    -> {Dv.oc_onto(List.reverse(&1, C.Oc, oc), Wb) == W : List<&2, U32>}:
  OUG(oc, W, Wb, [], ou, hw)
