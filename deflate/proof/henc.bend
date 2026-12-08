# Huffman layer, the encoder's table (tb_of): next codes (nx_loop) and the
# reversed codes (cc_loop), against spec.bend's canonical codes.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D

# Next codes
# ----------

# nx_loop's tree: next[1 + l] = (code + cnt[l]) << 1, the code carried on
def nxg(+m: Nat, +l: Nat, +code: U32, +C: Arr.D.BT, +N: Arr.D.BT) -> Arr.D.BT:
  match m:
    case 0n:
      N
    case 1n+(+p):
      nxg(p, 1n+l, U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n), C, Arr.AR.A.put(4n, N, 1n+l, U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n)))

def lt16.l(+l: Nat, +m: Nat, +h: {Nat.is_lt(Nat.add(l, 1n+m), 16n) == True{} : Bool}) -> {Nat.is_lt(1n+l, Arr.AR.P2(4n)) == True{} : Bool}:
  +h1 = K.lt.of.add(l, m, 15n, h)
  Arr.V.Lt.mono(l, m, 15n, h1)

def NXR(+m: Nat, +l: Nat, +lU: U32, +hl: {U32.to_nat(lU) == l : Nat}, +hb: {Nat.is_lt(Nat.add(l, m), 16n) == True{} : Bool}, +code: U32, +C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}, +N: Arr.D.BT, +hN: {Arr.AR.perf(4n, N) == True{} : Bool}) -> {D.nx_loop(m, (D.Nx{Arr.AR.toArr(C), Arr.AR.toArr(N)}, code), lU) == D.Nx{Arr.AR.toArr(C), Arr.AR.toArr(nxg(m, l, code, C, N))} : D.Nx}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +h1l = lt16.l(l, p, hb)
      +hl16 = Arr.BP.lt.trans(l, 1n+l, 16n, H.lt.self0(l), h1l)
      +hlU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(lU), Arr.AR.P2(4n)), Nat.is_lt(l, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(lU), l, hl), hl16)
      +l1 = K.inc(4n, {==}, lU, l, hl, hl16)
      +hl1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((lU + 1 : U32)), Arr.AR.P2(4n)), Nat.is_lt(1n+l, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat((lU + 1 : U32)), 1n+l, l1), h1l)
      +c = Arr.AR.A.at(4n, C, U32.to_nat(lU))
      +cd = U32.shln((code + c : U32), 1n)
      +g1 = Arr.AR.get.ok(4n, Arr.AR.toArr(C), C, {==}, hC, {==}, lU, hlU)
      +s1 = Arr.AR.set.ok(4n, Arr.AR.toArr(N), N, {==}, hN, {==}, (lU + 1 : U32), cd, hl1)
      +ec = Equal.cong(Nat, U32, z => U32.shln((code + Arr.AR.A.at(4n, C, z) : U32), 1n), U32.to_nat(lU), l, hl)
      +cd2 = U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n)
      +N2 = Arr.AR.A.put(4n, N, 1n+l, cd2)
      +ih = NXR(p, 1n+l, (lU + 1 : U32), l1, Equal.trans(Bool, Nat.is_lt(Nat.add(1n+l, p), 16n), Nat.is_lt(Nat.add(l, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(l, p), Nat.add(l, 1n+p), Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), Arr.C4.Nat.add_succ(l, p))), hb), cd2, C, hC, N2, Arr.AR.perf.put(4n, N, 1n+l, cd2, hN))
      L0 : D.Nx = D.nx_loop(p, D.nx_at(Array.get(U32, Arr.AR.toArr(C), lU), Arr.AR.toArr(N), lU, code), (lU + 1 : U32))
      L1 : D.Nx = D.nx_loop(p, (D.Nx{Arr.AR.toArr(C), Array.set(U32, Arr.AR.toArr(N), (lU + 1 : U32), cd)}, cd), (lU + 1 : U32))
      L2 : D.Nx = D.nx_loop(p, (D.Nx{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, N, U32.to_nat((lU + 1 : U32)), cd))}, cd), (lU + 1 : U32))
      L3 : D.Nx = D.nx_loop(p, (D.Nx{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, N, U32.to_nat((lU + 1 : U32)), cd2))}, cd2), (lU + 1 : U32))
      L4 : D.Nx = D.nx_loop(p, (D.Nx{Arr.AR.toArr(C), Arr.AR.toArr(N2)}, cd2), (lU + 1 : U32))
      R : D.Nx = D.Nx{Arr.AR.toArr(C), Arr.AR.toArr(nxg(p, 1n+l, cd2, C, N2))}
      Equal.trans(D.Nx, L0, L1, R, Equal.cong(Array<U32> & U32, D.Nx, r => D.nx_loop(p, D.nx_at(r, Arr.AR.toArr(N), lU, code), (lU + 1 : U32)), Array.get(U32, Arr.AR.toArr(C), lU), (Arr.AR.toArr(C), c), g1),
        Equal.trans(D.Nx, L1, L2, R, Equal.cong(Array<U32>, D.Nx, a => D.nx_loop(p, (D.Nx{Arr.AR.toArr(C), a}, cd), (lU + 1 : U32)), Array.set(U32, Arr.AR.toArr(N), (lU + 1 : U32), cd), Arr.AR.toArr(Arr.AR.A.put(4n, N, U32.to_nat((lU + 1 : U32)), cd)), s1),
          Equal.trans(D.Nx, L2, L3, R, Equal.cong(U32, D.Nx, w => D.nx_loop(p, (D.Nx{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, N, U32.to_nat((lU + 1 : U32)), w))}, w), (lU + 1 : U32)), cd, cd2, ec),
            Equal.trans(D.Nx, L3, L4, R, Equal.cong(Nat, D.Nx, z => D.nx_loop(p, (D.Nx{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, N, z, cd2))}, cd2), (lU + 1 : U32)), U32.to_nat((lU + 1 : U32)), 1n+l, l1), ih))))

def ne.lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      {==}
    case 1n+(+x) 1n+(+y):
      ne.lt(x, y, h)

def succ.no(+l: Nat) -> {Nat.is_lt(1n+l, l) == False{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+(+k):
      succ.no(k)

def le.of.nlt(+l: Nat, +j: Nat, +h: {Nat.is_lt(l, j) == False{} : Bool}) -> {Nat.is_le(j, l) == True{} : Bool}:
  match l j:
    case l 0n:
      {==}
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.tf({Nat.is_le(1n+y, 0n) == True{} : Bool}, h)
    case 1n+(+x) 1n+(+y):
      le.of.nlt(x, y, h)

# entries at or below l are left alone
def NXa(+m: Nat, +l: Nat, +code: U32, +C: Arr.D.BT, +N: Arr.D.BT, +hN: {Arr.AR.perf(4n, N) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(l, j) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(l, m), 16n) == True{} : Bool}, +hj16: {Nat.is_lt(j, 16n) == True{} : Bool}) -> {Arr.AR.A.at(4n, nxg(m, l, code, C, N), j) == Arr.AR.A.at(4n, N, j) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +cd = U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n)
      +N2 = Arr.AR.A.put(4n, N, 1n+l, cd)
      +hjl = H.le.trans(j, l, 1n+l, hj, succ.no(l))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+l, p), 16n), Nat.is_lt(Nat.add(l, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(l, p), Nat.add(l, 1n+p), Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), Arr.C4.Nat.add_succ(l, p))), hb)
      +ih = NXa(p, 1n+l, cd, C, N2, Arr.AR.perf.put(4n, N, 1n+l, cd, hN), j, hjl, hb2, hj16)
      +jl = H.lt.le.trans(j, 1n+l, 1n+l, K.le.lt(j, l, le.of.nlt(l, j, hj)), H.lt.irr(1n+l))
      +ne = ne.lt(j, 1n+l, jl)
      Equal.trans(U32, Arr.AR.A.at(4n, nxg(p, 1n+l, cd, C, N2), j), Arr.AR.A.at(4n, N2, j), Arr.AR.A.at(4n, N, j), ih, Arr.AR.at.put.other(4n, N, 1n+l, j, cd, hN, lt16.l(l, p, hb), hj16, ne))

def p2.dbl(+l: Nat) -> {Nat.is_lt(S.p2(l), Nat.double(S.p2(l))) == True{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.trans(Bool, Nat.is_lt(Nat.double(S.p2(k)), Nat.double(Nat.double(S.p2(k)))), Nat.is_lt(S.p2(k), Nat.double(S.p2(k))), True{}, Arr.BP.dbl.lt(S.p2(k), Nat.double(S.p2(k))), p2.dbl(k))

# the step value: (hfirst(l) + hcount(l)) << 1 is hfirst(1 + l), with no wrap
def cd.ok(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +ls: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(ls, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(ls), Arr.AR.P2(d0)) == True{} : Bool}, +l: Nat, +hl: {Nat.is_lt(l, 15n) == True{} : Bool}, +code: U32, +hcode: {U32.to_nat(code) == S.hfirst(ls, l) : Nat}) -> {U32.to_nat(U32.shln((code + Arr.AR.A.at(4n, K.Cz(ls), l) : U32), 1n)) == S.hfirst(ls, 1n+l) : Nat}:
  +c = Arr.AR.A.at(4n, K.Cz(ls), l)
  +hl16 = Arr.BP.lt.trans(l, 15n, 16n, hl, {==})
  +ec = K.Cz.at(d0, hd0, ls, H.hv.le15(ls, P, hv), hn, l, hl16)
  +F = S.hfirst(ls, l)
  +Cn = S.hcount(ls, l)
  +es = Equal.trans(Nat, Nat.add(U32.to_nat(code), U32.to_nat(c)), Nat.add(F, U32.to_nat(c)), Nat.add(F, Cn), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(c)), U32.to_nat(code), F, hcode), Equal.cong(Nat, Nat, z => Nat.add(F, z), U32.to_nat(c), Cn, ec))
  +ew = Equal.trans(Nat, Nat.add(U32.to_nat(code), U32.to_nat(c)), Nat.add(F, Cn), H.Wd(ls, l), es, H.W.eq(ls, l))
  +kr = H.kraft(ls, P, hP, hv, l, hl16)
  +wl = Arr.BP.le.lt.trans(H.Wd(ls, l), S.p2(l), S.p2(1n+l), kr, p2.dbl(l))
  +sl = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(code), U32.to_nat(c)), S.p2(1n+l)), Nat.is_lt(H.Wd(ls, l), S.p2(1n+l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(1n+l)), Nat.add(U32.to_nat(code), U32.to_nat(c)), H.Wd(ls, l), ew), wl)
  +s32 = Arr.BP.lt.trans(Nat.add(U32.to_nat(code), U32.to_nat(c)), Arr.AR.P2(1n+l), Arr.C4.Nat.up(32n, 1n), Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(code), U32.to_nat(c)), Arr.AR.P2(1n+l)), Nat.is_lt(Nat.add(U32.to_nat(code), U32.to_nat(c)), S.p2(1n+l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(code), U32.to_nat(c)), z), Arr.AR.P2(1n+l), S.p2(1n+l), Equal.sym(Nat, S.p2(1n+l), Arr.AR.P2(1n+l), B.p2.P2(1n+l))), sl), K.p2.up(1n+l, 32n, Arr.BP.lt.trans(1n+l, 16n, 32n, hl, {==})))
  +ea = Arr.BP.U.add(code, c, s32)
  +x = (code + c : U32)
  +hx = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), S.p2(1n+l)), Nat.is_lt(Nat.add(U32.to_nat(code), U32.to_nat(c)), S.p2(1n+l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(1n+l)), U32.to_nat(x), Nat.add(U32.to_nat(code), U32.to_nat(c)), ea), sl)
  +sh = Arr.AR.u32.shl(x, B.toH(U32.to_nat(x), 1n+l, hx, Arr.BP.lt.trans(1n+l, 16n, 31n, hl, {==})))
  Equal.trans(Nat, U32.to_nat(U32.shl(x)), Nat.double(U32.to_nat(x)), S.hfirst(ls, 1n+l), sh, Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(x), Nat.add(F, Cn), Equal.trans(Nat, U32.to_nat(x), Nat.add(U32.to_nat(code), U32.to_nat(c)), Nat.add(F, Cn), ea, es)))

def lt.ne.succ(+l: Nat, +j: Nat, +h: {Nat.is_lt(l, j) == True{} : Bool}, +ne: {Nat.is_eq(j, 1n+l) == False{} : Bool}) -> {Nat.is_lt(1n+l, j) == True{} : Bool}:
  match l j:
    case l 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+l, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(l, 0n), True{}, Equal.sym(Bool, Nat.is_lt(l, 0n), False{}, Arr.V.Lt.no0(l)), h))
    case 0n 1n+(+y):
      match y:
        case 0n:
          Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n) == True{} : Bool}, ne)
        case 1n+(+z):
          {==}
    case 1n+(+x) 1n+(+y):
      lt.ne.succ(x, y, h, ne)

# entry j of the next codes, l < j <= l + m, is hfirst(j)
def NXb(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +ls: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(ls, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(ls), Arr.AR.P2(d0)) == True{} : Bool}, +m: Nat, +l: Nat, +code: U32, +hcode: {U32.to_nat(code) == S.hfirst(ls, l) : Nat}, +N: Arr.D.BT, +hN: {Arr.AR.perf(4n, N) == True{} : Bool}, +j: Nat, +hlj: {Nat.is_lt(l, j) == True{} : Bool}, +hjm: {Nat.is_lt(j, 1n+Nat.add(l, m)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(l, m), 16n) == True{} : Bool}, +b: Bool, +eb: {Nat.is_eq(j, 1n+l) == b : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, nxg(m, l, code, K.Cz(ls), N), j)) == S.hfirst(ls, j) : Nat}:
  match m b:
    case 0n b:
      +h0 = Equal.trans(Bool, Nat.is_lt(j, 1n+l), Nat.is_lt(j, 1n+Nat.add(l, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, 1n+z), l, Nat.add(l, 0n), Equal.sym(Nat, Nat.add(l, 0n), l, Arr.C4.Nat.add_zero(l))), hjm)
      Arr.C1.Bool.clash.tf({U32.to_nat(Arr.AR.A.at(4n, nxg(0n, l, code, K.Cz(ls), N), j)) == S.hfirst(ls, j) : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(j, 1n+l), False{}, Equal.sym(Bool, Nat.is_lt(j, 1n+l), True{}, h0), H.lt.le(l, j, hlj)))
    case 1n+(+p) True{}:
      +C = K.Cz(ls)
      +cd = U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n)
      +N2 = Arr.AR.A.put(4n, N, 1n+l, cd)
      +ej = K.eqt(j, 1n+l, eb)
      +hl15 = Arr.V.Lt.mono(l, p, 15n, K.lt.of.add(l, p, 15n, hb))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+l, p), 16n), Nat.is_lt(Nat.add(l, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(l, p), Nat.add(l, 1n+p), Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), Arr.C4.Nat.add_succ(l, p))), hb)
      +a = NXa(p, 1n+l, cd, C, N2, Arr.AR.perf.put(4n, N, 1n+l, cd, hN), 1n+l, H.lt.irr(1n+l), hb2, lt16.l(l, p, hb))
      +s = Arr.AR.at.put.same(4n, N, 1n+l, cd, hN)
      +v = cd.ok(d0, hd0, ls, P, hP, hv, hn, l, hl15, code, hcode)
      %Equal.sym(Nat, j, 1n+l, ej) : {U32.to_nat(Arr.AR.A.at(4n, nxg(1n+p, l, code, C, N), _)) == S.hfirst(ls, _) : Nat}
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, nxg(p, 1n+l, cd, C, N2), 1n+l)), U32.to_nat(cd), S.hfirst(ls, 1n+l), Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, nxg(p, 1n+l, cd, C, N2), 1n+l), cd, Equal.trans(U32, Arr.AR.A.at(4n, nxg(p, 1n+l, cd, C, N2), 1n+l), Arr.AR.A.at(4n, N2, 1n+l), cd, a, s)), v)
    case 1n+(+p) False{}:
      +C = K.Cz(ls)
      +cd = U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n)
      +N2 = Arr.AR.A.put(4n, N, 1n+l, cd)
      +hl15 = Arr.V.Lt.mono(l, p, 15n, K.lt.of.add(l, p, 15n, hb))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+l, p), 16n), Nat.is_lt(Nat.add(l, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(l, p), Nat.add(l, 1n+p), Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), Arr.C4.Nat.add_succ(l, p))), hb)
      +hjm2 = Equal.trans(Bool, Nat.is_lt(j, 1n+Nat.add(1n+l, p)), Nat.is_lt(j, 1n+Nat.add(l, 1n+p)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, 1n+z), 1n+Nat.add(l, p), Nat.add(l, 1n+p), Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), Arr.C4.Nat.add_succ(l, p))), hjm)
      NXb(d0, hd0, ls, P, hP, hv, hn, p, 1n+l, cd, cd.ok(d0, hd0, ls, P, hP, hv, hn, l, hl15, code, hcode), N2, Arr.AR.perf.put(4n, N, 1n+l, cd, hN), j, lt.ne.succ(l, j, hlj, eb), hjm2, hb2, Nat.is_eq(j, 2n+l), {==})

# Codes
# -----

def stN(+NN: Arr.D.BT, +h: Nat) -> Arr.D.BT:
  match h:
    case 0n:
      NN
    case 1n+(+m):
      Arr.AR.A.put(4n, NN, 1n+m, (Arr.AR.A.at(4n, NN, 1n+m) + 1 : U32))

def stC(+CT: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +i: Nat) -> Arr.D.BT:
  match h:
    case 0n:
      CT
    case 1n+(+m):
      Arr.AR.A.put(9n, CT, i, D.rev_bits(1n+m, Arr.AR.A.at(4n, NN, 1n+m), 0))

def ccN(+m: Nat, +i: Nat, +l: List<&2, Nat>, +NN: Arr.D.BT) -> Arr.D.BT:
  match m:
    case 0n:
      NN
    case 1n+(+p):
      ccN(p, 1n+i, l, stN(NN, S.nth(l, i)))

def ccC(+m: Nat, +i: Nat, +l: List<&2, Nat>, +NN: Arr.D.BT, +CT: Arr.D.BT) -> Arr.D.BT:
  match m:
    case 0n:
      CT
    case 1n+(+p):
      ccC(p, 1n+i, l, stN(NN, S.nth(l, i)), stC(CT, NN, S.nth(l, i), i))

def stN.perf(+NN: Arr.D.BT, +h: Nat, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}) -> {Arr.AR.perf(4n, stN(NN, h)) == True{} : Bool}:
  match h:
    case 0n:
      hN
    case 1n+(+m):
      Arr.AR.perf.put(4n, NN, 1n+m, (Arr.AR.A.at(4n, NN, 1n+m) + 1 : U32), hN)

def stC.perf(+CT: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +i: Nat, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}) -> {Arr.AR.perf(9n, stC(CT, NN, h, i)) == True{} : Bool}:
  match h:
    case 0n:
      hC
    case 1n+(+m):
      Arr.AR.perf.put(9n, CT, i, D.rev_bits(1n+m, Arr.AR.A.at(4n, NN, 1n+m), 0), hC)

# is_ne(v, 0) on a U32 whose value is h
def une(+v: U32, +h: Nat, +ev: {U32.to_nat(v) == h : Nat}) -> {U32.is_ne(v, 0) == Bool.not(Cmp.is_eq(Nat.cmp(h, 0n))) : Bool}:
  +e1 = Equal.cong(Cmp, Bool, c => Bool.not(Cmp.is_eq(c)), U32.cmp(v, 0), Nat.cmp(U32.to_nat(v), 0n), Equal.sym(Cmp, Nat.cmp(U32.to_nat(v), U32.to_nat(0)), U32.cmp(v, 0), Arr.BP.U.cmp(v, 0)))
  +e2 = Equal.cong(Nat, Bool, z => Bool.not(Cmp.is_eq(Nat.cmp(z, 0n))), U32.to_nat(v), h, ev)
  Equal.trans(Bool, U32.is_ne(v, 0), Bool.not(Cmp.is_eq(Nat.cmp(U32.to_nat(v), 0n))), Bool.not(Cmp.is_eq(Nat.cmp(h, 0n))), e1, e2)

# one symbol of cc_loop
def CCS(+Lt: Arr.D.BT, +v: U32, +h: Nat, +ev: {U32.to_nat(v) == h : Nat}, +hh: {Nat.is_lt(h, 16n) == True{} : Bool}, +iU: U32, +i: Nat, +hi: {U32.to_nat(iU) == i : Nat}, +hi9: {Nat.is_lt(i, Arr.AR.P2(9n)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}) -> {D.cc_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(CT), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), U32.is_ne(v, 0)) == D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(stN(NN, h)), Arr.AR.toArr(stC(CT, NN, h, i))} : D.Cc}:
  match h:
    case 0n:
      +e = une(v, 0n, ev)
      Equal.cong(Bool, D.Cc, b => D.cc_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(CT), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), b), U32.is_ne(v, 0), False{}, e)
    case 1n+(+m):
      +e = une(v, 1n+m, ev)
      +o = Arr.AR.A.at(4n, NN, U32.to_nat(v))
      +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), Arr.AR.P2(4n)), Nat.is_lt(1n+m, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(v), 1n+m, ev), hh)
      +hiU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(iU), Arr.AR.P2(9n)), Nat.is_lt(i, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(iU), i, hi), hi9)
      +s1 = Arr.AR.set.ok(4n, Arr.AR.toArr(NN), NN, {==}, hN, {==}, v, (o + 1 : U32), hv)
      +s2 = Arr.AR.set.ok(9n, Arr.AR.toArr(CT), CT, {==}, hC, {==}, iU, D.rev_bits(U32.to_nat(v), o, 0), hiU)
      L0 : D.Cc = D.cc_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(CT), (Arr.AR.toArr(NN), o), U32.is_ne(v, 0))
      L1 : D.Cc = D.Cc{Arr.AR.toArr(Lt), Array.set(U32, Arr.AR.toArr(NN), v, (o + 1 : U32)), Array.set(U32, Arr.AR.toArr(CT), iU, D.rev_bits(U32.to_nat(v), o, 0))}
      L2 : D.Cc = D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(9n, CT, U32.to_nat(iU), D.rev_bits(U32.to_nat(v), o, 0)))}
      R : D.Cc = D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(stN(NN, 1n+m)), Arr.AR.toArr(stC(CT, NN, 1n+m, i))}
      +ex = Equal.cong(Nat, D.Cc, z => D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, z, (Arr.AR.A.at(4n, NN, z) + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(9n, CT, U32.to_nat(iU), D.rev_bits(z, Arr.AR.A.at(4n, NN, z), 0)))}, U32.to_nat(v), 1n+m, ev)
      +ei = Equal.cong(Nat, D.Cc, z => D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(stN(NN, 1n+m)), Arr.AR.toArr(Arr.AR.A.put(9n, CT, z, D.rev_bits(1n+m, Arr.AR.A.at(4n, NN, 1n+m), 0)))}, U32.to_nat(iU), i, hi)
      Equal.trans(D.Cc, L0, L1, R, Equal.cong(Bool, D.Cc, b => D.cc_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(CT), (Arr.AR.toArr(NN), o), b), U32.is_ne(v, 0), True{}, e),
        Equal.trans(D.Cc, L1, L2, R, Equal.trans(D.Cc, L1, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), Array.set(U32, Arr.AR.toArr(CT), iU, D.rev_bits(U32.to_nat(v), o, 0))}, L2,
          Equal.cong(Array<U32>, D.Cc, a => D.Cc{Arr.AR.toArr(Lt), a, Array.set(U32, Arr.AR.toArr(CT), iU, D.rev_bits(U32.to_nat(v), o, 0))}, Array.set(U32, Arr.AR.toArr(NN), v, (o + 1 : U32)), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), s1),
          Equal.cong(Array<U32>, D.Cc, a => D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), a}, Array.set(U32, Arr.AR.toArr(CT), iU, D.rev_bits(U32.to_nat(v), o, 0)), Arr.AR.toArr(Arr.AR.A.put(9n, CT, U32.to_nat(iU), D.rev_bits(U32.to_nat(v), o, 0))), s2)),
          Equal.trans(D.Cc, L2, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(stN(NN, 1n+m)), Arr.AR.toArr(Arr.AR.A.put(9n, CT, U32.to_nat(iU), D.rev_bits(1n+m, Arr.AR.A.at(4n, NN, 1n+m), 0)))}, R, ex, ei)))

def lt.le1(+a: Nat, +L: Nat, +P: Nat, +h1: {Nat.is_lt(a, L) == True{} : Bool}, +h2: {Nat.is_lt(L, 1n+P) == True{} : Bool}) -> {Nat.is_lt(a, P) == True{} : Bool}:
  H.lt.le.trans(a, L, P, h1, Arr.BP.lt.succ.flip(L, P, h2))

# cc_loop over the lengths i.. of a mirrored array is ccN / ccC
def CCR(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hl: {S.all_le15(l) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +m: Nat, +i: Nat, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}) -> {D.cc_loop(m, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(CT)}, iU) == D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(ccN(m, i, l, NN)), Arr.AR.toArr(ccC(m, i, l, NN, CT))} : D.Cc}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +hidl = lt.le1(i, S.lenl(l), Arr.AR.P2(dl), hil, hdl)
      +hi9 = lt.le1(i, S.lenl(l), Arr.AR.P2(9n), hil, h9)
      +hiU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(iU), Arr.AR.P2(dl)), Nat.is_lt(i, Arr.AR.P2(dl)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(dl)), U32.to_nat(iU), i, hi), hidl)
      +v = Arr.AR.A.at(dl, Lt, U32.to_nat(iU))
      +h = S.nth(l, i)
      +ev = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(Arr.AR.A.at(dl, Lt, i)), h, Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(dl, Lt, z)), U32.to_nat(iU), i, hi), K.mirr.at(dl, Lt, l, hm, i, hil))
      +hh = K.le15.nth(l, hl, i)
      +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), Arr.AR.P2(4n)), Nat.is_lt(h, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(v), h, ev), hh)
      +g1 = Arr.AR.get.ok(dl, Arr.AR.toArr(Lt), Lt, {==}, hp, hd, iU, hiU)
      +g2 = Arr.AR.get.ok(4n, Arr.AR.toArr(NN), NN, {==}, hN, {==}, v, hv)
      +cs = CCS(Lt, v, h, ev, hh, iU, i, hi, hi9, NN, hN, CT, hC)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+S.lenl(l)), Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.lenl(l)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb)
      +ih = CCR(dl, hd, Lt, hp, l, hm, hl, hdl, h9, p, 1n+i, (iU + 1 : U32), K.inc(dl, hd, iU, i, hi, hidl), hb2, stN(NN, h), stN.perf(NN, h, hN), stC(CT, NN, h, i), stC.perf(CT, NN, h, i, hC))
      L0 : D.Cc = D.cc_loop(p, D.cc_at(Array.get(U32, Arr.AR.toArr(Lt), iU), Arr.AR.toArr(NN), Arr.AR.toArr(CT), iU), (iU + 1 : U32))
      L1 : D.Cc = D.cc_loop(p, D.cc_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(CT), Array.get(U32, Arr.AR.toArr(NN), v), U32.is_ne(v, 0)), (iU + 1 : U32))
      L2 : D.Cc = D.cc_loop(p, D.cc_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(CT), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), U32.is_ne(v, 0)), (iU + 1 : U32))
      L3 : D.Cc = D.cc_loop(p, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(stN(NN, h)), Arr.AR.toArr(stC(CT, NN, h, i))}, (iU + 1 : U32))
      R : D.Cc = D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(ccN(p, 1n+i, l, stN(NN, h))), Arr.AR.toArr(ccC(p, 1n+i, l, stN(NN, h), stC(CT, NN, h, i)))}
      Equal.trans(D.Cc, L0, L1, R, Equal.cong(Array<U32> & U32, D.Cc, r => D.cc_loop(p, D.cc_at(r, Arr.AR.toArr(NN), Arr.AR.toArr(CT), iU), (iU + 1 : U32)), Array.get(U32, Arr.AR.toArr(Lt), iU), (Arr.AR.toArr(Lt), v), g1),
        Equal.trans(D.Cc, L1, L2, R, Equal.cong(Array<U32> & U32, D.Cc, r => D.cc_loop(p, D.cc_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(CT), r, U32.is_ne(v, 0)), (iU + 1 : U32)), Array.get(U32, Arr.AR.toArr(NN), v), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), g2),
          Equal.trans(D.Cc, L2, L3, R, Equal.cong(D.Cc, D.Cc, c => D.cc_loop(p, c, (iU + 1 : U32)), D.cc_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(CT), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), U32.is_ne(v, 0)), D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(stN(NN, h)), Arr.AR.toArr(stC(CT, NN, h, i))}, cs), ih)))

# stN bumps entry h only (x >= 1)
def stN.at(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +h: Nat, +hh: {Nat.is_lt(h, 16n) == True{} : Bool}, +xm: Nat, +hx: {Nat.is_lt(1n+xm, 16n) == True{} : Bool}, +hv: {Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+xm)), Arr.AR.P2(d0)) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, stN(NN, h), 1n+xm)) == Nat.add(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+xm)), H.pk(Nat.is_eq(h, 1n+xm))) : Nat}:
  match h:
    case 0n:
      Equal.sym(Nat, Nat.add(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+xm)), 0n), U32.to_nat(Arr.AR.A.at(4n, NN, 1n+xm)), Arr.C4.Nat.add_zero(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+xm))))
    case 1n+(+m):
      K.bump.at(d0, hd0, NN, hN, 1n+m, hh, 1n+xm, hx, hv, Nat.is_eq(1n+m, 1n+xm), {==})

# next[x] counts the symbols of length x passed so far
def CN(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +xm: Nat, +hx: {Nat.is_lt(1n+xm, 16n) == True{} : Bool}, +F: Nat, +hB: {Nat.is_lt(Nat.add(F, S.hcnt(l, S.lenl(l), 1n+xm)), Arr.AR.P2(d0)) == True{} : Bool}, +m: Nat, +i: Nat, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +hI: {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+xm)) == Nat.add(F, S.hcnt(l, i, 1n+xm)) : Nat}) -> {U32.to_nat(Arr.AR.A.at(4n, ccN(m, i, l, NN), 1n+xm)) == Nat.add(F, S.hcnt(l, Nat.add(i, m), 1n+xm)) : Nat}:
  match m:
    case 0n:
      %Equal.sym(Nat, Nat.add(i, 0n), i, Arr.C4.Nat.add_zero(i)) : {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+xm)) == Nat.add(F, S.hcnt(l, _, 1n+xm)) : Nat}
      hI
    case 1n+(+p):
      +x : Nat = 1n+xm
      +h = S.nth(l, i)
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +mo = H.hcnt.mono(l, i, S.lenl(l), x, Arr.V.Lt.asym(i, S.lenl(l), hil))
      +le = Equal.trans(Bool, Nat.is_lt(Nat.add(F, S.hcnt(l, S.lenl(l), x)), Nat.add(F, S.hcnt(l, i, x))), Nat.is_lt(S.hcnt(l, S.lenl(l), x), S.hcnt(l, i, x)), False{}, Arr.V.Lt.sh(F, S.hcnt(l, S.lenl(l), x), S.hcnt(l, i, x)), mo)
      +hv0 = Arr.BP.le.lt.trans(Nat.add(F, S.hcnt(l, i, x)), Nat.add(F, S.hcnt(l, S.lenl(l), x)), Arr.AR.P2(d0), le, hB)
      +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, NN, x)), Arr.AR.P2(d0)), Nat.is_lt(Nat.add(F, S.hcnt(l, i, x)), Arr.AR.P2(d0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d0)), U32.to_nat(Arr.AR.A.at(4n, NN, x)), Nat.add(F, S.hcnt(l, i, x)), hI), hv0)
      +st = stN.at(d0, hd0, NN, hN, h, K.le15.nth(l, hl, i), xm, hx, hv)
      +P = H.pk(Nat.is_eq(h, x))
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(z, P), U32.to_nat(Arr.AR.A.at(4n, NN, x)), Nat.add(F, S.hcnt(l, i, x)), hI)
      +e2 = Arr.C4.Nat.add_assoc(F, S.hcnt(l, i, x), P)
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(F, z), Nat.add(S.hcnt(l, i, x), P), S.hcnt(l, 1n+i, x), Equal.sym(Nat, S.hcnt(l, 1n+i, x), Nat.add(S.hcnt(l, i, x), P), H.hcnt.step(l, i, x, hil)))
      +hI2 = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, stN(NN, h), x)), Nat.add(U32.to_nat(Arr.AR.A.at(4n, NN, x)), P), Nat.add(F, S.hcnt(l, 1n+i, x)), st,
        Equal.trans(Nat, Nat.add(U32.to_nat(Arr.AR.A.at(4n, NN, x)), P), Nat.add(Nat.add(F, S.hcnt(l, i, x)), P), Nat.add(F, S.hcnt(l, 1n+i, x)), e1, Equal.trans(Nat, Nat.add(Nat.add(F, S.hcnt(l, i, x)), P), Nat.add(F, Nat.add(S.hcnt(l, i, x), P)), Nat.add(F, S.hcnt(l, 1n+i, x)), e2, e3)))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+S.lenl(l)), Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.lenl(l)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb)
      +ih = CN(d0, hd0, l, hl, xm, hx, F, hB, p, 1n+i, hb2, stN(NN, h), stN.perf(NN, h, hN), hI2)
      %Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p)) : {U32.to_nat(Arr.AR.A.at(4n, ccN(1n+p, i, l, NN), x)) == Nat.add(F, S.hcnt(l, _, x)) : Nat}
      ih

# one step of the next[x] invariant
def CN1(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +xm: Nat, +hx: {Nat.is_lt(1n+xm, 16n) == True{} : Bool}, +F: Nat, +hB: {Nat.is_lt(Nat.add(F, S.hcnt(l, S.lenl(l), 1n+xm)), Arr.AR.P2(d0)) == True{} : Bool}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +hI: {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+xm)) == Nat.add(F, S.hcnt(l, i, 1n+xm)) : Nat}) -> {U32.to_nat(Arr.AR.A.at(4n, stN(NN, S.nth(l, i)), 1n+xm)) == Nat.add(F, S.hcnt(l, 1n+i, 1n+xm)) : Nat}:
  +x : Nat = 1n+xm
  +h = S.nth(l, i)
  +mo = H.hcnt.mono(l, i, S.lenl(l), x, Arr.V.Lt.asym(i, S.lenl(l), hil))
  +le = Equal.trans(Bool, Nat.is_lt(Nat.add(F, S.hcnt(l, S.lenl(l), x)), Nat.add(F, S.hcnt(l, i, x))), Nat.is_lt(S.hcnt(l, S.lenl(l), x), S.hcnt(l, i, x)), False{}, Arr.V.Lt.sh(F, S.hcnt(l, S.lenl(l), x), S.hcnt(l, i, x)), mo)
  +hv0 = Arr.BP.le.lt.trans(Nat.add(F, S.hcnt(l, i, x)), Nat.add(F, S.hcnt(l, S.lenl(l), x)), Arr.AR.P2(d0), le, hB)
  +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, NN, x)), Arr.AR.P2(d0)), Nat.is_lt(Nat.add(F, S.hcnt(l, i, x)), Arr.AR.P2(d0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d0)), U32.to_nat(Arr.AR.A.at(4n, NN, x)), Nat.add(F, S.hcnt(l, i, x)), hI), hv0)
  +st = stN.at(d0, hd0, NN, hN, h, K.le15.nth(l, hl, i), xm, hx, hv)
  +P = H.pk(Nat.is_eq(h, x))
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(z, P), U32.to_nat(Arr.AR.A.at(4n, NN, x)), Nat.add(F, S.hcnt(l, i, x)), hI)
  +e2 = Arr.C4.Nat.add_assoc(F, S.hcnt(l, i, x), P)
  +e3 = Equal.cong(Nat, Nat, z => Nat.add(F, z), Nat.add(S.hcnt(l, i, x), P), S.hcnt(l, 1n+i, x), Equal.sym(Nat, S.hcnt(l, 1n+i, x), Nat.add(S.hcnt(l, i, x), P), H.hcnt.step(l, i, x, hil)))
  Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, stN(NN, h), x)), Nat.add(U32.to_nat(Arr.AR.A.at(4n, NN, x)), P), Nat.add(F, S.hcnt(l, 1n+i, x)), st,
    Equal.trans(Nat, Nat.add(U32.to_nat(Arr.AR.A.at(4n, NN, x)), P), Nat.add(Nat.add(F, S.hcnt(l, i, x)), P), Nat.add(F, S.hcnt(l, 1n+i, x)), e1, Equal.trans(Nat, Nat.add(Nat.add(F, S.hcnt(l, i, x)), P), Nat.add(F, Nat.add(S.hcnt(l, i, x), P)), Nat.add(F, S.hcnt(l, 1n+i, x)), e2, e3)))

def stC.other(+CT: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +i: Nat, +s: Nat, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}, +hi: {Nat.is_lt(i, Arr.AR.P2(9n)) == True{} : Bool}, +hs: {Nat.is_lt(s, Arr.AR.P2(9n)) == True{} : Bool}, +ne: {Nat.is_eq(s, i) == False{} : Bool}) -> {Arr.AR.A.at(9n, stC(CT, NN, h, i), s) == Arr.AR.A.at(9n, CT, s) : U32}:
  match h:
    case 0n:
      {==}
    case 1n+(+m):
      Arr.AR.at.put.other(9n, CT, i, s, D.rev_bits(1n+m, Arr.AR.A.at(4n, NN, 1n+m), 0), hC, hi, hs, ne)

# codes below i stay
def CCa(+m: Nat, +i: Nat, +l: List<&2, Nat>, +NN: Arr.D.BT, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, i) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(i, m), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Arr.AR.A.at(9n, ccC(m, i, l, NN, CT), s) == Arr.AR.A.at(9n, CT, s) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +h = S.nth(l, i)
      +hi9 = Arr.V.Lt.mono(i, p, Arr.AR.P2(9n), K.lt.of.add(i, p, Arr.AR.P2(9n), hb))
      +hs9 = Arr.BP.lt.trans(s, i, Arr.AR.P2(9n), hs, hi9)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+Arr.AR.P2(9n)), Nat.is_lt(Nat.add(i, 1n+p), 1n+Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(9n)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb)
      +ih = CCa(p, 1n+i, l, stN(NN, h), stC(CT, NN, h, i), stC.perf(CT, NN, h, i, hC), s, Arr.V.Lt.succ(s, i, hs), hb2)
      Equal.trans(U32, Arr.AR.A.at(9n, ccC(p, 1n+i, l, stN(NN, h), stC(CT, NN, h, i)), s), Arr.AR.A.at(9n, stC(CT, NN, h, i), s), Arr.AR.A.at(9n, CT, s), ih, stC.other(CT, NN, h, i, s, hC, hi9, hs9, ne.lt(s, i, hs)))

def lt.of.le.ne(+a: Nat, +b: Nat, +h1: {Nat.is_lt(b, a) == False{} : Bool}, +h2: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 0n) == True{} : Bool}, h1)
    case 1n+(+x) 1n+(+y):
      lt.of.le.ne(x, y, h1, h2)

def add.s(+i: Nat, +p: Nat, +K: Nat, +h: {Nat.is_lt(Nat.add(i, 1n+p), K) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+i, p), K) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(i, p), K), Nat.is_lt(Nat.add(i, 1n+p), K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), h)

def b9(+i: Nat, +p: Nat, +l: List<&2, Nat>, +hb: {Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+i, p), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  add.s(i, p, 1n+Arr.AR.P2(9n), H.lt.le.trans(Nat.add(i, 1n+p), 1n+S.lenl(l), 1n+Arr.AR.P2(9n), hb, Arr.BP.lt.succ.flip(S.lenl(l), Arr.AR.P2(9n), h9)))

# a live symbol's code, read LSB first, is its canonical code MSB first
def CCC(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +mm: Nat, +hmm: {Nat.is_lt(mm, 15n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(S.hfirst(l, 1n+mm), S.hcnt(l, S.lenl(l), 1n+mm)), Arr.AR.P2(d0)) == True{} : Bool}, +s: Nat, +hL: {S.nth(l, s) == 1n+mm : Nat}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +m: Nat, +i: Nat, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +his: {Nat.is_lt(s, i) == False{} : Bool}, +hsm: {Nat.is_lt(s, Nat.add(i, m)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}, +hI: {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+mm)) == Nat.add(S.hfirst(l, 1n+mm), S.hcnt(l, i, 1n+mm)) : Nat}, +b: Bool, +eb: {Nat.is_eq(i, s) == b : Bool}) -> {S.bitsn(1n+mm, Arr.AR.A.at(9n, ccC(m, i, l, NN, CT), s)) == S.hbits(l, s) : List<&2, Bool>}:
  match m b:
    case 0n b:
      +h0 = Equal.trans(Bool, Nat.is_lt(s, i), Nat.is_lt(s, Nat.add(i, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(s, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, Arr.C4.Nat.add_zero(i))), hsm)
      Arr.C1.Bool.clash.tf({S.bitsn(1n+mm, Arr.AR.A.at(9n, ccC(0n, i, l, NN, CT), s)) == S.hbits(l, s) : List<&2, Bool>}, Equal.trans(Bool, True{}, Nat.is_lt(s, i), False{}, Equal.sym(Bool, Nat.is_lt(s, i), True{}, h0), his))
    case 1n+(+p) True{}:
      +ei = K.eqt(i, s, eb)
      +hLi = Equal.trans(Nat, S.nth(l, i), S.nth(l, s), 1n+mm, Equal.cong(Nat, Nat, z => S.nth(l, z), i, s, ei), hL)
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +c = Arr.AR.A.at(4n, NN, 1n+mm)
      +h = S.nth(l, i)
      +R = D.rev_bits(1n+mm, c, 0)
      +eC = Equal.cong(Nat, Arr.D.BT, z => stC(CT, NN, z, i), h, 1n+mm, hLi)
      +a1 = CCa(p, 1n+i, l, stN(NN, h), stC(CT, NN, h, i), stC.perf(CT, NN, h, i, hC), i, H.lt.self0(i), b9(i, p, l, hb, h9))
      +a2 = Equal.cong(Arr.D.BT, U32, T => Arr.AR.A.at(9n, T, i), stC(CT, NN, h, i), Arr.AR.A.put(9n, CT, i, R), eC)
      +a3 = Arr.AR.at.put.same(9n, CT, i, R, hC)
      +eat = Equal.trans(U32, Arr.AR.A.at(9n, ccC(p, 1n+i, l, stN(NN, h), stC(CT, NN, h, i)), i), Arr.AR.A.at(9n, stC(CT, NN, h, i), i), R, a1, Equal.trans(U32, Arr.AR.A.at(9n, stC(CT, NN, h, i), i), Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), i), R, a2, a3))
      +ehc = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, i, z)), h, 1n+mm, hLi)
      +ec = Equal.trans(Nat, U32.to_nat(c), Nat.add(S.hfirst(l, 1n+mm), S.hcnt(l, i, 1n+mm)), S.hcode(l, i), hI, Equal.sym(Nat, S.hcode(l, i), Nat.add(S.hfirst(l, 1n+mm), S.hcnt(l, i, 1n+mm)), ehc))
      +hc = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), S.p2(1n+mm)), Nat.is_lt(S.hcode(l, i), S.p2(1n+mm)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(1n+mm)), U32.to_nat(c), S.hcode(l, i), ec), H.code.lt(l, P, hP, hv, i, mm, hil, hLi, hmm))
      +rb = B.rev.bits(1n+mm, c, hc, Arr.BP.lt.trans(1n+mm, 16n, 32n, hmm, {==}))
      +f1 = Equal.cong(U32, List<&2, Bool>, w => S.bitsn(1n+mm, w), Arr.AR.A.at(9n, ccC(p, 1n+i, l, stN(NN, h), stC(CT, NN, h, i)), i), R, eat)
      +f2 = Equal.cong(Nat, List<&2, Bool>, z => S.msb(1n+mm, z), U32.to_nat(c), S.hcode(l, i), ec)
      +f3 = Equal.cong(Nat, List<&2, Bool>, z => S.msb(z, S.hcode(l, i)), 1n+mm, h, Equal.sym(Nat, h, 1n+mm, hLi))
      %ei : {S.bitsn(1n+mm, Arr.AR.A.at(9n, ccC(1n+p, i, l, NN, CT), _)) == S.hbits(l, _) : List<&2, Bool>}
      Equal.trans(List<&2, Bool>, S.bitsn(1n+mm, Arr.AR.A.at(9n, ccC(p, 1n+i, l, stN(NN, h), stC(CT, NN, h, i)), i)), S.bitsn(1n+mm, R), S.hbits(l, i), f1,
        Equal.trans(List<&2, Bool>, S.bitsn(1n+mm, R), S.msb(1n+mm, U32.to_nat(c)), S.hbits(l, i), rb,
          Equal.trans(List<&2, Bool>, S.msb(1n+mm, U32.to_nat(c)), S.msb(1n+mm, S.hcode(l, i)), S.hbits(l, i), f2, f3)))
    case 1n+(+p) False{}:
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +lis = lt.of.le.ne(i, s, his, eb)
      +hI2 = CN1(d0, hd0, l, H.hv.le15(l, P, hv), mm, hmm, S.hfirst(l, 1n+mm), hB, i, hil, NN, hN, hI)
      +h = S.nth(l, i)
      +hsm2 = Equal.trans(Bool, Nat.is_lt(s, 1n+Nat.add(i, p)), Nat.is_lt(s, Nat.add(i, 1n+p)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(s, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hsm)
      CCC(d0, hd0, l, P, hP, hv, mm, hmm, hB, s, hL, h9, p, 1n+i, add.s(i, p, 1n+S.lenl(l), hb), H.lt.le(i, s, lis), hsm2, stN(NN, h), stN.perf(NN, h, hN), stC(CT, NN, h, i), stC.perf(CT, NN, h, i, hC), hI2, Nat.is_eq(1n+i, s), {==})

# The encoder's table
# -------------------

def NXT(+l: List<&2, Nat>) -> Arr.D.BT:
  nxg(15n, 0n, 0, K.Cz(l), Pk.Zt(4n))

# the codes tb_of stores, by symbol
def CODES(+l: List<&2, Nat>) -> Arr.D.BT:
  ccC(S.lenl(l), 0n, l, NXT(l), Pk.Zt(9n))

def nxg.perf(+m: Nat, +l: Nat, +code: U32, +C: Arr.D.BT, +N: Arr.D.BT, +hN: {Arr.AR.perf(4n, N) == True{} : Bool}) -> {Arr.AR.perf(4n, nxg(m, l, code, C, N)) == True{} : Bool}:
  match m:
    case 0n:
      hN
    case 1n+(+p):
      +cd = U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n)
      nxg.perf(p, 1n+l, cd, C, Arr.AR.A.put(4n, N, 1n+l, cd), Arr.AR.perf.put(4n, N, 1n+l, cd, hN))

# tb_of on a lengths array mirroring l
def TB.ok(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hl: {S.all_le15(l) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hn: {U32.to_nat(nU) == S.lenl(l) : Nat}) -> {D.tb_of(Arr.AR.toArr(Lt), nU) == D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(CODES(l))} : D.Tb}:
  +n = S.lenl(l)
  +G = K.cgl(l, Pk.Zt(4n))
  +cl = K.CL(dl, hd, Lt, hp, l, 0n, 0, {==}, hm, hl, hdl, Pk.Zt(4n), Pk.Zt.perf(4n))
  +sz = Arr.AR.set.ok(4n, Arr.AR.toArr(G), G, {==}, K.cgl.perf(l, Pk.Zt(4n), Pk.Zt.perf(4n)), {==}, 0, 0, {==})
  +nx = NXR(15n, 0n, 0, {==}, {==}, 0, K.Cz(l), K.Cz.perf(l), Pk.Zt(4n), Pk.Zt.perf(4n))
  +cc = CCR(dl, hd, Lt, hp, l, hm, hl, hdl, h9, n, 0n, 0, {==}, H.lt.self0(n), NXT(l), nxg.perf(15n, 0n, 0, K.Cz(l), Pk.Zt(4n), Pk.Zt.perf(4n)), Pk.Zt(9n), Pk.Zt.perf(9n))
  T0 : D.Tb = D.tb_of(Arr.AR.toArr(Lt), nU)
  T1 : D.Tb = D.tb_cs(D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(Pk.Zt(4n))}, 0), nU)
  T2 : D.Tb = D.tb_cs(D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(G)}, nU)
  T3 : D.Tb = D.tb_nx(D.nx_loop(15n, (D.Nx{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(Pk.Zt(4n))}, 0), 0), Arr.AR.toArr(Lt), nU)
  T4 : D.Tb = D.tb_nx(D.Nx{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(NXT(l))}, Arr.AR.toArr(Lt), nU)
  T5 : D.Tb = D.cc_tb(D.cc_loop(n, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(NXT(l)), Arr.AR.toArr(Pk.Zt(9n))}, 0))
  R : D.Tb = D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(CODES(l))}
  +e01a = Equal.cong(Nat, D.Tb, z => D.tb_cs(D.cnt_loop(z, D.Cs{Arr.AR.toArr(Lt), Array.new(U32, 4n, 0)}, 0), nU), U32.to_nat(nU), n, hn)
  +e01b = Equal.cong(Array<U32>, D.Tb, a => D.tb_cs(D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), a}, 0), nU), Array.new(U32, 4n, 0), Arr.AR.toArr(Pk.Zt(4n)), Pk.Zt.new(4n))
  +e12 = Equal.cong(D.Cs, D.Tb, c => D.tb_cs(c, nU), D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(Pk.Zt(4n))}, 0), D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(G)}, cl)
  +e23a = Equal.cong(Array<U32>, D.Tb, a => D.tb_nx(D.nx_loop(15n, (D.Nx{a, Array.new(U32, 4n, 0)}, 0), 0), Arr.AR.toArr(Lt), nU), Array.set(U32, Arr.AR.toArr(G), 0, 0), Arr.AR.toArr(K.Cz(l)), sz)
  +e23b = Equal.cong(Array<U32>, D.Tb, a => D.tb_nx(D.nx_loop(15n, (D.Nx{Arr.AR.toArr(K.Cz(l)), a}, 0), 0), Arr.AR.toArr(Lt), nU), Array.new(U32, 4n, 0), Arr.AR.toArr(Pk.Zt(4n)), Pk.Zt.new(4n))
  +e34 = Equal.cong(D.Nx, D.Tb, x => D.tb_nx(x, Arr.AR.toArr(Lt), nU), D.nx_loop(15n, (D.Nx{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(Pk.Zt(4n))}, 0), 0), D.Nx{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(NXT(l))}, nx)
  +e45a = Equal.cong(Nat, D.Tb, z => D.cc_tb(D.cc_loop(z, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(NXT(l)), Array.new(U32, 9n, 0)}, 0)), U32.to_nat(nU), n, hn)
  +e45b = Equal.cong(Array<U32>, D.Tb, a => D.cc_tb(D.cc_loop(n, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(NXT(l)), a}, 0)), Array.new(U32, 9n, 0), Arr.AR.toArr(Pk.Zt(9n)), Pk.Zt.new(9n))
  +e5R = Equal.cong(D.Cc, D.Tb, c => D.cc_tb(c), D.cc_loop(n, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(NXT(l)), Arr.AR.toArr(Pk.Zt(9n))}, 0), D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(ccN(n, 0n, l, NXT(l))), Arr.AR.toArr(CODES(l))}, cc)
  Equal.trans(D.Tb, T0, D.tb_cs(D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), Array.new(U32, 4n, 0)}, 0), nU), R, e01a,
    Equal.trans(D.Tb, D.tb_cs(D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), Array.new(U32, 4n, 0)}, 0), nU), T1, R, e01b,
      Equal.trans(D.Tb, T1, T2, R, e12,
        Equal.trans(D.Tb, T2, D.tb_nx(D.nx_loop(15n, (D.Nx{Arr.AR.toArr(K.Cz(l)), Array.new(U32, 4n, 0)}, 0), 0), Arr.AR.toArr(Lt), nU), R, e23a,
          Equal.trans(D.Tb, D.tb_nx(D.nx_loop(15n, (D.Nx{Arr.AR.toArr(K.Cz(l)), Array.new(U32, 4n, 0)}, 0), 0), Arr.AR.toArr(Lt), nU), T3, R, e23b,
            Equal.trans(D.Tb, T3, T4, R, e34,
              Equal.trans(D.Tb, T4, D.cc_tb(D.cc_loop(n, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(NXT(l)), Array.new(U32, 9n, 0)}, 0)), R, e45a,
                Equal.trans(D.Tb, D.cc_tb(D.cc_loop(n, D.Cc{Arr.AR.toArr(Lt), Arr.AR.toArr(NXT(l)), Array.new(U32, 9n, 0)}, 0)), T5, R, e45b, e5R))))))))

# Every live symbol's stored code, read LSB first, is its canonical code
# MSB first. d0 bounds the counts (lenl(l) < 2^d0, 16 < d0 < 32).
def codes.ok(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, d0) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +mm: Nat, +hL: {S.nth(l, s) == 1n+mm : Nat}, +hmm: {Nat.is_lt(mm, 15n) == True{} : Bool}) -> {S.bitsn(1n+mm, Arr.AR.A.at(9n, CODES(l), s)) == S.hbits(l, s) : List<&2, Bool>}:
  +F = S.hfirst(l, 1n+mm)
  +W = H.Wd(l, 1n+mm)
  +kr = H.kraft(l, P, hP, hv, 1n+mm, hmm)
  +w2 = Arr.BP.le.lt.trans(W, S.p2(1n+mm), S.p2(2n+mm), kr, p2.dbl(1n+mm))
  +hj = Arr.BP.le.lt.trans(2n+mm, 16n, d0, Arr.BP.lt.succ.flip(2n+mm, 16n, hmm), hd16)
  +w3 = B.toP2(W, 2n+mm, d0, w2, hj)
  +hB = Equal.trans(Bool, Nat.is_lt(Nat.add(F, S.hcnt(l, S.lenl(l), 1n+mm)), Arr.AR.P2(d0)), Nat.is_lt(W, Arr.AR.P2(d0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d0)), Nat.add(F, S.hcnt(l, S.lenl(l), 1n+mm)), W, H.W.eq(l, 1n+mm)), w3)
  +hI = NXb(d0, hd0, l, P, hP, hv, hn, 15n, 0n, 0, {==}, Pk.Zt(4n), Pk.Zt.perf(4n), 1n+mm, {==}, hmm, {==}, Nat.is_eq(1n+mm, 1n), {==})
  +ez = Equal.trans(Nat, Nat.add(F, S.hcnt(l, 0n, 1n+mm)), Nat.add(F, 0n), F, Equal.cong(Nat, Nat, z => Nat.add(F, z), S.hcnt(l, 0n, 1n+mm), 0n, H.hcnt.zero(l, 1n+mm)), Arr.C4.Nat.add_zero(F))
  +hI2 = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, NXT(l), 1n+mm)), F, Nat.add(F, S.hcnt(l, 0n, 1n+mm)), hI, Equal.sym(Nat, Nat.add(F, S.hcnt(l, 0n, 1n+mm)), F, ez))
  CCC(d0, hd0, l, P, hP, hv, mm, hmm, hB, s, hL, h9, S.lenl(l), 0n, H.lt.self0(S.lenl(l)), Arr.V.Lt.no0(s), hs, NXT(l), nxg.perf(15n, 0n, 0, K.Cz(l), Pk.Zt(4n), Pk.Zt.perf(4n)), Pk.Zt(9n), Pk.Zt.perf(9n), hI2, Nat.is_eq(0n, s), {==})

# What a code write hands bw_put: the stored code and length
def TC.ok(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}, -bw: D.Bw, +sU: U32, +hs: {Nat.is_lt(U32.to_nat(sU), Arr.AR.P2(dl)) == True{} : Bool}, +hs9: {Nat.is_lt(U32.to_nat(sU), Arr.AR.P2(9n)) == True{} : Bool}) -> {D.tb_code(bw, D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(CT)}, sU) == D.Ew{D.bw_put(bw, Arr.AR.A.at(9n, CT, U32.to_nat(sU)), Arr.AR.A.at(dl, Lt, U32.to_nat(sU))), D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(CT)}} : D.Ew}:
  +Lv = Arr.AR.A.at(dl, Lt, U32.to_nat(sU))
  +g1 = Arr.AR.get.ok(dl, Arr.AR.toArr(Lt), Lt, {==}, hp, hd, sU, hs)
  +g2 = Arr.AR.get.ok(9n, Arr.AR.toArr(CT), CT, {==}, hC, {==}, sU, hs9)
  Equal.trans(D.Ew, D.tb_at(Array.get(U32, Arr.AR.toArr(Lt), sU), Arr.AR.toArr(CT), bw, sU), D.tb_put(Array.get(U32, Arr.AR.toArr(CT), sU), Arr.AR.toArr(Lt), bw, Lv), D.Ew{D.bw_put(bw, Arr.AR.A.at(9n, CT, U32.to_nat(sU)), Lv), D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(CT)}},
    Equal.cong(Array<U32> & U32, D.Ew, r => D.tb_at(r, Arr.AR.toArr(CT), bw, sU), Array.get(U32, Arr.AR.toArr(Lt), sU), (Arr.AR.toArr(Lt), Lv), g1),
    Equal.cong(Array<U32> & U32, D.Ew, r => D.tb_put(r, Arr.AR.toArr(Lt), bw, Lv), Array.get(U32, Arr.AR.toArr(CT), sU), (Arr.AR.toArr(CT), Arr.AR.A.at(9n, CT, U32.to_nat(sU))), g2))

# the same with eb extra bits ex after the code, in one write
def TCX.ok(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}, -bw: D.Bw, +sU: U32, +ex: U32, +eb: U32, +hs: {Nat.is_lt(U32.to_nat(sU), Arr.AR.P2(dl)) == True{} : Bool}, +hs9: {Nat.is_lt(U32.to_nat(sU), Arr.AR.P2(9n)) == True{} : Bool}) -> {D.tb_code_ex(bw, D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(CT)}, sU, ex, eb) == D.Ew{D.bw_put(bw, U32.or(Arr.AR.A.at(9n, CT, U32.to_nat(sU)), U32.shln(ex, U32.to_nat(Arr.AR.A.at(dl, Lt, U32.to_nat(sU))))), (Arr.AR.A.at(dl, Lt, U32.to_nat(sU)) + eb : U32)), D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(CT)}} : D.Ew}:
  +Lv = Arr.AR.A.at(dl, Lt, U32.to_nat(sU))
  +g1 = Arr.AR.get.ok(dl, Arr.AR.toArr(Lt), Lt, {==}, hp, hd, sU, hs)
  +g2 = Arr.AR.get.ok(9n, Arr.AR.toArr(CT), CT, {==}, hC, {==}, sU, hs9)
  Equal.trans(D.Ew, D.tb_at_ex(Array.get(U32, Arr.AR.toArr(Lt), sU), Arr.AR.toArr(CT), bw, sU, ex, eb), D.tb_put_ex(Array.get(U32, Arr.AR.toArr(CT), sU), Arr.AR.toArr(Lt), bw, Lv, ex, eb), D.Ew{D.bw_put(bw, U32.or(Arr.AR.A.at(9n, CT, U32.to_nat(sU)), U32.shln(ex, U32.to_nat(Lv))), (Lv + eb : U32)), D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(CT)}},
    Equal.cong(Array<U32> & U32, D.Ew, r => D.tb_at_ex(r, Arr.AR.toArr(CT), bw, sU, ex, eb), Array.get(U32, Arr.AR.toArr(Lt), sU), (Arr.AR.toArr(Lt), Lv), g1),
    Equal.cong(Array<U32> & U32, D.Ew, r => D.tb_put_ex(r, Arr.AR.toArr(Lt), bw, Lv, ex, eb), Array.get(U32, Arr.AR.toArr(CT), sU), (Arr.AR.toArr(CT), Arr.AR.A.at(9n, CT, U32.to_nat(sU))), g2))

# the decoder's hn_loop has nx_loop's body: the same next codes
def HNR(+m: Nat, +l: Nat, +lU: U32, +hl: {U32.to_nat(lU) == l : Nat}, +hb: {Nat.is_lt(Nat.add(l, m), 16n) == True{} : Bool}, +code: U32, +C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}, +N: Arr.D.BT, +hN: {Arr.AR.perf(4n, N) == True{} : Bool}) -> {D.hn_loop(m, (D.Hn{Arr.AR.toArr(C), Arr.AR.toArr(N)}, code), lU) == D.Hn{Arr.AR.toArr(C), Arr.AR.toArr(nxg(m, l, code, C, N))} : D.Hn}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +h1l = lt16.l(l, p, hb)
      +hl16 = Arr.BP.lt.trans(l, 1n+l, 16n, H.lt.self0(l), h1l)
      +hlU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(lU), Arr.AR.P2(4n)), Nat.is_lt(l, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(lU), l, hl), hl16)
      +l1 = K.inc(4n, {==}, lU, l, hl, hl16)
      +hl1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((lU + 1 : U32)), Arr.AR.P2(4n)), Nat.is_lt(1n+l, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat((lU + 1 : U32)), 1n+l, l1), h1l)
      +c = Arr.AR.A.at(4n, C, U32.to_nat(lU))
      +cd = U32.shln((code + c : U32), 1n)
      +g1 = Arr.AR.get.ok(4n, Arr.AR.toArr(C), C, {==}, hC, {==}, lU, hlU)
      +s1 = Arr.AR.set.ok(4n, Arr.AR.toArr(N), N, {==}, hN, {==}, (lU + 1 : U32), cd, hl1)
      +ec = Equal.cong(Nat, U32, z => U32.shln((code + Arr.AR.A.at(4n, C, z) : U32), 1n), U32.to_nat(lU), l, hl)
      +cd2 = U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n)
      +N2 = Arr.AR.A.put(4n, N, 1n+l, cd2)
      +ih = HNR(p, 1n+l, (lU + 1 : U32), l1, Equal.trans(Bool, Nat.is_lt(Nat.add(1n+l, p), 16n), Nat.is_lt(Nat.add(l, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(l, p), Nat.add(l, 1n+p), Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), Arr.C4.Nat.add_succ(l, p))), hb), cd2, C, hC, N2, Arr.AR.perf.put(4n, N, 1n+l, cd2, hN))
      L0 : D.Hn = D.hn_loop(p, D.hn_at(Array.get(U32, Arr.AR.toArr(C), lU), Arr.AR.toArr(N), lU, code), (lU + 1 : U32))
      L1 : D.Hn = D.hn_loop(p, (D.Hn{Arr.AR.toArr(C), Array.set(U32, Arr.AR.toArr(N), (lU + 1 : U32), cd)}, cd), (lU + 1 : U32))
      L2 : D.Hn = D.hn_loop(p, (D.Hn{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, N, U32.to_nat((lU + 1 : U32)), cd))}, cd), (lU + 1 : U32))
      L3 : D.Hn = D.hn_loop(p, (D.Hn{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, N, U32.to_nat((lU + 1 : U32)), cd2))}, cd2), (lU + 1 : U32))
      L4 : D.Hn = D.hn_loop(p, (D.Hn{Arr.AR.toArr(C), Arr.AR.toArr(N2)}, cd2), (lU + 1 : U32))
      R : D.Hn = D.Hn{Arr.AR.toArr(C), Arr.AR.toArr(nxg(p, 1n+l, cd2, C, N2))}
      Equal.trans(D.Hn, L0, L1, R, Equal.cong(Array<U32> & U32, D.Hn, r => D.hn_loop(p, D.hn_at(r, Arr.AR.toArr(N), lU, code), (lU + 1 : U32)), Array.get(U32, Arr.AR.toArr(C), lU), (Arr.AR.toArr(C), c), g1),
        Equal.trans(D.Hn, L1, L2, R, Equal.cong(Array<U32>, D.Hn, a => D.hn_loop(p, (D.Hn{Arr.AR.toArr(C), a}, cd), (lU + 1 : U32)), Array.set(U32, Arr.AR.toArr(N), (lU + 1 : U32), cd), Arr.AR.toArr(Arr.AR.A.put(4n, N, U32.to_nat((lU + 1 : U32)), cd)), s1),
          Equal.trans(D.Hn, L2, L3, R, Equal.cong(U32, D.Hn, w => D.hn_loop(p, (D.Hn{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, N, U32.to_nat((lU + 1 : U32)), w))}, w), (lU + 1 : U32)), cd, cd2, ec),
            Equal.trans(D.Hn, L3, L4, R, Equal.cong(Nat, D.Hn, z => D.hn_loop(p, (D.Hn{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, N, z, cd2))}, cd2), (lU + 1 : U32)), U32.to_nat((lU + 1 : U32)), 1n+l, l1), ih))))

