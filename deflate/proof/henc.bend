# Huffman layer, the encoder's table (tb_of): next codes (nx_loop) and the
# reversed codes (cc_loop), against spec.bend's canonical codes.
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./packed.bend as Pk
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
def cd.ok(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +ls: List<&2, Nat>, +hv: {S.hvalid(ls) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(ls), Arr.AR.P2(d0)) == True{} : Bool}, +l: Nat, +hl: {Nat.is_lt(l, 15n) == True{} : Bool}, +code: U32, +hcode: {U32.to_nat(code) == S.hfirst(ls, l) : Nat}) -> {U32.to_nat(U32.shln((code + Arr.AR.A.at(4n, K.Cz(ls), l) : U32), 1n)) == S.hfirst(ls, 1n+l) : Nat}:
  +c = Arr.AR.A.at(4n, K.Cz(ls), l)
  +hl16 = Arr.BP.lt.trans(l, 15n, 16n, hl, {==})
  +ec = K.Cz.at(d0, hd0, ls, Arr.BP.and.l(S.all_le15(ls), S.kok(ls, 15n, 1n, 1n), hv), hn, l, hl16)
  +F = S.hfirst(ls, l)
  +Cn = S.hcount(ls, l)
  +es = Equal.trans(Nat, Nat.add(U32.to_nat(code), U32.to_nat(c)), Nat.add(F, U32.to_nat(c)), Nat.add(F, Cn), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(c)), U32.to_nat(code), F, hcode), Equal.cong(Nat, Nat, z => Nat.add(F, z), U32.to_nat(c), Cn, ec))
  +ew = Equal.trans(Nat, Nat.add(U32.to_nat(code), U32.to_nat(c)), Nat.add(F, Cn), H.Wd(ls, l), es, H.W.eq(ls, l))
  +kr = H.kraft(ls, hv, l, hl16)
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
def NXb(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +ls: List<&2, Nat>, +hv: {S.hvalid(ls) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(ls), Arr.AR.P2(d0)) == True{} : Bool}, +m: Nat, +l: Nat, +code: U32, +hcode: {U32.to_nat(code) == S.hfirst(ls, l) : Nat}, +N: Arr.D.BT, +hN: {Arr.AR.perf(4n, N) == True{} : Bool}, +j: Nat, +hlj: {Nat.is_lt(l, j) == True{} : Bool}, +hjm: {Nat.is_lt(j, 1n+Nat.add(l, m)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(l, m), 16n) == True{} : Bool}, +b: Bool, +eb: {Nat.is_eq(j, 1n+l) == b : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, nxg(m, l, code, K.Cz(ls), N), j)) == S.hfirst(ls, j) : Nat}:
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
      +v = cd.ok(d0, hd0, ls, hv, hn, l, hl15, code, hcode)
      %Equal.sym(Nat, j, 1n+l, ej) : {U32.to_nat(Arr.AR.A.at(4n, nxg(1n+p, l, code, C, N), _)) == S.hfirst(ls, _) : Nat}
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, nxg(p, 1n+l, cd, C, N2), 1n+l)), U32.to_nat(cd), S.hfirst(ls, 1n+l), Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, nxg(p, 1n+l, cd, C, N2), 1n+l), cd, Equal.trans(U32, Arr.AR.A.at(4n, nxg(p, 1n+l, cd, C, N2), 1n+l), Arr.AR.A.at(4n, N2, 1n+l), cd, a, s)), v)
    case 1n+(+p) False{}:
      +C = K.Cz(ls)
      +cd = U32.shln((code + Arr.AR.A.at(4n, C, l) : U32), 1n)
      +N2 = Arr.AR.A.put(4n, N, 1n+l, cd)
      +hl15 = Arr.V.Lt.mono(l, p, 15n, K.lt.of.add(l, p, 15n, hb))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+l, p), 16n), Nat.is_lt(Nat.add(l, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(l, p), Nat.add(l, 1n+p), Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), Arr.C4.Nat.add_succ(l, p))), hb)
      +hjm2 = Equal.trans(Bool, Nat.is_lt(j, 1n+Nat.add(1n+l, p)), Nat.is_lt(j, 1n+Nat.add(l, 1n+p)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, 1n+z), 1n+Nat.add(l, p), Nat.add(l, 1n+p), Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), Arr.C4.Nat.add_succ(l, p))), hjm)
      NXb(d0, hd0, ls, hv, hn, p, 1n+l, cd, cd.ok(d0, hd0, ls, hv, hn, l, hl15, code, hcode), N2, Arr.AR.perf.put(4n, N, 1n+l, cd, hN), j, lt.ne.succ(l, j, hlj, eb), hjm2, hb2, Nat.is_eq(j, 2n+l), {==})
