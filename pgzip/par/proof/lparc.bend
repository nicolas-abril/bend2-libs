# par_complete (par/LAWS-DRAFT.bend, PAR-PLAN.md 12): on a valid gzip file,
# every drive from the decoder's start writes the whole output and ends
# RDone, or writes a prefix of it and fails. ljn's JSTART walks the drive
# with every fact (its GL built here from the law's hypotheses: the member
# fact is the Gzip itself, R4.CH(KOk, True, z, out); the program's
# constants via lev's machine-number lemmas; |z| < 2^29 from 8 |z| < 2^32),
# lcomp's CB turns the walk into Dv.Right.
import Base
import ../../../deflate/SPEC.bend as S
import ../../../gzip-frame/SPEC.bend as G
import ../../../byte-words/lists.bend as BL
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/spec.bend as Sq
import ../../../deflate/proof/reader.bend as Rd
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../../../gzip-frame/proof/gzw9.bend as W9
import ../../../gzip-frame/proof/gzwd.bend as Gw
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lround.bend as Lr
import ./lrz.bend as Lrz
import ./lev.bend as Lev
import ./lcut.bend as Lc
import ./lvw4.bend as Lw4
import ./ljn.bend as Ljn
import ./lcomp.bend as Lcomp

# Sizes
# -----

def E8M(n: Nat) -> {Rd.e8(n) == Nat.mul(8n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(8n, Rd.e8(p)), Nat.add(8n, Nat.mul(8n, p)), Nat.mul(8n, 1n+p),
        Equal.cong(Nat, Nat, x => Nat.add(8n, x), Rd.e8(p), Nat.mul(8n, p), E8M(p)),
        Equal.sym(Nat, Nat.mul(8n, 1n+p), Nat.add(8n, Nat.mul(8n, p)), Arr.V.Mul.add.r(8n, 1n, p)))

def HZ(+Z: Nat, +E: Nat, +eE: {E == 32n : Nat}, +h: {Nat.is_lt(Nat.mul(8n, Z), Arr.AR.P2(E)) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(Z), Arr.C4.Nat.up(E, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, Rd.e8(Z), Nat.mul(8n, Z), E8M(Z)) : {Nat.is_lt(_, Arr.C4.Nat.up(E, 1n)) == True{} : Bool}
  h

def Z29(+Z: Nat, +E: Nat, +eE: {E == 32n : Nat}, +h: {Nat.is_lt(Nat.mul(8n, Z), Arr.AR.P2(E)) == True{} : Bool}) -> {Nat.is_lt(Z, Arr.AR.P2(29n)) == True{} : Bool}:
  Lw4.Z29(Z, E, eE, HZ(Z, E, eE, h))

# |z| as the decoder's U32 size (K a variable: the checker compares closed
# powers of two by expanding them)
def SZG(+z: List<&2, U32>, +K: Nat, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hZ: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(K)) == True{} : Bool}, +h20: {Nat.is_lt(20n, Arr.AR.P2(K)) == True{} : Bool})
    -> {U32.to_nat(BL.len(z)) == Pk.lenn(z) : Nat}:
  +Z = Pk.lenn(z)
  +hx = Lw4.DBL(Nat.add(Z, 20n), K, Nt.addlt(Z, 20n, Arr.AR.P2(K), Nt.lt.le1(Z, Arr.AR.P2(K), hZ), h20))
  +hy : {Nat.is_lt(Nat.add(Z, 20n), Arr.AR.P2(2n+K)) == True{} : Bool} = Nt.le.lt(Nat.add(Z, 20n), Arr.AR.P2(1n+K), Arr.AR.P2(2n+K), Nt.lt.le1(Nat.add(Z, 20n), Arr.AR.P2(1n+K), hx), Arr.AR.p2.lt(1n+K, 2n+K, Nt.lt.self2(1n+K)))
  Equal.trans(Nat, U32.to_nat(BL.len(z)), Pk.lenn(Lk.rev_onto(z, [])), Z, Lk.len.v(z, K, hK2, Nt.lt.le1(Nat.add(Z, 20n), Lk.Bd(K), hy)), Lk.ro.len0(z))

def H20() -> {Nat.is_lt(20n, Arr.AR.P2(29n)) == True{} : Bool}:
  Nt.le.lt(20n, Arr.AR.P2(5n), Arr.AR.P2(29n), {==}, Arr.AR.p2.lt(5n, 29n, {==}))

def SZ(+z: List<&2, U32>, +E: Nat, +eE: {E == 32n : Nat}, +h: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(E)) == True{} : Bool}) -> {U32.to_nat(BL.len(z)) == Pk.lenn(z) : Nat}:
  SZG(z, 29n, {==}, Z29(Pk.lenn(z), E, eE, h), H20())

# the drive's reads: S + 3 (S + C) below 2^(3 + K) for S, C below 2^K
def HWG(+S: Nat, +Cn: Nat, +K: Nat, +E: Nat, +eE: {E == 3n+K : Nat}, +hS: {Nat.is_lt(S, Arr.AR.P2(K)) == True{} : Bool}, +hC: {Nat.is_lt(Cn, Arr.AR.P2(K)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, Cn), Nat.add(Nat.add(S, Cn), Nat.add(S, Cn)))), 1n+Arr.C4.Nat.up(E, 1n)) == True{} : Bool}:
  +A = Nat.add(S, Cn)
  +hA = Lw4.DBL(A, K, Nt.addlt(S, Cn, Arr.AR.P2(K), Nt.lt.le1(S, Arr.AR.P2(K), hS), hC))
  +hS1 = Nt.le.lt(S, Arr.AR.P2(K), Arr.AR.P2(1n+K), Nt.lt.le1(S, Arr.AR.P2(K), hS), Arr.AR.p2.lt(K, 1n+K, Nt.lt.self2(K)))
  +hSA = Lw4.DBL(Nat.add(S, A), 1n+K, Nt.addlt(S, A, Arr.AR.P2(1n+K), Nt.lt.le1(S, Arr.AR.P2(1n+K), hS1), hA))
  +hAA = Lw4.DBL(Nat.add(A, A), 1n+K, Nt.addlt(A, A, Arr.AR.P2(1n+K), Nt.lt.le1(A, Arr.AR.P2(1n+K), hA), hA))
  +hT = Lw4.DBL(Nat.add(Nat.add(S, A), Nat.add(A, A)), 2n+K, Nt.addlt(Nat.add(S, A), Nat.add(A, A), Arr.AR.P2(2n+K), Nt.lt.le1(Nat.add(S, A), Arr.AR.P2(2n+K), hSA), hAA))
  +hU : {Nat.is_lt(Nat.add(S, Nat.add(A, Nat.add(A, A))), Arr.AR.P2(3n+K)) == True{} : Bool} = (%Lev.ASC(S, A, Nat.add(A, A)) : {Nat.is_lt(_, Arr.AR.P2(3n+K)) == True{} : Bool}; hT)
  +hV = Nt.lt.le1(Nat.add(S, Nat.add(A, Nat.add(A, A))), Arr.AR.P2(3n+K), hU)
  %Equal.sym(Nat, E, 3n+K, eE) : {Nat.is_lt(Nat.add(S, Nat.add(A, Nat.add(A, A))), 1n+Arr.C4.Nat.up(_, 1n)) == True{} : Bool}
  hV

def HW(+z: List<&2, U32>, +E: Nat, +eE: {E == 32n : Nat}, +h: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(E)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U32.to_nat(BL.len(z)), Nat.add(Nat.add(U32.to_nat(BL.len(z)), U32.to_nat(524288)), Nat.add(Nat.add(U32.to_nat(BL.len(z)), U32.to_nat(524288)), Nat.add(U32.to_nat(BL.len(z)), U32.to_nat(524288))))), 1n+Arr.C4.Nat.up(E, 1n)) == True{} : Bool}:
  +S = U32.to_nat(BL.len(z))
  +Cn = U32.to_nat(524288)
  +hS : {Nat.is_lt(S, Arr.AR.P2(29n)) == True{} : Bool} = Nt.lt.rw(S, Pk.lenn(z), Arr.AR.P2(29n), SZ(z, E, eE, h), Z29(Pk.lenn(z), E, eE, h))
  +hC20 : {Nat.is_lt(Cn, Arr.AR.P2(20n)) == True{} : Bool} = Lev.LTU(524288, 1048576, Cn, Arr.AR.P2(20n), {==}, Lev.P2U(20n, {==}, 1048576, {==}), {==})
  +hC29 : {Nat.is_lt(Cn, Arr.AR.P2(29n)) == True{} : Bool} = Nt.le.lt(Cn, Arr.AR.P2(20n), Arr.AR.P2(29n), Nt.lt.le1(Cn, Arr.AR.P2(20n), hC20), Arr.AR.p2.lt(20n, 29n, {==}))
  HWG(S, Cn, 29n, E, Equal.trans(Nat, E, 32n, 3n+29n, eE, {==}), hS, hC29)

# The program's constants
# -----------------------

def C5(+lim: U32, +el: {lim == Rn.lim() : U32}) -> {Nat.is_lt(Nat.add(U32.to_nat(C.hist()), 258n), 1n+U32.to_nat(lim)) == True{} : Bool}:
  +l5 : {U32.is_lt((C.hist() + 258 : U32), lim) == True{} : Bool} = (%Equal.sym(U32, lim, Rn.lim(), el) : {U32.is_lt((C.hist() + 258 : U32), _) == True{} : Bool}; {==})
  Nt.lt.le1(Nat.add(U32.to_nat(C.hist()), 258n), U32.to_nat(lim), Lev.LTU((C.hist() + 258 : U32), lim, Nat.add(U32.to_nat(C.hist()), 258n), U32.to_nat(lim), Lev.SUM(C.hist(), 258, U32.to_nat(C.hist()), 258n, {==}, {==}, {==}, {==}), {==}, l5))

def C6(+e: Nat, +ee: {e == 18n : Nat}) -> {Nat.is_lt(8192n, 1n+Arr.AR.P2(e)) == True{} : Bool}:
  Lc.DW(e, (%Equal.sym(Nat, e, 18n, ee) : {Nat.is_lt(12n, _) == True{} : Bool}; {==}))

def C7L(+lim: U32, +el: {lim == Rn.lim() : U32}) -> {Nat.is_lt(U32.to_nat(lim), Arr.AR.P2(20n)) == True{} : Bool}:
  +lL : {U32.is_lt(lim, 1048576) == True{} : Bool} = (%Equal.sym(U32, lim, Rn.lim(), el) : {U32.is_lt(_, 1048576) == True{} : Bool}; {==})
  Lev.LTU(lim, 1048576, U32.to_nat(lim), Arr.AR.P2(20n), {==}, Lev.P2U(20n, {==}, 1048576, {==}), lL)

def C7A(+lim: U32, +el: {lim == Rn.lim() : U32}) -> {U32.to_nat((lim + 15 : U32)) == Nat.add(U32.to_nat(lim), 15n) : Nat}:
  +L = U32.to_nat(lim)
  +h15 : {Nat.is_lt(15n, Arr.AR.P2(20n)) == True{} : Bool} = Nt.le.lt(15n, Arr.AR.P2(4n), Arr.AR.P2(20n), {==}, Arr.AR.p2.lt(4n, 20n, {==}))
  +h21 = Lw4.DBL(Nat.add(L, 15n), 20n, Nt.addlt(L, 15n, Arr.AR.P2(20n), Nt.lt.le1(L, Arr.AR.P2(20n), C7L(lim, el)), h15))
  +h32 : {Nat.is_lt(Nat.add(L, 15n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool} = Nt.le.lt(Nat.add(L, 15n), Arr.AR.P2(1n+20n), Arr.C4.Nat.up(32n, 1n), Nt.lt.le1(Nat.add(L, 15n), Arr.AR.P2(1n+20n), h21), Arr.AR.p2.lt(1n+20n, 32n, {==}))
  Gh.UA(lim, 15, L, 15n, {==}, {==}, h32)

def BDP(+e: Nat) -> {Arr.AR.P2(2n+e) == Lk.Bd(e) : Nat}:
  {==}

def C7(+e: Nat, +lim: U32, +ee: {e == 18n : Nat}, +el: {lim == Rn.lim() : U32}, +f1: {Nat.is_lt(2n+e, 32n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}:
  +pw2 : {Arr.AR.A.pow(2n+e) == 1048576 : U32} = (%Equal.sym(Nat, e, 18n, ee) : {Arr.AR.A.pow(2n+_) == 1048576 : U32}; {==})
  +l7 : {U32.is_lt((lim + 15 : U32), 1048576) == True{} : Bool} = (%Equal.sym(U32, lim, Rn.lim(), el) : {U32.is_lt((_ + 15 : U32), 1048576) == True{} : Bool}; {==})
  Lev.LTU((lim + 15 : U32), 1048576, Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e), C7A(lim, el), Equal.trans(Nat, U32.to_nat(1048576), Arr.AR.P2(2n+e), Lk.Bd(e), Lev.P2U(2n+e, f1, 1048576, pw2), BDP(e)), l7)

# the chain's settings at depth e = 18 and lim = 2^20 - 16 (variables)
def CFG(+e: Nat, +lim: U32, +ee: {e == 18n : Nat}, +el: {lim == Rn.lim() : U32}) -> Lr.CF(U32.to_nat(C.hist()), e, lim, Sq.p2(15n)):
  +f1 : {Nat.is_lt(2n+e, 32n) == True{} : Bool} = (%Equal.sym(Nat, e, 18n, ee) : {Nat.is_lt(2n+_, 32n) == True{} : Bool}; {==})
  +f2 : {Nat.is_lt(e, 32n) == True{} : Bool} = (%Equal.sym(Nat, e, 18n, ee) : {Nat.is_lt(_, 32n) == True{} : Bool}; {==})
  (f1, (f2, ({==}, (Lev.S2U(15n, {==}, C.hist(), {==}), (C5(lim, el), (C6(e, ee), C7(e, lim, ee, el, f1)))))))

# The walk's global facts
# -----------------------

def GL0(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Gzip<z, out>, +h: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool})
    -> Ljn.GL<z, R4.KOk{}, out, Rn.depth(), Rn.lim(), 32n, U32.to_nat(BL.len(z)), U32.to_nat(524288)>:
  Ljn.GL{{==}, 15n, {==}, {==}, 32768, Lev.S2U(15n, {==}, 32768, {==}), {==}, {==}, {==}, {==}, HZ(Pk.lenn(z), 32n, {==}, h),
    U32.to_nat(C.hist()), 29n, CFG(Rn.depth(), Rn.lim(), {==}, {==}), {==}, Z29(Pk.lenn(z), 32n, {==}, h), {==}, v, 31n, {==}, {==}, HW(z, 32n, {==}, h)}

# a gzip file has bytes
def ZNE(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Gzip<z, out>) -> {Nat.is_lt(0n, Pk.lenn(z)) == True{} : Bool}:
  match v:
    case G.One{+m}:
      W9.MSZ(z, out, [], m)
    case G.Many{+o1, +rest, +m, +o2, +k, +ho}:
      Nt.le.lt(0n, Pk.lenn(rest), Pk.lenn(z), {==}, W9.MSZ(z, o1, rest, m))

def GF0(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Gzip<z, out>, +h: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}, +k: U32)
    -> Lrz.GF(Rn.Cf{BL.len(z), 130048, D.pick(U32.is_eq(k, 0), 1, k)}, z):
  +eS = SZ(z, 32n, {==}, h)
  +h0 : {Nat.is_lt(U32.to_nat(0), U32.to_nat(BL.len(z))) == True{} : Bool} = (%Equal.sym(Nat, U32.to_nat(BL.len(z)), Pk.lenn(z), eS) : {Nat.is_lt(0n, _) == True{} : Bool}; ZNE(z, out, v))
  ({==}, (eS, Equal.trans(Bool, U32.is_lt(0, BL.len(z)), Nat.is_lt(U32.to_nat(0), U32.to_nat(BL.len(z))), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(BL.len(z))), U32.is_lt(0, BL.len(z)), Lk.u.lt(0, BL.len(z))), h0)))

# Exported: par_complete
def PCOMP(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Gzip<z, out>, +isb: {S.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool},
    +hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}, +tout: U32, +k: U32, -got: List<&2, U32>, -e: Dv.End, d: Dv.Drive<z, Dv.begin(z, tout, k), got, e>)
    -> Dv.Right<out, got, e>:
  Lcomp.CB(z, R4.KOk{}, out, Rn.depth(), Rn.lim(), 32n, U32.to_nat(BL.len(z)), U32.to_nat(524288), Dv.begin(z, tout, k), got, e,
    Ljn.JSTART(tout, k, got, e, R4.KOk{}, out, Rn.depth(), Rn.lim(), 32n, z, U32.to_nat(524288), GL0(z, out, v, hz), GF0(z, out, v, hz, k), d),
    Gw.GZB(1n+Pk.lenn(z), z, out, Nt.lt.self2(Pk.lenn(z)), v))
