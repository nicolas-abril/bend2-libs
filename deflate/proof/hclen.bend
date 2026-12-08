# HCLEN (PROOF-PLAN.md, Header layer): used_ord's count over cl_order
# covers every live code-length length, and hw_loop sends the lengths in
# cl_order, three bits each.
import Base
import ../../proof-kit/array.bend as Arr
import ./header.bend as H
import ../deflate.bend as D

# the values of t at cl_order(k), cl_order(k + 1), ...: n of them
def pseg(n: Nat, +d: Nat, +t: Arr.D.BT, +k: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+(+p):
      Con{Arr.AR.A.at(d, t, U32.to_nat(D.cl_order(k))), pseg(p, d, t, (k + 1 : U32))}

# cl_order(k) .. cl_order(k + n - 1) are below 19
def cob(n: Nat, +k: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(U32.is_lt(D.cl_order(k), 19), cob(p, (k + 1 : U32)))

def cob19() -> {cob(19n, 0) == True{} : Bool}:
  {==}

# lo_loop on the model
def lom(n: Nat, +d: Nat, +t: Arr.D.BT, +last: U32, +k: U32) -> U32:
  match n:
    case 0n:
      last
    case 1n+(+p):
      lom(p, d, t, D.pick(U32.is_ne(Arr.AR.A.at(d, t, U32.to_nat(D.cl_order(k))), 0), (k + 1 : U32), last), (k + 1 : U32))

def ord.lt(+d: Nat, +k: U32, +hc: {U32.is_lt(D.cl_order(k), 19) == True{} : Bool}, +h19: {Nat.is_lt(19n, 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.cl_order(k)), Arr.AR.P2(d)) == True{} : Bool}:
  H.lt.lt1(U32.to_nat(D.cl_order(k)), 19n, Arr.AR.P2(d), H.lt.t(D.cl_order(k), 19, hc), h19)

# lo_loop over an array mirrored by t is lom
def LOL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +h19: {Nat.is_lt(19n, 1n+Arr.AR.P2(d)) == True{} : Bool}, +last: U32, +k: U32, +hc: {cob(n, k) == True{} : Bool}) -> {D.lo_loop(n, D.Lx{Arr.AR.toArr(t), last}, k) == D.Lx{Arr.AR.toArr(t), lom(n, d, t, last, k)} : D.Lx}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +c = D.cl_order(k)
      +h1 = Arr.BP.and.l(U32.is_lt(c, 19), cob(p, (k + 1 : U32)), hc)
      +h2 = Arr.BP.and.r(U32.is_lt(c, 19), cob(p, (k + 1 : U32)), hc)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, c, ord.lt(d, k, h1, h19))
      +v = Arr.AR.A.at(d, t, U32.to_nat(c))
      +l2 = D.pick(U32.is_ne(v, 0), (k + 1 : U32), last)
      Equal.trans(D.Lx, D.lo_loop(p, D.lx_at(Array.get(U32, Arr.AR.toArr(t), c), k, last), (k + 1 : U32)), D.lo_loop(p, D.lx_at((Arr.AR.toArr(t), v), k, last), (k + 1 : U32)), D.Lx{Arr.AR.toArr(t), lom(p, d, t, l2, (k + 1 : U32))},
        Equal.cong(Array<U32> & U32, D.Lx, r => D.lo_loop(p, D.lx_at(r, k, last), (k + 1 : U32)), Array.get(U32, Arr.AR.toArr(t), c), (Arr.AR.toArr(t), v), g),
        LOL(p, d, hd, t, h, h19, l2, (k + 1 : U32), h2))

# lom as a fold over the permuted values
def lmu(+vs: List<&2, U32>, +last: U32, +k: U32) -> U32:
  match vs:
    case Nil{}:
      last
    case Con{+v, +r}:
      lmu(r, D.pick(U32.is_ne(v, 0), (k + 1 : U32), last), (k + 1 : U32))

def lom.lmu(n: Nat, +d: Nat, +t: Arr.D.BT, +last: U32, +k: U32) -> {lom(n, d, t, last, k) == lmu(pseg(n, d, t, k), last, k) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      lom.lmu(p, d, t, D.pick(U32.is_ne(Arr.AR.A.at(d, t, U32.to_nat(D.cl_order(k))), 0), (k + 1 : U32), last), (k + 1 : U32))

# Past the count, every value is zero
# -----------------------------------

def lenv(+xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+h, +t}:
      1n+lenv(t)

def dropn(+L: Nat, +xs: List<&2, U32>) -> List<&2, U32>:
  match L:
    case 0n:
      xs
    case 1n+(+m):
      match xs:
        case Nil{}:
          []
        case Con{+h, +t}:
          dropn(m, t)

def dropn.app(+L: Nat, +ps: List<&2, U32>, +ys: List<&2, U32>, h: {Nat.is_lt(L, 1n+lenv(ps)) == True{} : Bool}) -> {dropn(L, H.napp(ps, ys)) == H.napp(dropn(L, ps), ys) : List<&2, U32>}:
  match L:
    case 0n:
      {==}
    case 1n+(+m):
      match ps:
        case Nil{}:
          Arr.C1.Bool.clash.ft({dropn(1n+m, H.napp([], ys)) == H.napp(dropn(1n+m, []), ys) : List<&2, U32>}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, H.lt0(m)), h))
        case Con{+x, +r}:
          dropn.app(m, r, ys, h)

def dropn.len(+ps: List<&2, U32>) -> {dropn(lenv(ps), ps) == [] : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      dropn.len(r)

def lenv.snoc(+ps: List<&2, U32>, +v: U32) -> {lenv(H.napp(ps, [v])) == 1n+lenv(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, lenv(H.napp(r, [v])), 1n+lenv(r), lenv.snoc(r, v))

# L <= K, and the values from L on are zero
def JJ(+ps: List<&2, U32>, +L: Nat, +K: Nat) -> Bool:
  Bool.and(Nat.is_lt(L, 1n+K), H.allz(dropn(L, ps)))

def JZ.step(c: Bool, +ps: List<&2, U32>, +v: U32, +last: U32, +k: U32, +hc: {U32.is_ne(v, 0) == c : Bool}, +hk: {U32.to_nat(k) == lenv(ps) : Nat}, +e1: {U32.to_nat((k + 1 : U32)) == 1n+U32.to_nat(k) : Nat}, +hj: {JJ(ps, U32.to_nat(last), U32.to_nat(k)) == True{} : Bool}) -> {JJ(H.napp(ps, [v]), U32.to_nat(D.pick(c, (k + 1 : U32), last)), 1n+U32.to_nat(k)) == True{} : Bool}:
  match c:
    case True{}:
      +K = U32.to_nat(k)
      +el = Equal.trans(Nat, 1n+K, 1n+lenv(ps), lenv(H.napp(ps, [v])), Equal.cong(Nat, Nat, z => 1n+z, K, lenv(ps), hk), Equal.sym(Nat, lenv(H.napp(ps, [v])), 1n+lenv(ps), lenv.snoc(ps, v)))
      +ed = Equal.trans(List<&2, U32>, dropn(1n+K, H.napp(ps, [v])), dropn(lenv(H.napp(ps, [v])), H.napp(ps, [v])), [], Equal.cong(Nat, List<&2, U32>, z => dropn(z, H.napp(ps, [v])), 1n+K, lenv(H.napp(ps, [v])), el), dropn.len(H.napp(ps, [v])))
      +ez = Equal.cong(List<&2, U32>, Bool, z => H.allz(z), dropn(1n+K, H.napp(ps, [v])), [], ed)
      %Equal.sym(Nat, U32.to_nat((k + 1 : U32)), 1n+K, e1) : {JJ(H.napp(ps, [v]), _, 1n+K) == True{} : Bool}
      Arr.BP.and.mk(Nat.is_lt(1n+K, 2n+K), H.allz(dropn(1n+K, H.napp(ps, [v]))), H.lt.self(K), ez)
    case False{}:
      +K = U32.to_nat(k)
      +L = U32.to_nat(last)
      +hl = Arr.BP.and.l(Nat.is_lt(L, 1n+K), H.allz(dropn(L, ps)), hj)
      +hz = Arr.BP.and.r(Nat.is_lt(L, 1n+K), H.allz(dropn(L, ps)), hj)
      +v0 = H.ueq(v, 0, H.not.f(U32.is_eq(v, 0), hc))
      +hlp = Equal.trans(Bool, Nat.is_lt(L, 1n+lenv(ps)), Nat.is_lt(L, 1n+K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(L, 1n+z), lenv(ps), K, Equal.sym(Nat, K, lenv(ps), hk)), hl)
      +ed = Equal.trans(List<&2, U32>, dropn(L, H.napp(ps, [v])), H.napp(dropn(L, ps), [v]), H.napp(dropn(L, ps), [0]), dropn.app(L, ps, [v], hlp), Equal.cong(U32, List<&2, U32>, z => H.napp(dropn(L, ps), [z]), v, 0, v0))
      +ez = Equal.trans(Bool, H.allz(dropn(L, H.napp(ps, [v]))), H.allz(H.napp(dropn(L, ps), [0])), True{}, Equal.cong(List<&2, U32>, Bool, z => H.allz(z), dropn(L, H.napp(ps, [v])), H.napp(dropn(L, ps), [0]), ed), H.allz.snoc(dropn(L, ps), hz))
      Arr.BP.and.mk(Nat.is_lt(L, 2n+K), H.allz(dropn(L, H.napp(ps, [v]))), Arr.V.Lt.succ(L, 1n+K, hl), ez)

# folding the rest vs after ps: the invariant holds at the end
def JZ(+vs: List<&2, U32>, +ps: List<&2, U32>, +last: U32, +k: U32, +P: Nat, +hP: {Nat.is_lt(P, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hk: {U32.to_nat(k) == lenv(ps) : Nat}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(k), lenv(vs)), 1n+P) == True{} : Bool}, +hj: {JJ(ps, U32.to_nat(last), U32.to_nat(k)) == True{} : Bool}) -> {JJ(H.napp(ps, vs), U32.to_nat(lmu(vs, last, k)), Nat.add(U32.to_nat(k), lenv(vs))) == True{} : Bool}:
  match vs:
    case Nil{}:
      %Equal.sym(List<&2, U32>, H.napp(ps, []), ps, H.napp.nil(ps)) : {JJ(_, U32.to_nat(last), Nat.add(U32.to_nat(k), 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(U32.to_nat(k), 0n), U32.to_nat(k), H.add0(U32.to_nat(k))) : {JJ(ps, U32.to_nat(last), _) == True{} : Bool}
      hj
    case Con{+v, +r}:
      +K = U32.to_nat(k)
      +b1 = H.bnd.step(K, lenv(r), P, hb)
      +hKP = H.lt.lt1(K, 1n+Nat.add(K, lenv(r)), P, H.le.addr(K, lenv(r)), b1)
      +e1 = H.tn.inc(k, K, {==}, H.lt.sle(K, P, Arr.C4.Nat.up(32n, 1n), hKP, hP))
      +c = U32.is_ne(v, 0)
      +l2 = D.pick(c, (k + 1 : U32), last)
      +ps2 = H.napp(ps, [v])
      +hk2 = Equal.trans(Nat, U32.to_nat((k + 1 : U32)), 1n+K, lenv(ps2), e1, Equal.trans(Nat, 1n+K, 1n+lenv(ps), lenv(ps2), Equal.cong(Nat, Nat, z => 1n+z, K, lenv(ps), hk), Equal.sym(Nat, lenv(ps2), 1n+lenv(ps), lenv.snoc(ps, v))))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((k + 1 : U32)), lenv(r)), 1n+P), Nat.is_lt(1n+Nat.add(K, lenv(r)), 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, lenv(r)), 1n+P), U32.to_nat((k + 1 : U32)), 1n+K, e1), b1)
      +hj2 = Equal.trans(Bool, JJ(ps2, U32.to_nat(l2), U32.to_nat((k + 1 : U32))), JJ(ps2, U32.to_nat(l2), 1n+K), True{}, Equal.cong(Nat, Bool, z => JJ(ps2, U32.to_nat(l2), z), U32.to_nat((k + 1 : U32)), 1n+K, e1), JZ.step(c, ps, v, last, k, {==}, hk, e1, hj))
      +ih = JZ(r, ps2, l2, (k + 1 : U32), P, hP, hk2, hb2, hj2)
      +R = U32.to_nat(lmu(r, l2, (k + 1 : U32)))
      +el = Equal.trans(Nat, Nat.add(U32.to_nat((k + 1 : U32)), lenv(r)), 1n+Nat.add(K, lenv(r)), Nat.add(K, 1n+lenv(r)), Equal.cong(Nat, Nat, z => Nat.add(z, lenv(r)), U32.to_nat((k + 1 : U32)), 1n+K, e1), Equal.sym(Nat, Nat.add(K, 1n+lenv(r)), 1n+Nat.add(K, lenv(r)), Arr.C4.Nat.add_succ(K, lenv(r))))
      +ea = H.napp.assoc(ps, [v], r)
      Equal.trans(Bool, JJ(H.napp(ps, Con{v, r}), R, Nat.add(K, 1n+lenv(r))), JJ(H.napp(ps2, r), R, Nat.add(U32.to_nat((k + 1 : U32)), lenv(r))), True{},
        Equal.trans(Bool, JJ(H.napp(ps, Con{v, r}), R, Nat.add(K, 1n+lenv(r))), JJ(H.napp(ps2, r), R, Nat.add(K, 1n+lenv(r))), JJ(H.napp(ps2, r), R, Nat.add(U32.to_nat((k + 1 : U32)), lenv(r))),
          Equal.cong(List<&2, U32>, Bool, z => JJ(z, R, Nat.add(K, 1n+lenv(r))), H.napp(ps, Con{v, r}), H.napp(ps2, r), Equal.sym(List<&2, U32>, H.napp(ps2, r), H.napp(ps, Con{v, r}), ea)),
          Equal.cong(Nat, Bool, z => JJ(H.napp(ps2, r), R, z), Nat.add(K, 1n+lenv(r)), Nat.add(U32.to_nat((k + 1 : U32)), lenv(r)), Equal.sym(Nat, Nat.add(U32.to_nat((k + 1 : U32)), lenv(r)), Nat.add(K, 1n+lenv(r)), el))),
        ih)

def pseg.len(n: Nat, +d: Nat, +t: Arr.D.BT, +k: U32) -> {lenv(pseg(n, d, t, k)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, lenv(pseg(p, d, t, (k + 1 : U32))), p, pseg.len(p, d, t, (k + 1 : U32)))

# zeros from L on are zeros from any L' >= L on
def dropn.mono(+L: Nat, +L2: Nat, +xs: List<&2, U32>, h: {Nat.is_lt(L2, L) == False{} : Bool}, hz: {H.allz(dropn(L, xs)) == True{} : Bool}) -> {H.allz(dropn(L2, xs)) == True{} : Bool}:
  match L L2:
    case 0n 0n:
      hz
    case 0n 1n+(+m):
      match xs:
        case Nil{}:
          {==}
        case Con{+x, +r}:
          dropn.mono(0n, m, r, H.lt0(m), Arr.BP.and.r(U32.is_eq(x, 0), H.allz(r), hz))
    case 1n+(+l) 0n:
      Arr.C1.Bool.clash.tf({H.allz(dropn(0n, xs)) == True{} : Bool}, h)
    case 1n+(+l) 1n+(+m):
      match xs:
        case Nil{}:
          {==}
        case Con{+x, +r}:
          dropn.mono(l, m, r, h, hz)

# the count HCLEN: at least 4, and the values in cl_order past it are zero
def hcl(+d: Nat, +t: Arr.D.BT) -> U32:
  +R = lmu(pseg(19n, d, t, 0), 0, 0)
  D.pick(U32.is_lt(R, 4), 4, R)

def USEDO(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +h19: {Nat.is_lt(19n, 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {D.used_ord(Arr.AR.toArr(t), 4) == (Arr.AR.toArr(t), hcl(d, t)) : Array<U32> & U32}:
  +e1 = LOL(19n, d, hd, t, h, h19, 0, 0, cob19())
  +e2 = lom.lmu(19n, d, t, 0, 0)
  Equal.trans(Array<U32> & U32, D.lx_of(D.lo_loop(19n, D.Lx{Arr.AR.toArr(t), 0}, 0), 4), D.lx_of(D.Lx{Arr.AR.toArr(t), lom(19n, d, t, 0, 0)}, 4), (Arr.AR.toArr(t), hcl(d, t)),
    Equal.cong(D.Lx, Array<U32> & U32, s => D.lx_of(s, 4), D.lo_loop(19n, D.Lx{Arr.AR.toArr(t), 0}, 0), D.Lx{Arr.AR.toArr(t), lom(19n, d, t, 0, 0)}, e1),
    Equal.cong(U32, Array<U32> & U32, r => D.lx_of(D.Lx{Arr.AR.toArr(t), r}, 4), lom(19n, d, t, 0, 0), lmu(pseg(19n, d, t, 0), 0, 0), e2))

def hcl.pick(c: Bool, +R: U32, +V: List<&2, U32>, +hc: {U32.is_lt(R, 4) == c : Bool}, +hj: {JJ(V, U32.to_nat(R), 19n) == True{} : Bool}) -> {JJ(V, U32.to_nat(D.pick(c, 4, R)), 19n) == True{} : Bool}:
  match c:
    case False{}:
      hj
    case True{}:
      +L = U32.to_nat(R)
      +hz = Arr.BP.and.r(Nat.is_lt(L, 20n), H.allz(dropn(L, V)), hj)
      +hl = Arr.V.Lt.asym(L, 4n, H.lt.t(R, 4, hc))
      Arr.BP.and.mk(Nat.is_lt(4n, 20n), H.allz(dropn(4n, V)), {==}, dropn.mono(L, 4n, V, hl, hz))

# HCLEN <= 19, and every code-length length in cl_order past HCLEN is zero
def HCLZ(+d: Nat, +t: Arr.D.BT, +P: Nat, +hP: {Nat.is_lt(P, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +h19P: {Nat.is_lt(19n, 1n+P) == True{} : Bool}) -> {JJ(pseg(19n, d, t, 0), U32.to_nat(hcl(d, t)), 19n) == True{} : Bool}:
  +V = pseg(19n, d, t, 0)
  +el = pseg.len(19n, d, t, 0)
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(0), lenv(V)), 1n+P), Nat.is_lt(19n, 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), lenv(V), 19n, el), h19P)
  +z = JZ(V, [], 0, 0, P, hP, {==}, hb, {==})
  +R = lmu(V, 0, 0)
  +z2 = Equal.trans(Bool, JJ(V, U32.to_nat(R), 19n), JJ(H.napp([], V), U32.to_nat(R), Nat.add(U32.to_nat(0), lenv(V))), True{}, Equal.cong(Nat, Bool, x => JJ(V, U32.to_nat(R), x), 19n, lenv(V), Equal.sym(Nat, lenv(V), 19n, el)), z)
  hcl.pick(U32.is_lt(R, 4), R, V, {==}, z2)

# hw_loop sends the lengths in cl_order, three bits each
def bwp(+vs: List<&2, U32>, bw: D.Bw) -> D.Bw:
  match vs:
    case Nil{}:
      bw
    case Con{+v, +r}:
      bwp(r, D.bw_put(bw, v, 3))

def HWL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +h19: {Nat.is_lt(19n, 1n+Arr.AR.P2(d)) == True{} : Bool}, bw: D.Bw, +k: U32, +hc: {cob(n, k) == True{} : Bool}) -> {D.hw_loop(n, D.Hw{bw, Arr.AR.toArr(t)}, k) == D.Hw{bwp(pseg(n, d, t, k), bw), Arr.AR.toArr(t)} : D.Hw}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +c = D.cl_order(k)
      +h1 = Arr.BP.and.l(U32.is_lt(c, 19), cob(p, (k + 1 : U32)), hc)
      +h2 = Arr.BP.and.r(U32.is_lt(c, 19), cob(p, (k + 1 : U32)), hc)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, c, ord.lt(d, k, h1, h19))
      +v = Arr.AR.A.at(d, t, U32.to_nat(c))
      Equal.trans(D.Hw, D.hw_loop(p, D.hw_put(Array.get(U32, Arr.AR.toArr(t), c), bw), (k + 1 : U32)), D.hw_loop(p, D.Hw{D.bw_put(bw, v, 3), Arr.AR.toArr(t)}, (k + 1 : U32)), D.Hw{bwp(pseg(p, d, t, (k + 1 : U32)), D.bw_put(bw, v, 3)), Arr.AR.toArr(t)},
        Equal.cong(Array<U32> & U32, D.Hw, r => D.hw_loop(p, D.hw_put(r, bw), (k + 1 : U32)), Array.get(U32, Arr.AR.toArr(t), c), (Arr.AR.toArr(t), v), g),
        HWL(p, d, hd, t, h, h19, D.bw_put(bw, v, 3), (k + 1 : U32), h2))

# fewer rounds keep the bound
def cob.mono(+m: Nat, n: Nat, +k: U32, h: {Nat.is_lt(m, 1n+n) == True{} : Bool}, +hc: {cob(n, k) == True{} : Bool}) -> {cob(m, k) == True{} : Bool}:
  match m n:
    case 0n n:
      {==}
    case 1n+(+q) 0n:
      Arr.C1.Bool.clash.ft({cob(1n+q, k) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, H.lt0(q)), h))
    case 1n+(+q) 1n+(+r):
      +h1 = Arr.BP.and.l(U32.is_lt(D.cl_order(k), 19), cob(r, (k + 1 : U32)), hc)
      +h2 = Arr.BP.and.r(U32.is_lt(D.cl_order(k), 19), cob(r, (k + 1 : U32)), hc)
      Arr.BP.and.mk(U32.is_lt(D.cl_order(k), 19), cob(q, (k + 1 : U32)), h1, cob.mono(q, r, (k + 1 : U32), h, h2))
