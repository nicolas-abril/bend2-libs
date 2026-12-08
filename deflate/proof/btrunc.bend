# The BD lists as the lengths sent (PROOF-PLAN.md, coordinator decision
# and "Encoder dispatch"): zero lengths after the last sent one change no
# code, so a dynamic block coded with the full 286 / 30 lengths has the
# same bits as the block carrying only the first HLIT / HDIST of them.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ./encblock.bend as E
import ../deflate.bend as D

def lapp(+a: List<&2, Nat>, +b: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Nil{}:
      b
    case Con{+h, +t}:
      Con{h, lapp(t, b)}

# every length zero
def zl(+xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_eq(h, 0n), zl(t))

def nth.app(+a: List<&2, Nat>, +z: List<&2, Nat>, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(a)) == True{} : Bool}) -> {S.nth(lapp(a, z), s) == S.nth(a, s) : Nat}:
  match a s:
    case Nil{} s:
      Arr.C1.Bool.clash.ft({S.nth(lapp([], z), s) == S.nth([], s) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(s, 0n), True{}, Equal.sym(Bool, Nat.is_lt(s, 0n), False{}, Arr.V.Lt.no0(s)), hs))
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+q):
      nth.app(t, z, q, hs)

def nth.z(+z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +s: Nat) -> {Nat.is_eq(S.nth(z, s), 0n) == True{} : Bool}:
  match z s:
    case Nil{} s:
      {==}
    case Con{+h, +t} 0n:
      Arr.BP.and.l(Nat.is_eq(h, 0n), zl(t), hz)
    case Con{+h, +t} 1n+(+q):
      nth.z(t, Arr.BP.and.r(Nat.is_eq(h, 0n), zl(t), hz), q)

# a symbol with a nonzero length in a ++ zeros is inside a
def nz.in(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +s: Nat, +h: {Nat.is_eq(S.nth(lapp(a, z), s), 0n) == False{} : Bool}) -> {Nat.is_lt(s, S.lenl(a)) == True{} : Bool}:
  match a s:
    case Nil{} s:
      Arr.C1.Bool.clash.ft({Nat.is_lt(s, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_eq(S.nth(z, s), 0n), True{}, Equal.sym(Bool, Nat.is_eq(S.nth(z, s), 0n), False{}, h), nth.z(z, hz, s)))
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+q):
      nz.in(t, z, hz, q, h)

def hcnt0(+z: List<&2, Nat>, +l: Nat) -> {S.hcnt(z, 0n, l) == 0n : Nat}:
  match z:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

def hcnt.app(+a: List<&2, Nat>, +z: List<&2, Nat>, +k: Nat, +l: Nat, +hk: {Nat.is_lt(k, 1n+S.lenl(a)) == True{} : Bool}) -> {S.hcnt(lapp(a, z), k, l) == S.hcnt(a, k, l) : Nat}:
  match a k:
    case Nil{} 0n:
      hcnt0(z, l)
    case Nil{} 1n+(+q):
      Arr.C1.Bool.clash.ft({S.hcnt(lapp([], z), 1n+q, l) == S.hcnt([], 1n+q, l) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Arr.V.Lt.no0(q)), hk))
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+q):
      Equal.cong(Nat, Nat, y => Nat.add(Bool.pick(Nat, Nat.is_eq(h, l), 1n, 0n), y), S.hcnt(lapp(t, z), q, l), S.hcnt(t, q, l), hcnt.app(t, z, q, l, hk))

def ne0.s(+h: Nat, +m: Nat, +hz: {Nat.is_eq(h, 0n) == True{} : Bool}) -> {Bool.pick(Nat, Nat.is_eq(h, 1n+m), 1n, 0n) == 0n : Nat}:
  match h:
    case 0n:
      {==}
    case 1n+(+p):
      Arr.C1.Bool.clash.ft({Bool.pick(Nat, Nat.is_eq(1n+p, 1n+m), 1n, 0n) == 0n : Nat}, hz)

def hcnt.z(+z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +k: Nat, +m: Nat) -> {S.hcnt(z, k, 1n+m) == 0n : Nat}:
  match z k:
    case Nil{} k:
      {==}
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+q):
      +e1 = ne0.s(h, m, Arr.BP.and.l(Nat.is_eq(h, 0n), zl(t), hz))
      Equal.trans(Nat, Nat.add(Bool.pick(Nat, Nat.is_eq(h, 1n+m), 1n, 0n), S.hcnt(t, q, 1n+m)), Nat.add(0n, S.hcnt(t, q, 1n+m)), 0n, Equal.cong(Nat, Nat, y => Nat.add(y, S.hcnt(t, q, 1n+m)), Bool.pick(Nat, Nat.is_eq(h, 1n+m), 1n, 0n), 0n, e1), hcnt.z(t, Arr.BP.and.r(Nat.is_eq(h, 0n), zl(t), hz), q, m))

# past a, the zeros count no length 1 + m
def hcnt.past(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +k: Nat, +m: Nat) -> {S.hcnt(lapp(a, z), Nat.add(S.lenl(a), k), 1n+m) == S.hcnt(a, S.lenl(a), 1n+m) : Nat}:
  match a:
    case Nil{}:
      hcnt.z(z, hz, k, m)
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, y => Nat.add(Bool.pick(Nat, Nat.is_eq(h, 1n+m), 1n, 0n), y), S.hcnt(lapp(t, z), Nat.add(S.lenl(t), k), 1n+m), S.hcnt(t, S.lenl(t), 1n+m), hcnt.past(t, z, hz, k, m))

def lenl.app(+a: List<&2, Nat>, +b: List<&2, Nat>) -> {S.lenl(lapp(a, b)) == Nat.add(S.lenl(a), S.lenl(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, y => 1n+y, S.lenl(lapp(t, b)), Nat.add(S.lenl(t), S.lenl(b)), lenl.app(t, b))

def hcount.app(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +l: Nat) -> {S.hcount(lapp(a, z), l) == S.hcount(a, l) : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.trans(Nat, S.hcnt(lapp(a, z), S.lenl(lapp(a, z)), 1n+m), S.hcnt(lapp(a, z), Nat.add(S.lenl(a), S.lenl(z)), 1n+m), S.hcnt(a, S.lenl(a), 1n+m), Equal.cong(Nat, Nat, y => S.hcnt(lapp(a, z), y, 1n+m), S.lenl(lapp(a, z)), Nat.add(S.lenl(a), S.lenl(z)), lenl.app(a, z)), hcnt.past(a, z, hz, S.lenl(z), m))

def hfirst.app(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +l: Nat) -> {S.hfirst(lapp(a, z), l) == S.hfirst(a, l) : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.trans(Nat, Nat.double(Nat.add(S.hfirst(lapp(a, z), m), S.hcount(lapp(a, z), m))), Nat.double(Nat.add(S.hfirst(a, m), S.hcount(lapp(a, z), m))), Nat.double(Nat.add(S.hfirst(a, m), S.hcount(a, m))),
        Equal.cong(Nat, Nat, y => Nat.double(Nat.add(y, S.hcount(lapp(a, z), m))), S.hfirst(lapp(a, z), m), S.hfirst(a, m), hfirst.app(a, z, hz, m)),
        Equal.cong(Nat, Nat, y => Nat.double(Nat.add(S.hfirst(a, m), y)), S.hcount(lapp(a, z), m), S.hcount(a, m), hcount.app(a, z, hz, m)))

def lt.le1(+s: Nat, +n: Nat, +h: {Nat.is_lt(s, n) == True{} : Bool}) -> {Nat.is_lt(s, 1n+n) == True{} : Bool}:
  match s n:
    case 0n n:
      {==}
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      lt.le1(p, q, h)

# zeros past the end change no code
def hbits.app(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(a)) == True{} : Bool}) -> {S.hbits(lapp(a, z), s) == S.hbits(a, s) : List<&2, Bool>}:
  +x = lapp(a, z)
  %Equal.sym(Nat, S.nth(x, s), S.nth(a, s), nth.app(a, z, s, hs)) : {S.msb(_, Nat.add(S.hfirst(x, _), S.hcnt(x, s, _))) == S.hbits(a, s) : List<&2, Bool>}
  %Equal.sym(Nat, S.hfirst(x, S.nth(a, s)), S.hfirst(a, S.nth(a, s)), hfirst.app(a, z, hz, S.nth(a, s))) : {S.msb(S.nth(a, s), Nat.add(_, S.hcnt(x, s, S.nth(a, s)))) == S.hbits(a, s) : List<&2, Bool>}
  %Equal.sym(Nat, S.hcnt(x, s, S.nth(a, s)), S.hcnt(a, s, S.nth(a, s)), hcnt.app(a, z, s, S.nth(a, s), lt.le1(s, S.lenl(a), hs))) : {S.msb(S.nth(a, s), Nat.add(S.hfirst(a, S.nth(a, s)), _)) == S.hbits(a, s) : List<&2, Bool>}
  {==}

def live.in(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +s: U32, +h: {E.live(lapp(a, z), s) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(s), S.lenl(a)) == True{} : Bool}:
  nz.in(a, z, hz, U32.to_nat(s), E.live.nz(lapp(a, z), s, h))

def hb.live(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +s: U32, +h: {E.live(lapp(a, z), s) == True{} : Bool}) -> {S.hbits(lapp(a, z), U32.to_nat(s)) == S.hbits(a, U32.to_nat(s)) : List<&2, Bool>}:
  hbits.app(a, z, hz, U32.to_nat(s), live.in(a, z, hz, s, h))

def enct.app(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +b: List<&2, Nat>, +y: List<&2, Nat>, +hy: {zl(y) == True{} : Bool}, +t: St.Tk, +ht: {E.tkok(lapp(a, z), lapp(b, y), t) == True{} : Bool}) -> {St.enct(lapp(a, z), lapp(b, y), t) == St.enct(a, b, t) : List<&2, Bool>}:
  match t:
    case St.TL{+c}:
      hb.live(a, z, hz, c, Arr.BP.and.r(U32.is_lt(c, 256), E.live(lapp(a, z), c), ht))
    case St.TC{+lc, +lx, +dc, +dx}:
      +L = lapp(a, z)
      +Dd = lapp(b, y)
      +r1 = E.tc.r1(L, Dd, lc, lx, dc, dx, ht)
      +r2 = Arr.BP.and.r(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(L, (257 + lc : U32)), E.live(Dd, dc)))), r1)
      +r3 = Arr.BP.and.r(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(L, (257 + lc : U32)), E.live(Dd, dc))), r2)
      +r4 = Arr.BP.and.r(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(L, (257 + lc : U32)), E.live(Dd, dc)), r3)
      +l1 = Arr.BP.and.l(E.live(L, (257 + lc : U32)), E.live(Dd, dc), r4)
      +l2 = Arr.BP.and.r(E.live(L, (257 + lc : U32)), E.live(Dd, dc), r4)
      +e5 = E.lc.c5(lc, Arr.BP.and.l(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(L, (257 + lc : U32)), E.live(Dd, dc))))), ht))
      +e1 = Equal.trans(List<&2, Bool>, S.hbits(L, Nat.add(257n, U32.to_nat(lc))), S.hbits(L, U32.to_nat((257 + lc : U32))), S.hbits(a, Nat.add(257n, U32.to_nat(lc))),
        Equal.cong(Nat, List<&2, Bool>, q => S.hbits(L, q), Nat.add(257n, U32.to_nat(lc)), U32.to_nat((257 + lc : U32)), Equal.sym(Nat, U32.to_nat((257 + lc : U32)), Nat.add(257n, U32.to_nat(lc)), e5)),
        Equal.trans(List<&2, Bool>, S.hbits(L, U32.to_nat((257 + lc : U32))), S.hbits(a, U32.to_nat((257 + lc : U32))), S.hbits(a, Nat.add(257n, U32.to_nat(lc))), hb.live(a, z, hz, (257 + lc : U32), l1),
          Equal.cong(Nat, List<&2, Bool>, q => S.hbits(a, q), U32.to_nat((257 + lc : U32)), Nat.add(257n, U32.to_nat(lc)), e5)))
      +e2 = hb.live(b, y, hy, dc, l2)
      +X1 = S.bitsn(U32.to_nat(D.len_extra(lc)), lx)
      +X2 = S.bitsn(U32.to_nat(D.dist_extra(dc)), dx)
      Equal.trans(List<&2, Bool>, S.app(S.hbits(L, Nat.add(257n, U32.to_nat(lc))), S.app(X1, S.app(S.hbits(Dd, U32.to_nat(dc)), X2))), S.app(S.hbits(a, Nat.add(257n, U32.to_nat(lc))), S.app(X1, S.app(S.hbits(Dd, U32.to_nat(dc)), X2))), S.app(S.hbits(a, Nat.add(257n, U32.to_nat(lc))), S.app(X1, S.app(S.hbits(b, U32.to_nat(dc)), X2))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, q => S.app(q, S.app(X1, S.app(S.hbits(Dd, U32.to_nat(dc)), X2))), S.hbits(L, Nat.add(257n, U32.to_nat(lc))), S.hbits(a, Nat.add(257n, U32.to_nat(lc))), e1),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, q => S.app(S.hbits(a, Nat.add(257n, U32.to_nat(lc))), S.app(X1, S.app(q, X2))), S.hbits(Dd, U32.to_nat(dc)), S.hbits(b, U32.to_nat(dc)), e2))

def encts.app(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +b: List<&2, Nat>, +y: List<&2, Nat>, +hy: {zl(y) == True{} : Bool}, +heob: {E.live(lapp(a, z), 256) == True{} : Bool}, +ts: List<&2, St.Tk>, +ht: {E.tkoks(lapp(a, z), lapp(b, y), ts) == True{} : Bool}) -> {St.encts(lapp(a, z), lapp(b, y), ts) == St.encts(a, b, ts) : List<&2, Bool>}:
  match ts:
    case Nil{}:
      hb.live(a, z, hz, 256, heob)
    case Con{+t, +r}:
      +h1 = Arr.BP.and.l(E.tkok(lapp(a, z), lapp(b, y), t), E.tkoks(lapp(a, z), lapp(b, y), r), ht)
      +h2 = Arr.BP.and.r(E.tkok(lapp(a, z), lapp(b, y), t), E.tkoks(lapp(a, z), lapp(b, y), r), ht)
      Equal.trans(List<&2, Bool>, S.app(St.enct(lapp(a, z), lapp(b, y), t), St.encts(lapp(a, z), lapp(b, y), r)), S.app(St.enct(a, b, t), St.encts(lapp(a, z), lapp(b, y), r)), S.app(St.enct(a, b, t), St.encts(a, b, r)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, q => S.app(q, St.encts(lapp(a, z), lapp(b, y), r)), St.enct(lapp(a, z), lapp(b, y), t), St.enct(a, b, t), enct.app(a, z, hz, b, y, hy, t, h1)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, q => S.app(St.enct(a, b, t), q), St.encts(lapp(a, z), lapp(b, y), r), St.encts(a, b, r), encts.app(a, z, hz, b, y, hy, heob, r, h2)))

# a dynamic block coded with lit ++ zeros and dst ++ zeros has the bits
# of the block carrying lit and dst
def encb.app(+fin: Bool, +o: Nat, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {zl(z) == True{} : Bool}, +b: List<&2, Nat>, +y: List<&2, Nat>, +hy: {zl(y) == True{} : Bool}, +heob: {E.live(lapp(a, z), 256) == True{} : Bool}, +ts: List<&2, St.Tk>, +ht: {E.tkoks(lapp(a, z), lapp(b, y), ts) == True{} : Bool}) -> {St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lapp(a, z), lapp(b, y), ts}) == St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, a, b, ts}) : List<&2, Bool>}:
  Equal.cong(List<&2, Bool>, List<&2, Bool>, q => S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), q)))))), St.encts(lapp(a, z), lapp(b, y), ts), St.encts(a, b, ts), encts.app(a, z, hz, b, y, hy, heob, ts, ht))
