# The BD lists as the lengths sent (PROOF-PLAN.md, coordinator decision
# and "Encoder dispatch"): zero lengths after the last sent one change no
# code, so a dynamic block coded with the full 286 / 30 lengths has the
# same bits as the block carrying only the first HLIT / HDIST of them.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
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
