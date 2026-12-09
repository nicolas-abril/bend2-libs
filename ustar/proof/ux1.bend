# complete, part 1: SPEC.bend's byte lists as the reader's strings. bs
# turns bytes into a string (str_bytes undoes it, SBB); the reader's
# cstr of a field is SPEC's cstr (CS0); a field splits its block (SPLF)
# with the lengths TKL, FLL; bytes stay bytes (IB.*).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./sl.bend as SL

# Bytes as a string
# -----------------

def bs(l: List<&2, U32>) -> String:
  match l:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, bs(t)}

def SBB(l: List<&2, U32>) -> {BL.str_bytes(bs(l)) == l : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %SBB(t) : {Con{h, BL.str_bytes(bs(t))} == Con{h, _} : List<&2, U32>}
      {==}

def BSL(l: List<&2, U32>) -> {String.length(bs(l)) == Pk.lenn(l) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %BSL(t) : {1n+String.length(bs(t)) == 1n+_ : Nat}
      {==}

def BSA(a: List<&2, U32>, +b: List<&2, U32>) -> {bs(List.append(&2, U32, a, b)) == String.append(bs(a), bs(b)) : String}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %BSA(t, b) : {SCon{Chr{h}, bs(List.append(&2, U32, t, b))} == SCon{Chr{h}, _} : String}
      {==}

def BSC(+l: List<&2, U32>, +h: {U.is_bytes(l) == True{} : Bool}) -> {BL.chars_ok(bs(l)) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +a = Arr.BP.and.l(U32.is_lt(x, 256), U.is_bytes(t), h)
      +b = Arr.BP.and.r(U32.is_lt(x, 256), U.is_bytes(t), h)
      %Equal.sym(Bool, U32.is_lt(x, 256), True{}, a) : {Bool.and(_, BL.chars_ok(bs(t))) == True{} : Bool}
      BSC(t, b)

# The reader's cstr
# -----------------

def CS.go(+b: U32, +t: List<&2, U32>, +acc: String, z: Bool, +ih: {Ustar.cstr(bs(t), SCon{Chr{b}, acc}, Ustar.head_is(bs(t), 0)) == Ustar.srev(SCon{Chr{b}, acc}, bs(U.cstr(t))) : String}) -> {Ustar.cstr(SCon{Chr{b}, bs(t)}, acc, z) == Ustar.srev(acc, bs(List.take(&2, U32, Con{b, t}, U.nul_at.if(z, U.nul_at(t))))) : String}:
  match z:
    case True{}:
      {==}
    case False{}:
      ih

def CS(F: List<&2, U32>, +acc: String) -> {Ustar.cstr(bs(F), acc, Ustar.head_is(bs(F), 0)) == Ustar.srev(acc, bs(U.cstr(F))) : String}:
  match F:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      CS.go(b, t, acc, U32.is_eq(b, 0), CS(t, SCon{Chr{b}, acc}))

def CS0(+F: List<&2, U32>) -> {Ustar.cstr(bs(F), SNil{}, Ustar.head_is(bs(F), 0)) == bs(U.cstr(F)) : String}:
  CS(F, SNil{})

# Fields
# ------

def TKD(l: List<&2, U32>, K: Nat) -> {BL.app(List.take(&2, U32, l, K), List.drop(&2, U32, l, K)) == l : List<&2, U32>}:
  match l:
    case Nil{}:
      match K:
        case 0n:
          {==}
        case 1n+k:
          {==}
    case Con{+x, +t}:
      match K:
        case 0n:
          {==}
        case 1n+(+k):
          %TKD(t, k) : {Con{x, BL.app(List.take(&2, U32, t, k), List.drop(&2, U32, t, k))} == Con{x, _} : List<&2, U32>}
          {==}

# a field splits the block: the bytes before it, it, the bytes after
def SPLF.z(+l: List<&2, U32>, +K: Nat) -> {BL.app(List.take(&2, U32, l, 0n), BL.app(U.field(l, 0n, K), List.drop(&2, U32, l, Nat.add(0n, K)))) == l : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, l, 0n), l, SL.DR0(l)) : {BL.app(List.take(&2, U32, l, 0n), BL.app(List.take(&2, U32, _, K), List.drop(&2, U32, l, K))) == l : List<&2, U32>}
  %Equal.sym(List<&2, U32>, List.take(&2, U32, l, 0n), [], SL.TK0(l)) : {BL.app(_, BL.app(List.take(&2, U32, l, K), List.drop(&2, U32, l, K))) == l : List<&2, U32>}
  TKD(l, K)

def SPLF(l: List<&2, U32>, O: Nat, +K: Nat) -> {BL.app(List.take(&2, U32, l, O), BL.app(U.field(l, O, K), List.drop(&2, U32, l, Nat.add(O, K)))) == l : List<&2, U32>}:
  match l:
    case Nil{}:
      match O:
        case 0n:
          {==}
        case 1n+o:
          {==}
    case Con{+x, +t}:
      match O:
        case 0n:
          SPLF.z(Con{x, t}, K)
        case 1n+(+o):
          %SPLF(t, o, K) : {Con{x, BL.app(List.take(&2, U32, t, o), BL.app(U.field(t, o, K), List.drop(&2, U32, t, Nat.add(o, K))))} == Con{x, _} : List<&2, U32>}
          {==}

def TKL(l: List<&2, U32>, O: Nat, +h: {Nat.is_lt(O, 1n+Pk.lenn(l)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, l, O)) == O : Nat}:
  match l:
    case Nil{}:
      match O:
        case 0n:
          {==}
        case 1n+(+o):
          Nt.lt0.no({Pk.lenn(List.take(&2, U32, [], 1n+o)) == 1n+o : Nat}, o, h)
    case Con{+x, +t}:
      match O:
        case 0n:
          {==}
        case 1n+(+o):
          %TKL(t, o, h) : {1n+Pk.lenn(List.take(&2, U32, t, o)) == 1n+_ : Nat}
          {==}

def DRL(l: List<&2, U32>, O: Nat, +h: {Nat.is_lt(O, 1n+Pk.lenn(l)) == True{} : Bool}) -> {Nat.add(O, Pk.lenn(List.drop(&2, U32, l, O))) == Pk.lenn(l) : Nat}:
  match l:
    case Nil{}:
      match O:
        case 0n:
          {==}
        case 1n+(+o):
          Nt.lt0.no({Nat.add(1n+o, Pk.lenn(List.drop(&2, U32, [], 1n+o))) == 0n : Nat}, o, h)
    case Con{+x, +t}:
      match O:
        case 0n:
          {==}
        case 1n+(+o):
          %DRL(t, o, h) : {1n+Nat.add(o, Pk.lenn(List.drop(&2, U32, t, o))) == 1n+_ : Nat}
          {==}

# the field at O of K bytes has K bytes, O + K within the block
def FLL(+l: List<&2, U32>, +O: Nat, +K: Nat, +h: {Nat.is_lt(Nat.add(O, K), 1n+Pk.lenn(l)) == True{} : Bool}) -> {Pk.lenn(U.field(l, O, K)) == K : Nat}:
  +D = List.drop(&2, U32, l, O)
  +hO = Nt.le.trans(O, Nat.add(O, K), Pk.lenn(l), Nt.le.addr(O, K), h)
  +eD = DRL(l, O, hO)
  +hK = Nt.lt.addl.inv(O, K, 1n+Pk.lenn(D), Nt.lt.sub2(Nat.add(O, K), Nat.add(O, 1n+Pk.lenn(D)), 1n+Pk.lenn(l), Equal.trans(Nat, Nat.add(O, 1n+Pk.lenn(D)), 1n+Nat.add(O, Pk.lenn(D)), 1n+Pk.lenn(l), Arr.C4.Nat.add_succ(O, Pk.lenn(D)), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(O, Pk.lenn(D)), Pk.lenn(l), eD)), h))
  TKL(D, K, hK)

# Bytes
# -----

def IB.l(a: List<&2, U32>, +b: List<&2, U32>, +h: {U.is_bytes(BL.app(a, b)) == True{} : Bool}) -> {U.is_bytes(a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +c = Arr.BP.and.l(U32.is_lt(x, 256), U.is_bytes(BL.app(t, b)), h)
      %Equal.sym(Bool, U32.is_lt(x, 256), True{}, c) : {Bool.and(_, U.is_bytes(t)) == True{} : Bool}
      IB.l(t, b, Arr.BP.and.r(U32.is_lt(x, 256), U.is_bytes(BL.app(t, b)), h))

def IB.r(a: List<&2, U32>, +b: List<&2, U32>, +h: {U.is_bytes(BL.app(a, b)) == True{} : Bool}) -> {U.is_bytes(b) == True{} : Bool}:
  match a:
    case Nil{}:
      h
    case Con{+x, +t}:
      IB.r(t, b, Arr.BP.and.r(U32.is_lt(x, 256), U.is_bytes(BL.app(t, b)), h))

def IB.ok(l: List<&2, U32>, +h: {U.is_bytes(l) == True{} : Bool}) -> {BL.bytes_ok(l) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +c = Arr.BP.and.l(U32.is_lt(x, 256), U.is_bytes(t), h)
      %Equal.sym(Bool, U32.is_lt(x, 256), True{}, c) : {Bool.and(_, BL.bytes_ok(t)) == True{} : Bool}
      IB.ok(t, Arr.BP.and.r(U32.is_lt(x, 256), U.is_bytes(t), h))

# a byte of the block, read past it (Lk.at masks; a byte is its own mask)
def ATB(blk: List<&2, U32>, +W: List<&2, U32>, i: Nat, +hb: {U.is_bytes(blk) == True{} : Bool}, +hi: {Nat.is_lt(i, Pk.lenn(blk)) == True{} : Bool}) -> {Lk.at(BL.app(blk, W), i) == U.at(blk, i) : U32}:
  match blk:
    case Nil{}:
      Nt.lt0.no({Lk.at(BL.app([], W), i) == U.at([], i) : U32}, i, hi)
    case Con{+x, +t}:
      match i:
        case 0n:
          Nt.M255(x, Arr.BP.and.l(U32.is_lt(x, 256), U.is_bytes(t), hb))
        case 1n+(+p):
          ATB(t, W, p, Arr.BP.and.r(U32.is_lt(x, 256), U.is_bytes(t), hb), hi)

# a drop within the list: its first byte, then the next drop
def DRP(l: List<&2, U32>, i: Nat, +h: {Nat.is_lt(i, Pk.lenn(l)) == True{} : Bool}) -> {List.drop(&2, U32, l, i) == Con{U.at(l, i), List.drop(&2, U32, l, 1n+i)} : List<&2, U32>}:
  match l:
    case Nil{}:
      Nt.lt0.no({List.drop(&2, U32, [], i) == Con{U.at([], i), List.drop(&2, U32, [], 1n+i)} : List<&2, U32>}, i, h)
    case Con{+x, +t}:
      match i:
        case 0n:
          %Equal.sym(List<&2, U32>, List.drop(&2, U32, t, 0n), t, SL.DR0(t)) : {Con{x, t} == Con{x, _} : List<&2, U32>}
          {==}
        case 1n+(+p):
          DRP(t, p, h)

# Numbers
# -------

# y b + r in U32, below Bd(D): its value
def UMA(+Y: U32, +b: U32, +r: U32, +Qn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, U32.to_nat(b)), U32.to_nat(r)) == V : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hV: {Nat.is_lt(V, Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat((Y * b + r : U32)) == V : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +M = Nat.mul(Qn, U32.to_nat(b))
  +hVU = Arr.BP.lt.trans(V, Lk.Bd(D), U, hV, Lk.Bd.lt(D, h2))
  +hMV = Nt.lt.sub(Nat.add(M, U32.to_nat(r)), V, Lk.Bd(D), ed, hV)
  +hMU = Arr.V.Lt.mono(M, U32.to_nat(r), U, Nt.lt.sub(Nat.add(M, U32.to_nat(r)), V, U, ed, hVU))
  +eq = Equal.cong(Nat, Nat, z => Nat.mul(z, U32.to_nat(b)), U32.to_nat(Y), Qn, ih)
  +em = Equal.trans(Nat, U32.to_nat((Y * b : U32)), Nat.mul(U32.to_nat(Y), U32.to_nat(b)), M, Nt.mulfit(Y, b, Nt.lt.sub(Nat.mul(U32.to_nat(Y), U32.to_nat(b)), M, U, eq, hMU)), eq)
  Equal.trans(Nat, U32.to_nat((Y * b + r : U32)), Nat.add(M, U32.to_nat(r)), V, Lk.uadd(D, h2, (Y * b : U32), r, M, U32.to_nat(r), em, {==}, hMV), ed)

def le.m8(x: Nat) -> {Nat.is_lt(x, 1n+Nat.mul(x, 8n)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.trans(p, Nat.mul(p, 8n), Nat.add(7n, Nat.mul(p, 8n)), le.m8(p), Nt.le.addl(7n, Nat.mul(p, 8n)))

# octn's loop only grows
def OGM(t: List<&2, U32>, +X: Nat) -> {Nat.is_lt(X, 1n+U.octn.go(t, X)) == True{} : Bool}:
  match t:
    case Nil{}:
      Nt.lt.self(X)
    case Con{+d, +u}:
      +X1 = Nat.add(Nat.mul(X, 8n), U32.to_nat((d - 48 : U32)))
      Nt.le.trans(X, X1, U.octn.go(u, X1), Nt.le.trans(X, Nat.mul(X, 8n), X1, le.m8(X), Nt.le.addr(Nat.mul(X, 8n), U32.to_nat((d - 48 : U32)))), OGM(u, X1))

# oct32's loop is octn's, while octn stays below Bd(D)
def OV(ds: List<&2, U32>, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(U.octn.go(ds, A), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(U.oct32.go(ds, acc)) == U.octn.go(ds, A) : Nat}:
  match ds:
    case Nil{}:
      ha
    case Con{+d, +t}:
      +r = (d - 48 : U32)
      +X = Nat.add(Nat.mul(A, 8n), U32.to_nat(r))
      +hX = Nt.ltB(X, U.octn.go(t, X), Lk.Bd(D), OGM(t, X), hb)
      +e = UMA(acc, 8, r, A, X, ha, {==}, D, h2, hX)
      OV(t, (acc * 8 + r : U32), X, e, D, h2, hb)

# Digits
# ------

def ODH(+c: U32, +s: String, +h: {U.is_odigit(c) == True{} : Bool}) -> {Ustar.head_digit(SCon{Chr{c}, s}) == True{} : Bool}:
  +e = Equal.trans(Bool, U32.is_le(48, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(48))), U32.is_ge(c, 48), Arr.BP.U.le(48, c), Equal.sym(Bool, U32.is_ge(c, 48), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(48))), Nt.uge(c, 48)))
  %e : {Bool.and(_, U32.is_le(c, 55)) == True{} : Bool}
  h

def TRH.k(+t: U32, +s: String, a: Bool, +ea: {U32.is_eq(t, 32) == a : Bool}, +h: {Bool.or(a, U32.is_eq(t, 0)) == True{} : Bool}) -> {Ustar.head_digit(SCon{Chr{t}, s}) == False{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(U32, t, 32, Nt.ueq(t, 32, ea)) : {Ustar.head_digit(SCon{Chr{_}, s}) == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(U32, t, 0, Nt.ueq(t, 0, h)) : {Ustar.head_digit(SCon{Chr{_}, s}) == False{} : Bool}
      {==}

# a space or a NUL is not a digit
def TRH(+t: U32, +s: String, +h: {Bool.or(U32.is_eq(t, 32), U32.is_eq(t, 0)) == True{} : Bool}) -> {Ustar.head_digit(SCon{Chr{t}, s}) == False{} : Bool}:
  TRH.k(t, s, U32.is_eq(t, 32), {==}, h)

# an octal field's digits, then a space or NUL: unoctal reads oct32
def UNO(ds: List<&2, U32>, +t: U32, +u: List<&2, U32>, +acc: U32, +hd: {U.odigits(ds) == True{} : Bool}, +ht: {Ustar.head_digit(SCon{Chr{t}, bs(u)}) == False{} : Bool}) -> {Ustar.unoctal(bs(List.append(&2, U32, ds, Con{t, u})), acc, Ustar.head_digit(bs(List.append(&2, U32, ds, Con{t, u})))) == U.oct32.go(ds, acc) : U32}:
  match ds:
    case Nil{}:
      %Equal.sym(Bool, Ustar.head_digit(SCon{Chr{t}, bs(u)}), False{}, ht) : {Ustar.unoctal(SCon{Chr{t}, bs(u)}, acc, _) == acc : U32}
      {==}
    case Con{+d, +r}:
      +h1 = Arr.BP.and.l(U.is_odigit(d), U.odigits(r), hd)
      +h2 = Arr.BP.and.r(U.is_odigit(d), U.odigits(r), hd)
      +X = bs(List.append(&2, U32, r, Con{t, u}))
      %Equal.sym(Bool, Ustar.head_digit(SCon{Chr{d}, X}), True{}, ODH(d, X, h1)) : {Ustar.unoctal(SCon{Chr{d}, X}, acc, _) == U.oct32.go(r, (acc * 8 + (d - 48) : U32)) : U32}
      UNO(r, t, u, (acc * 8 + (d - 48) : U32), h2, ht)

def OD32.k(+c: U32, +m: U32, b: Bool, +eb: {U32.is_eq(c, m) == b : Bool}, +h: {U32.is_le(48, c) == True{} : Bool}, +hm: {U32.is_le(48, m) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h2 = Equal.trans(Bool, True{}, U32.is_le(48, c), U32.is_le(48, m), Equal.sym(Bool, U32.is_le(48, c), True{}, h), Equal.cong(U32, Bool, z => U32.is_le(48, z), c, m, Nt.ueq(c, m, eb)))
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_le(48, m), False{}, h2, hm))

# an octal digit is neither a space nor a NUL
def OD32(+c: U32, +h: {U.is_odigit(c) == True{} : Bool}) -> {U32.is_eq(c, 32) == False{} : Bool}:
  OD32.k(c, 32, U32.is_eq(c, 32), {==}, Arr.BP.and.l(U32.is_le(48, c), U32.is_le(c, 55), h), {==})

def OD0(+c: U32, +h: {U.is_odigit(c) == True{} : Bool}) -> {U32.is_eq(c, 0) == False{} : Bool}:
  OD32.k(c, 0, U32.is_eq(c, 0), {==}, Arr.BP.and.l(U32.is_le(48, c), U32.is_le(c, 55), h), {==})

def or.t(x: Bool) -> {Bool.or(x, True{}) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# the checksum field (digits, then a space or NUL) agrees with S = oct32
def SOK2(+c: U32, +cs: List<&2, U32>, +t: U32, +u: List<&2, U32>, +S: U32, +hd: {U.odigits(Con{c, cs}) == True{} : Bool}, +ht: {Ustar.head_digit(SCon{Chr{t}, bs(u)}) == False{} : Bool}, +hS: {U.oct32(Con{c, cs}) == S : U32}) -> {Ustar.sum_ok(bs(List.append(&2, U32, Con{c, cs}, Con{t, u})), S) == True{} : Bool}:
  +f = bs(List.append(&2, U32, Con{c, cs}, Con{t, u}))
  +O = Ustar.octal(6n, S, "\0 ")
  +e32 = OD32(c, Arr.BP.and.l(U.is_odigit(c), U.odigits(cs), hd))
  +eu = Equal.trans(U32, Ustar.unoctal(f, 0, Ustar.head_digit(f)), U.oct32(Con{c, cs}), S, UNO(Con{c, cs}, t, u, 0, hd, ht), hS)
  %Equal.sym(Bool, U32.is_eq(c, 32), False{}, e32) : {Bool.or(String.eq(f, O), U32.is_eq(Ustar.unoctal(Ustar.skip_sp_go(f, _), 0, Ustar.head_digit(Ustar.skip_sp_go(f, _))), S)) == True{} : Bool}
  %Equal.sym(U32, Ustar.unoctal(f, 0, Ustar.head_digit(f)), S, eu) : {Bool.or(String.eq(f, O), U32.is_eq(_, S)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(S, S), True{}, Nt.ueqr(S)) : {Bool.or(String.eq(f, O), _) == True{} : Bool}
  or.t(String.eq(f, O))

# a word whose low byte v is not 0 is not 0
def wnz.g(+W: U32, +v: U32, b: Bool, +eb: {U32.is_eq(W, 0) == b : Bool}, +h: {U32.and(U32.shrn(W, 0n), 255) == v : U32}, +hv: {U32.is_eq(v, 0) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +e = Equal.trans(U32, v, U32.and(U32.shrn(W, 0n), 255), 0, Equal.sym(U32, U32.and(U32.shrn(W, 0n), 255), v, h), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, 0n), 255), W, 0, Nt.ueq(W, 0, eb)))
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(v, 0), False{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), 0, v, Equal.sym(U32, v, 0, e)), hv))

def WNZg(+W: U32, +v: U32, +h: {U32.and(U32.shrn(W, 0n), 255) == v : U32}, +hv: {U32.is_eq(v, 0) == False{} : Bool}) -> {U32.is_eq(W, 0) == False{} : Bool}:
  wnz.g(W, v, U32.is_eq(W, 0), {==}, h, hv)
