# tar laws, part 3: the packed archive read as a list. Position
# lenn(pre) + i of rev_onto(app(pre, zs), []) is at(zs, i) (SPX); the reads
# header_at and range make, at the list level: a run of characters (RSi,
# RSs), a run of bytes back to front (URz, TKD), the name up to its first
# NUL (CS), and the two header bytes that are '0' (B100, K56).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../proof-kit/divmod.bend as DM
import ./tar1.bend as T1
import ./tar2.bend as T2
import ../tar.bend as T
import ../ustar.bend as Ustar

# Positions of a packed list
# --------------------------

# byte i of zs, masked; 0 past the end
def at(zs: List<&2, U32>, +i: Nat) -> U32:
  match zs, i:
    case Nil{}, k:
      0
    case Con{z, t}, 0n:
      U32.and(z, 255)
    case Con{z, t}, 1n+p:
      at(t, p)

def sp.top(+b: U32, +r: List<&2, U32>) -> {Pk.Sp(Con{b, r}, Pk.lenn(r)) == U32.and(b, 255) : U32}:
  Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, Pk.lenn(r))), Nat.is_eq(Pk.lenn(r), Pk.lenn(r)), True{}, Pk.eq.refl(Pk.lenn(r)))

def sp.low(+b: U32, +r: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, Pk.lenn(r)) == True{} : Bool}) -> {Pk.Sp(Con{b, r}, j) == Pk.Sp(r, j) : U32}:
  Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, j)), Nat.is_eq(j, Pk.lenn(r)), False{}, Lk.lt.ne(j, Pk.lenn(r), h))

def sp.ro(xs: List<&2, U32>, +acc: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, Pk.lenn(acc)) == True{} : Bool}) -> {Pk.Sp(Lk.rev_onto(xs, acc), j) == Pk.Sp(acc, j) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(U32, Pk.Sp(Lk.rev_onto(t, Con{x, acc}), j), Pk.Sp(Con{x, acc}, j), Pk.Sp(acc, j), sp.ro(t, Con{x, acc}, j, Arr.V.Lt.succ(j, Pk.lenn(acc), h)), sp.low(x, acc, j, h))

# position lenn(acc) + i of zs reversed onto acc
def G(zs: List<&2, U32>, +acc: List<&2, U32>, +i: Nat) -> {Pk.Sp(Lk.rev_onto(zs, acc), Nat.add(Pk.lenn(acc), i)) == at(zs, i) : U32}:
  match zs:
    case Nil{}:
      Pk.Sp.high(acc, Nat.add(Pk.lenn(acc), i), DM.nlt_add(Pk.lenn(acc), i))
    case Con{+z, +t}:
      match i:
        case 0n:
          %Equal.sym(Nat, Nat.add(Pk.lenn(acc), 0n), Pk.lenn(acc), Arr.C4.Nat.add_zero(Pk.lenn(acc))) : {Pk.Sp(Lk.rev_onto(t, Con{z, acc}), _) == U32.and(z, 255) : U32}
          Equal.trans(U32, Pk.Sp(Lk.rev_onto(t, Con{z, acc}), Pk.lenn(acc)), Pk.Sp(Con{z, acc}, Pk.lenn(acc)), U32.and(z, 255), sp.ro(t, Con{z, acc}, Pk.lenn(acc), Lk.lt.self(Pk.lenn(acc))), sp.top(z, acc))
        case 1n+(+p):
          %Equal.sym(Nat, Nat.add(Pk.lenn(acc), 1n+p), 1n+Nat.add(Pk.lenn(acc), p), Arr.C4.Nat.add_succ(Pk.lenn(acc), p)) : {Pk.Sp(Lk.rev_onto(t, Con{z, acc}), _) == at(t, p) : U32}
          G(t, Con{z, acc}, p)

def ro.app(a: List<&2, U32>, +b: List<&2, U32>, +acc: List<&2, U32>) -> {Lk.rev_onto(T.app(a, b), acc) == Lk.rev_onto(b, Lk.rev_onto(a, acc)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      ro.app(t, b, Con{h, acc})

def ro.len(a: List<&2, U32>, +acc: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(a, acc)) == Nat.add(Pk.lenn(a), Pk.lenn(acc)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(t, Con{h, acc})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(acc)), 1n+Nat.add(Pk.lenn(t), Pk.lenn(acc)), ro.len(t, Con{h, acc}), Arr.C4.Nat.add_succ(Pk.lenn(t), Pk.lenn(acc)))

def ro.len0(+a: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(a, [])) == Pk.lenn(a) : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.rev_onto(a, [])), Nat.add(Pk.lenn(a), 0n), Pk.lenn(a), ro.len(a, []), Arr.C4.Nat.add_zero(Pk.lenn(a)))

# the packed archive at lenn(pre) + i
def SPX(+pre: List<&2, U32>, +zs: List<&2, U32>, +i: Nat) -> {Pk.Sp(Lk.rev_onto(T.app(pre, zs), []), Nat.add(Pk.lenn(pre), i)) == at(zs, i) : U32}:
  +RP = Lk.rev_onto(pre, [])
  Equal.trans(U32, Pk.Sp(Lk.rev_onto(T.app(pre, zs), []), Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(zs, RP), Nat.add(Pk.lenn(pre), i)), at(zs, i),
    Equal.cong(List<&2, U32>, U32, l => Pk.Sp(l, Nat.add(Pk.lenn(pre), i)), Lk.rev_onto(T.app(pre, zs), []), Lk.rev_onto(zs, RP), ro.app(pre, zs, [])),
    Equal.trans(U32, Pk.Sp(Lk.rev_onto(zs, RP), Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(zs, RP), Nat.add(Pk.lenn(RP), i)), at(zs, i),
      Equal.cong(Nat, U32, n => Pk.Sp(Lk.rev_onto(zs, RP), Nat.add(n, i)), Pk.lenn(pre), Pk.lenn(RP), Equal.sym(Nat, Pk.lenn(RP), Pk.lenn(pre), ro.len0(pre))),
      G(zs, RP, i)))

def at.app(X: List<&2, U32>, +Y: List<&2, U32>, +i: Nat) -> {at(T.app(X, Y), Nat.add(Pk.lenn(X), i)) == at(Y, i) : U32}:
  match X:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      at.app(t, Y, i)

def at.zeros(n: Nat, +j: Nat) -> {at(T.zeros(n), j) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match j:
        case 0n:
          {==}
        case 1n+(+q):
          at.zeros(p, q)

# Runs of characters
# ------------------

# k characters from position P, reversed onto acc (hs_loop's string)
def RSp(+rs: List<&2, U32>, k: Nat, +P: Nat, acc: String) -> String:
  match k:
    case 0n:
      acc
    case 1n+p:
      RSp(rs, p, 1n+P, SCon{Chr{Pk.Sp(rs, P)}, acc})

def RSi(+zs: List<&2, U32>, k: Nat, +i: Nat, acc: String) -> String:
  match k:
    case 0n:
      acc
    case 1n+p:
      RSi(zs, p, 1n+i, SCon{Chr{at(zs, i)}, acc})

def RSE(+pre: List<&2, U32>, +zs: List<&2, U32>, k: Nat, +i: Nat, +acc: String) -> {RSp(Lk.rev_onto(T.app(pre, zs), []), k, Nat.add(Pk.lenn(pre), i), acc) == RSi(zs, k, i, acc) : String}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +R = Lk.rev_onto(T.app(pre, zs), [])
      +L = Pk.lenn(pre)
      +e1 = Equal.cong(U32, String, c => RSp(R, p, 1n+Nat.add(L, i), SCon{Chr{c}, acc}), Pk.Sp(R, Nat.add(L, i)), at(zs, i), SPX(pre, zs, i))
      +e2 = Equal.cong(Nat, String, n => RSp(R, p, n, SCon{Chr{at(zs, i)}, acc}), 1n+Nat.add(L, i), Nat.add(L, 1n+i), Equal.sym(Nat, Nat.add(L, 1n+i), 1n+Nat.add(L, i), Arr.C4.Nat.add_succ(L, i)))
      Equal.trans(String, RSp(R, p, 1n+Nat.add(L, i), SCon{Chr{Pk.Sp(R, Nat.add(L, i))}, acc}), RSp(R, p, 1n+Nat.add(L, i), SCon{Chr{at(zs, i)}, acc}), RSi(zs, p, 1n+i, SCon{Chr{at(zs, i)}, acc}), e1,
        Equal.trans(String, RSp(R, p, 1n+Nat.add(L, i), SCon{Chr{at(zs, i)}, acc}), RSp(R, p, Nat.add(L, 1n+i), SCon{Chr{at(zs, i)}, acc}), RSi(zs, p, 1n+i, SCon{Chr{at(zs, i)}, acc}), e2,
          RSE(pre, zs, p, 1n+i, SCon{Chr{at(zs, i)}, acc})))

# a run past a prefix
def RSi.app(+X: List<&2, U32>, +Y: List<&2, U32>, k: Nat, +i: Nat, +acc: String) -> {RSi(T.app(X, Y), k, Nat.add(Pk.lenn(X), i), acc) == RSi(Y, k, i, acc) : String}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +L = Pk.lenn(X)
      +Z = T.app(X, Y)
      +e1 = Equal.cong(U32, String, c => RSi(Z, p, 1n+Nat.add(L, i), SCon{Chr{c}, acc}), at(Z, Nat.add(L, i)), at(Y, i), at.app(X, Y, i))
      +e2 = Equal.cong(Nat, String, n => RSi(Z, p, n, SCon{Chr{at(Y, i)}, acc}), 1n+Nat.add(L, i), Nat.add(L, 1n+i), Equal.sym(Nat, Nat.add(L, 1n+i), 1n+Nat.add(L, i), Arr.C4.Nat.add_succ(L, i)))
      Equal.trans(String, RSi(Z, p, 1n+Nat.add(L, i), SCon{Chr{at(Z, Nat.add(L, i))}, acc}), RSi(Z, p, 1n+Nat.add(L, i), SCon{Chr{at(Y, i)}, acc}), RSi(Y, p, 1n+i, SCon{Chr{at(Y, i)}, acc}), e1,
        Equal.trans(String, RSi(Z, p, 1n+Nat.add(L, i), SCon{Chr{at(Y, i)}, acc}), RSi(Z, p, Nat.add(L, 1n+i), SCon{Chr{at(Y, i)}, acc}), RSi(Y, p, 1n+i, SCon{Chr{at(Y, i)}, acc}), e2,
          RSi.app(X, Y, p, 1n+i, SCon{Chr{at(Y, i)}, acc})))

# a string's bytes read back
def RSs(S: String, +post: List<&2, U32>, +acc: String, +h: {T2.cok(S) == True{} : Bool}) -> {RSi(T.app(T.str_bytes(S), post), String.length(S), 0n, acc) == Ustar.srev(S, acc) : String}:
  match S:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +Z = T.app(T.str_bytes(t), post)
      +n = String.length(t)
      +e0 = RSi.app([c], Z, n, 0n, SCon{Chr{U32.and(c, 255)}, acc})
      +e1 = Equal.cong(U32, String, x => RSi(Z, n, 0n, SCon{Chr{x}, acc}), U32.and(c, 255), c, T2.M255(c, Arr.BP.and.l(U32.is_lt(c, 256), T2.cok(t), h)))
      Equal.trans(String, RSi(Con{c, Z}, n, 1n, SCon{Chr{U32.and(c, 255)}, acc}), RSi(Z, n, 0n, SCon{Chr{U32.and(c, 255)}, acc}), Ustar.srev(t, SCon{Chr{c}, acc}), e0,
        Equal.trans(String, RSi(Z, n, 0n, SCon{Chr{U32.and(c, 255)}, acc}), RSi(Z, n, 0n, SCon{Chr{c}, acc}), Ustar.srev(t, SCon{Chr{c}, acc}), e1,
          RSs(t, post, SCon{Chr{c}, acc}, Arr.BP.and.r(U32.is_lt(c, 256), T2.cok(t), h))))

# hs_of's reversal undone
def srev2(+S: String) -> {Ustar.srev(Ustar.srev(S, SNil{}), SNil{}) == S : String}:
  Equal.trans(String, Ustar.srev(Ustar.srev(S, SNil{}), SNil{}), String.append(S, SNil{}), S, T1.srr(S, SNil{}, SNil{}), T1.sapp.nil(S))

# Runs of bytes, back to front
# ----------------------------

# positions P + k - 1 down to P onto acc (unpack_go's list)
def URp(+rs: List<&2, U32>, k: Nat, +P: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      URp(rs, p, P, Con{Pk.Sp(rs, Nat.add(P, p)), acc})

def URz(+zs: List<&2, U32>, k: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      URz(zs, p, Con{at(zs, p), acc})

def URE(+pre: List<&2, U32>, +zs: List<&2, U32>, k: Nat, +acc: List<&2, U32>) -> {URp(Lk.rev_onto(T.app(pre, zs), []), k, Pk.lenn(pre), acc) == URz(zs, k, acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +R = Lk.rev_onto(T.app(pre, zs), [])
      Equal.trans(List<&2, U32>, URp(R, p, Pk.lenn(pre), Con{Pk.Sp(R, Nat.add(Pk.lenn(pre), p)), acc}), URp(R, p, Pk.lenn(pre), Con{at(zs, p), acc}), URz(zs, p, Con{at(zs, p), acc}),
        Equal.cong(U32, List<&2, U32>, x => URp(R, p, Pk.lenn(pre), Con{x, acc}), Pk.Sp(R, Nat.add(Pk.lenn(pre), p)), at(zs, p), SPX(pre, zs, p)),
        URE(pre, zs, p, Con{at(zs, p), acc}))

# the first k bytes, masked, zero past the end
def TK(k: Nat, zs: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      match zs:
        case Nil{}:
          Con{0, TK(p, [])}
        case Con{z, t}:
          Con{U32.and(z, 255), TK(p, t)}

def tk.snoc(zs: List<&2, U32>, p: Nat, +acc: List<&2, U32>) -> {T.app(TK(p, zs), Con{at(zs, p), acc}) == T.app(TK(1n+p, zs), acc) : List<&2, U32>}:
  match zs:
    case Nil{}:
      match p:
        case 0n:
          {==}
        case 1n+(+q):
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, l}, T.app(TK(q, []), Con{0, acc}), T.app(TK(1n+q, []), acc), tk.snoc([], q, acc))
    case Con{+z, +t}:
      match p:
        case 0n:
          {==}
        case 1n+(+q):
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(z, 255), l}, T.app(TK(q, t), Con{at(t, q), acc}), T.app(TK(1n+q, t), acc), tk.snoc(t, q, acc))

def URT(+zs: List<&2, U32>, k: Nat, +acc: List<&2, U32>) -> {URz(zs, k, acc) == T.app(TK(k, zs), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, URz(zs, p, Con{at(zs, p), acc}), T.app(TK(p, zs), Con{at(zs, p), acc}), T.app(TK(1n+p, zs), acc), URT(zs, p, Con{at(zs, p), acc}), tk.snoc(zs, p, acc))

# the data's bytes read back
def TKD(D: List<&2, U32>, +post: List<&2, U32>, +h: {T.bytes_ok(D) == True{} : Bool}) -> {TK(Pk.lenn(D), T.app(D, post)) == D : List<&2, U32>}:
  match D:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +e1 = T2.M255(x, Arr.BP.and.l(U32.is_lt(x, 256), T.bytes_ok(t), h))
      +e2 = TKD(t, post, Arr.BP.and.r(U32.is_lt(x, 256), T.bytes_ok(t), h))
      Equal.trans(List<&2, U32>, Con{U32.and(x, 255), TK(Pk.lenn(t), T.app(t, post))}, Con{x, TK(Pk.lenn(t), T.app(t, post))}, Con{x, t},
        Equal.cong(U32, List<&2, U32>, z => Con{z, TK(Pk.lenn(t), T.app(t, post))}, U32.and(x, 255), x, e1),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, TK(Pk.lenn(t), T.app(t, post)), t, e2))

def URD(+D: List<&2, U32>, +post: List<&2, U32>, +h: {T.bytes_ok(D) == True{} : Bool}) -> {URz(T.app(D, post), Pk.lenn(D), []) == D : List<&2, U32>}:
  +Z = T.app(D, post)
  Equal.trans(List<&2, U32>, URz(Z, Pk.lenn(D), []), T.app(TK(Pk.lenn(D), Z), []), D, URT(Z, Pk.lenn(D), []),
    Equal.trans(List<&2, U32>, T.app(TK(Pk.lenn(D), Z), []), TK(Pk.lenn(D), Z), D, T1.app.nil(TK(Pk.lenn(D), Z)), TKD(D, post, h)))

# The name up to its NUL
# ----------------------

def ne0n(C: Nat, +h: {Nat.is_lt(0n, C) == True{} : Bool}) -> {Cmp.is_eq(Nat.cmp(C, 0n)) == False{} : Bool}:
  match C:
    case 0n:
      Arr.C1.Bool.clash.ft({Cmp.is_eq(Nat.cmp(0n, 0n)) == False{} : Bool}, h)
    case 1n+(+x):
      {==}

def ne0(+c: U32, +h: {U32.is_lt(0, c) == True{} : Bool}) -> {U32.is_eq(c, 0) == False{} : Bool}:
  Equal.trans(Bool, Cmp.is_eq(U32.cmp(c, 0)), Cmp.is_eq(Nat.cmp(U32.to_nat(c), U32.to_nat(0))), False{},
    Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(c, 0), Nat.cmp(U32.to_nat(c), U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(c), U32.to_nat(0)), U32.cmp(c, 0), Arr.BP.U.cmp(c, 0))),
    ne0n(U32.to_nat(c), T1.u.lt(0, c, h)))

# cstr stops at the first NUL past the name
def CS(s: String, +k: U32, +acc: String, +Z: String, +hs: {T.str_ok(s, k) == True{} : Bool}, +hz: {Ustar.head_is(Z, 0) == True{} : Bool}) -> {Ustar.cstr(String.append(s, Z), acc, Ustar.head_is(String.append(s, Z), 0)) == Ustar.srev(acc, s) : String}:
  match s:
    case SNil{}:
      match Z:
        case SNil{}:
          {==}
        case SCon{+zh, +zt}:
          %Equal.sym(Bool, Ustar.head_is(SCon{zh, zt}, 0), True{}, hz) : {Ustar.cstr(SCon{zh, zt}, acc, _) == Ustar.srev(acc, SNil{}) : String}
          {==}
    case SCon{Chr{+c}, +t}:
      %Equal.sym(Bool, U32.is_eq(c, 0), False{}, ne0(c, T1.so.z(k, c, t, hs))) : {Ustar.cstr(SCon{Chr{c}, String.append(t, Z)}, acc, _) == Ustar.srev(acc, SCon{Chr{c}, t}) : String}
      CS(t, (k + 1 : U32), SCon{Chr{c}, acc}, Z, T1.so.t(k, c, t, hs), hz)

def hz.sf(k: Nat, +s: String, +h: {Ustar.head_is(s, 0) == True{} : Bool}) -> {Ustar.head_is(Ustar.sfill(k, 0, s), 0) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      hz.sf(p, SCon{Chr{0}, s}, {==})

# the name field's name
def NAME(+name: String, +h: {T.str_ok(name, 0) == True{} : Bool}) -> {Ustar.cstr(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), SNil{}, Ustar.head_is(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), 0)) == name : String}:
  CS(name, 0, SNil{}, Ustar.sfill(T1.fsn(name), 0, SNil{}), h, hz.sf(T1.fsn(name), SNil{}, {==}))

# Header bytes
# ------------

# byte 100 (the mode's first digit) and 156 (the kind) are '0'
def B100(+F: String, +size: U32, +rest: List<&2, U32>) -> {at(T.app(T.str_bytes(T1.HT(F, size)), rest), 0n) == 48 : U32}:
  {==}

def K56(+F: String, +size: U32, +rest: List<&2, U32>) -> {at(T.app(T.str_bytes(T1.HT(F, size)), rest), 56n) == 48 : U32}:
  {==}

def B100t(+c: U32, +F: String, +size: U32, +rest: List<&2, U32>) -> {at(T.app(T.str_bytes(T1.HTt(c, F, size)), rest), 0n) == 48 : U32}:
  {==}

def K56t(+c: U32, +F: String, +size: U32, +rest: List<&2, U32>) -> {at(T.app(T.str_bytes(T1.HTt(c, F, size)), rest), 56n) == U32.and(c, 255) : U32}:
  {==}
