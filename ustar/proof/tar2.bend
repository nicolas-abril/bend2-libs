# tar laws, part 2: U32 arithmetic. A byte below 256 is its own mask; an
# octal digit 48 + v % 8 (DG); unoctal reads octal(11n, size, "\0") back
# as size (UNO); a member's size plus its padding is a multiple of 4 (PAD).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/divmod.bend as DM
import ./tar1.bend as T1
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# Small facts
# -----------

def lt.self.dbl(Y: Nat) -> {Nat.is_lt(Y, 1n+Nat.double(Y)) == True{} : Bool}:
  match Y:
    case 0n:
      {==}
    case 1n+(+y):
      Arr.V.Lt.succ(y, 1n+Nat.double(y), lt.self.dbl(y))

def lt.dbl(+X: Nat, +Y: Nat, +h: {Nat.is_lt(X, Y) == True{} : Bool}) -> {Nat.is_lt(X, Nat.double(Y)) == True{} : Bool}:
  DM.lt.le(X, Y, Nat.double(Y), h, lt.self.dbl(Y))

def mul8(Q: Nat) -> {Nat.mul(Q, 8n) == Nat.double(Nat.double(Nat.double(Q))) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 8n+z, Nat.mul(q, 8n), Nat.double(Nat.double(Nat.double(q))), mul8(q))

def MULDD(K: Nat, +M: Nat) -> {Nat.mul(K, Nat.double(Nat.double(M))) == Nat.double(Nat.double(Nat.mul(K, M))) : Nat}:
  match K:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.trans(Nat, Nat.add(Nat.double(Nat.double(M)), Nat.mul(k, Nat.double(Nat.double(M)))), Nat.add(Nat.double(Nat.double(M)), Nat.double(Nat.double(Nat.mul(k, M)))), Nat.double(Nat.double(Nat.add(M, Nat.mul(k, M)))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.double(Nat.double(M)), z), Nat.mul(k, Nat.double(Nat.double(M))), Nat.double(Nat.double(Nat.mul(k, M))), MULDD(k, M)),
        Equal.sym(Nat, Nat.double(Nat.double(Nat.add(M, Nat.mul(k, M)))), Nat.add(Nat.double(Nat.double(M)), Nat.double(Nat.double(Nat.mul(k, M)))), Nt.DDA(M, Nat.mul(k, M))))

# Division facts
# --------------

def d8.eq(+v: U32) -> {Nat.add(Nat.mul(U32.to_nat((v / 8 : U32)), 8n), U32.to_nat((v % 8 : U32))) == U32.to_nat(v) : Nat}:
  Nt.ud.eq(v, 8, DM.div.ok(v, 8, {==}, {==}))

def d8.lt(+v: U32) -> {Nat.is_lt(U32.to_nat((v % 8 : U32)), 8n) == True{} : Bool}:
  Nt.ud.lt(v, 8, DM.div.ok(v, 8, {==}, {==}))

# a below b: a % b is a
def mods.k(Qd: Nat, +B: Nat, +Rm: Nat, +A: Nat, +e: {Nat.add(Nat.mul(Qd, B), Rm) == A : Nat}, +h: {Nat.is_lt(A, B) == True{} : Bool}) -> {Rm == A : Nat}:
  match Qd:
    case 0n:
      e
    case 1n+(+q):
      +X = Nat.mul(q, B)
      +e2 = Equal.trans(Nat, Nat.add(B, Nat.add(X, Rm)), Nat.add(Nat.add(B, X), Rm), A, Equal.sym(Nat, Nat.add(Nat.add(B, X), Rm), Nat.add(B, Nat.add(X, Rm)), Arr.C4.Nat.add_assoc(B, X, Rm)), e)
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(B, Nat.add(X, Rm)), B), Nat.is_lt(A, B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(B, Nat.add(X, Rm)), A, e2), h)
      Arr.C1.Bool.clash.ft({Rm == A : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(B, Nat.add(X, Rm)), B), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(B, Nat.add(X, Rm)), B), False{}, DM.nlt_add(B, Nat.add(X, Rm))), h2))

def mod512.small(+a: U32, +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(512)) == True{} : Bool}) -> {U32.to_nat((a % 512 : U32)) == U32.to_nat(a) : Nat}:
  mods.k(U32.to_nat((a / 512 : U32)), U32.to_nat(512), U32.to_nat((a % 512 : U32)), U32.to_nat(a), Nt.d512.eq(a), h)

# Octal digits
# ------------

def dig(+c: U32) -> Bool:
  Bool.and(U32.is_ge(c, 48), U32.is_le(c, 55))

def dga(+r: U32) -> Bool:
  Bool.and(Bool.and(U32.is_lt((48 + r : U32), 256), dig((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r))

def dg.k(R: Nat, +r: U32, +hr: {U32.to_nat(r) == R : Nat}, hR: {Nat.is_lt(R, 8n) == True{} : Bool}) -> {dga(r) == True{} : Bool}:
  match R:
    case 0n:
      %Equal.sym(U32, r, 0, Nt.uinj(r, 0, hr)) : {dga(_) == True{} : Bool}
      {==}
    case 1n+(+R1):
      match R1:
        case 0n:
          %Equal.sym(U32, r, 1, Nt.uinj(r, 1, hr)) : {dga(_) == True{} : Bool}
          {==}
        case 1n+(+R2):
          match R2:
            case 0n:
              %Equal.sym(U32, r, 2, Nt.uinj(r, 2, hr)) : {dga(_) == True{} : Bool}
              {==}
            case 1n+(+R3):
              match R3:
                case 0n:
                  %Equal.sym(U32, r, 3, Nt.uinj(r, 3, hr)) : {dga(_) == True{} : Bool}
                  {==}
                case 1n+(+R4):
                  match R4:
                    case 0n:
                      %Equal.sym(U32, r, 4, Nt.uinj(r, 4, hr)) : {dga(_) == True{} : Bool}
                      {==}
                    case 1n+(+R5):
                      match R5:
                        case 0n:
                          %Equal.sym(U32, r, 5, Nt.uinj(r, 5, hr)) : {dga(_) == True{} : Bool}
                          {==}
                        case 1n+(+R6):
                          match R6:
                            case 0n:
                              %Equal.sym(U32, r, 6, Nt.uinj(r, 6, hr)) : {dga(_) == True{} : Bool}
                              {==}
                            case 1n+(+R7):
                              match R7:
                                case 0n:
                                  %Equal.sym(U32, r, 7, Nt.uinj(r, 7, hr)) : {dga(_) == True{} : Bool}
                                  {==}
                                case 1n+(+R8):
                                  Arr.C1.Bool.clash.ft({dga(r) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(R8, 0n), True{}, Equal.sym(Bool, Nat.is_lt(R8, 0n), False{}, Arr.V.Lt.no0(R8)), hR))

def dg(+v: U32) -> {dga((v % 8 : U32)) == True{} : Bool}:
  dg.k(U32.to_nat((v % 8 : U32)), (v % 8 : U32), {==}, d8.lt(v))

def dg.lt(+v: U32) -> {U32.is_lt((48 + v % 8 : U32), 256) == True{} : Bool}:
  +r = (v % 8 : U32)
  Arr.BP.and.l(U32.is_lt((48 + r : U32), 256), dig((48 + r : U32)), Arr.BP.and.l(Bool.and(U32.is_lt((48 + r : U32), 256), dig((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), dg(v)))

def dg.dig(+v: U32) -> {dig((48 + v % 8 : U32)) == True{} : Bool}:
  +r = (v % 8 : U32)
  Arr.BP.and.r(U32.is_lt((48 + r : U32), 256), dig((48 + r : U32)), Arr.BP.and.l(Bool.and(U32.is_lt((48 + r : U32), 256), dig((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), dg(v)))

def dg.sub(+v: U32) -> {((48 + v % 8 : U32) - 48 : U32) == (v % 8 : U32) : U32}:
  +r = (v % 8 : U32)
  Nt.ueq(((48 + r : U32) - 48 : U32), r, Arr.BP.and.r(Bool.and(U32.is_lt((48 + r : U32), 256), dig((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), dg(v)))

# Strings of bytes and of digits
# ------------------------------

# every character an octal digit
def alld(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(dig(c), alld(t))

def cok.oct(k: Nat, +v: U32, +tail: String, +h: {BL.chars_ok(tail) == True{} : Bool}) -> {BL.chars_ok(Ustar.octal(k, v, tail)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      cok.oct(p, (v / 8 : U32), SCon{Chr{(48 + v % 8 : U32)}, tail}, Arr.BP.and.mk(U32.is_lt((48 + v % 8 : U32), 256), BL.chars_ok(tail), dg.lt(v), h))

def alld.oct(k: Nat, +v: U32, +tail: String, +h: {alld(tail) == True{} : Bool}) -> {alld(Ustar.octal(k, v, tail)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      alld.oct(p, (v / 8 : U32), SCon{Chr{(48 + v % 8 : U32)}, tail}, Arr.BP.and.mk(dig((48 + v % 8 : U32)), alld(tail), dg.dig(v), h))

def cok.sfill(k: Nat, +s: String, +h: {BL.chars_ok(s) == True{} : Bool}) -> {BL.chars_ok(Ustar.sfill(k, 0, s)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      cok.sfill(p, SCon{Chr{0}, s}, h)

def cok.name(s: String, +k: U32, +h: {T.str_ok(s, k) == True{} : Bool}) -> {BL.chars_ok(s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      Arr.BP.and.mk(U32.is_lt(c, 256), BL.chars_ok(t), T1.so.b(k, c, t, h), cok.name(t, (k + 1 : U32), T1.so.t(k, c, t, h)))

# the name field's characters are bytes
def cok.F(+s: String, +h: {T.str_ok(s, 0) == True{} : Bool}) -> {BL.chars_ok(String.append(s, Ustar.sfill(T1.fsn(s), 0, SNil{}))) == True{} : Bool}:
  Lk.chars_ok.app(s, Ustar.sfill(T1.fsn(s), 0, SNil{}), cok.name(s, 0, h), cok.sfill(T1.fsn(s), SNil{}, {==}))

# Reading the size back
# ---------------------

# unoctal's step on every character
def uall(s: String, +acc: U32) -> U32:
  match s:
    case SNil{}:
      acc
    case SCon{Chr{c}, t}:
      uall(t, (acc * 8 + (c - 48) : U32))

def OA(k: Nat, +v: U32, +tail: String) -> {Ustar.octal(k, v, tail) == String.append(Ustar.octal(k, v, SNil{}), tail) : String}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +q = (v / 8 : U32)
      +dc = (48 + v % 8 : U32)
      +X = Ustar.octal(p, q, SNil{})
      Equal.trans(String, Ustar.octal(p, q, SCon{Chr{dc}, tail}), String.append(X, SCon{Chr{dc}, tail}), String.append(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), tail), OA(p, q, SCon{Chr{dc}, tail}),
        Equal.sym(String, String.append(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), tail), String.append(X, SCon{Chr{dc}, tail}),
          Equal.trans(String, String.append(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), tail), String.append(String.append(X, SCon{Chr{dc}, SNil{}}), tail), String.append(X, SCon{Chr{dc}, tail}),
            Equal.cong(String, String, z => String.append(z, tail), Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), OA(p, q, SCon{Chr{dc}, SNil{}})),
            T1.sapp.assoc(X, SCon{Chr{dc}, SNil{}}, tail))))

def uall.app(a: String, +b: String, +acc: U32) -> {uall(String.append(a, b), acc) == uall(b, uall(a, acc)) : U32}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      uall.app(t, b, (acc * 8 + (c - 48) : U32))

# unoctal through a run of digits
def UA(X: String, +Y: String, +acc: U32, +h: {alld(X) == True{} : Bool}) -> {Ustar.unoctal(String.append(X, Y), acc, Ustar.head_digit(String.append(X, Y))) == Ustar.unoctal(Y, uall(X, acc), Ustar.head_digit(Y)) : U32}:
  match X:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(dig(c), alld(t), h)
      +h2 = Arr.BP.and.r(dig(c), alld(t), h)
      %Equal.sym(Bool, dig(c), True{}, h1) : {Ustar.unoctal(SCon{Chr{c}, String.append(t, Y)}, acc, _) == Ustar.unoctal(Y, uall(t, (acc * 8 + (c - 48) : U32)), Ustar.head_digit(Y)) : U32}
      UA(t, Y, (acc * 8 + (c - 48) : U32), h2)

def T3(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      3n+T3(p)

# 8^k
def E8(+k: Nat) -> Nat:
  Arr.C4.Nat.up(T3(k), 1n)

def dbl3.lt(+a: Nat, +b: Nat) -> {Nat.is_lt(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(b)))) == Nat.is_lt(a, b) : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(b)))), Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(a, b), Arr.BP.dbl.lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))),
    Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(Nat.double(a), Nat.double(b)), Nat.is_lt(a, b), Arr.BP.dbl.lt(Nat.double(a), Nat.double(b)), Arr.BP.dbl.lt(a, b)))

def uv.em(+Y: U32, +Qn: Nat, +Rn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, 8n), Rn) == V : Nat}, +hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((Y * 8 : U32)) == Nat.mul(Qn, 8n) : Nat}:
  Equal.trans(Nat, U32.to_nat((Y * 8 : U32)), Nat.mul(U32.to_nat(Y), U32.to_nat(8)), Nat.mul(Qn, 8n),
    Nt.mulfit(Y, 8, Nt.lt.sub(Nat.mul(U32.to_nat(Y), U32.to_nat(8)), Nat.mul(Qn, 8n), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => Nat.mul(z, 8n), U32.to_nat(Y), Qn, ih), Arr.V.Lt.mono(Nat.mul(Qn, 8n), Rn, Arr.C4.Nat.up(32n, 1n), Nt.lt.sub(Nat.add(Nat.mul(Qn, 8n), Rn), V, Arr.C4.Nat.up(32n, 1n), ed, hV)))),
    Equal.cong(Nat, Nat, z => Nat.mul(z, 8n), U32.to_nat(Y), Qn, ih))

def uv.ea(+Y: U32, +Qn: Nat, +Rn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, 8n), Rn) == V : Nat}, +hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.add(U32.to_nat((Y * 8 : U32)), Rn) == V : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat((Y * 8 : U32)), Rn), Nat.add(Nat.mul(Qn, 8n), Rn), V, Equal.cong(Nat, Nat, z => Nat.add(z, Rn), U32.to_nat((Y * 8 : U32)), Nat.mul(Qn, 8n), uv.em(Y, Qn, Rn, V, ih, ed, hV)), ed)

def uv.fin(+Y: U32, +r: U32, +Qn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, 8n), U32.to_nat(r)) == V : Nat}, +hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((Y * 8 + r : U32)) == V : Nat}:
  Equal.trans(Nat, U32.to_nat((Y * 8 + r : U32)), Nat.add(U32.to_nat((Y * 8 : U32)), U32.to_nat(r)), V, Arr.BP.U.add((Y * 8 : U32), r, Nt.lt.sub(Nat.add(U32.to_nat((Y * 8 : U32)), U32.to_nat(r)), V, Arr.C4.Nat.up(32n, 1n), uv.ea(Y, Qn, U32.to_nat(r), V, ih, ed, hV), hV)), uv.ea(Y, Qn, U32.to_nat(r), V, ih, ed, hV))

# v below 8^k: the k digits read back as v
def UVAL(k: Nat, +v: U32, +hv: {Nat.is_lt(U32.to_nat(v), E8(k)) == True{} : Bool}) -> {U32.to_nat(uall(Ustar.octal(k, v, SNil{}), 0)) == U32.to_nat(v) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, U32.to_nat(v), 0n, Arr.AR.lt1.k(U32.to_nat(v), hv))
    case 1n+(+p):
      +q = (v / 8 : U32)
      +r = (v % 8 : U32)
      +dc = (48 + r : U32)
      +X = Ustar.octal(p, q, SNil{})
      +Y = uall(X, 0)
      +V = U32.to_nat(v)
      +Qn = U32.to_nat(q)
      +Rn = U32.to_nat(r)
      +ed = d8.eq(v)
      +e8 = mul8(Qn)
      +ed3 = Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), Nat.add(Nat.mul(Qn, 8n), Rn), V, Equal.cong(Nat, Nat, z => Nat.add(z, Rn), Nat.double(Nat.double(Nat.double(Qn))), Nat.mul(Qn, 8n), Equal.sym(Nat, Nat.mul(Qn, 8n), Nat.double(Nat.double(Nat.double(Qn))), e8)), ed)
      +hq3 = Arr.V.Lt.mono(Nat.double(Nat.double(Nat.double(Qn))), Rn, Nat.double(Nat.double(Nat.double(E8(p)))), Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), Nat.double(Nat.double(Nat.double(E8(p))))), Nat.is_lt(V, Nat.double(Nat.double(Nat.double(E8(p))))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(Nat.double(Nat.double(E8(p))))), Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), V, ed3), hv))
      +hq = Equal.trans(Bool, Nat.is_lt(Qn, E8(p)), Nat.is_lt(Nat.double(Nat.double(Nat.double(Qn))), Nat.double(Nat.double(Nat.double(E8(p))))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(Nat.double(Qn))), Nat.double(Nat.double(Nat.double(E8(p))))), Nat.is_lt(Qn, E8(p)), dbl3.lt(Qn, E8(p))), hq3)
      +ih = UVAL(p, q, hq)
      +e1 = Equal.trans(U32, uall(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), 0), uall(String.append(X, SCon{Chr{dc}, SNil{}}), 0), (Y * 8 + ((48 + r : U32) - 48) : U32), Equal.cong(String, U32, s => uall(s, 0), Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), OA(p, q, SCon{Chr{dc}, SNil{}})), uall.app(X, SCon{Chr{dc}, SNil{}}, 0))
      +e2 = Equal.trans(U32, uall(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), 0), (Y * 8 + ((48 + r : U32) - 48) : U32), (Y * 8 + r : U32), e1, Equal.cong(U32, U32, z => (Y * 8 + z : U32), ((48 + r : U32) - 48 : U32), r, dg.sub(v)))
      Equal.trans(Nat, U32.to_nat(uall(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), 0)), U32.to_nat((Y * 8 + r : U32)), V, Equal.cong(U32, Nat, z => U32.to_nat(z), uall(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), 0), (Y * 8 + r : U32), e2), uv.fin(Y, r, Qn, V, ih, ed, Nt.u.val(v)))

def up.s(+k: Nat, +v: Nat) -> {Arr.C4.Nat.up(1n+k, v) == Nat.double(Arr.C4.Nat.up(k, v)) : Nat}:
  {==}

def E8.up(+k: Nat, +K: Nat, +e: {T3(k) == 1n+K : Nat}) -> {E8(k) == Nat.double(Arr.C4.Nat.up(K, 1n)) : Nat}:
  Equal.trans(Nat, E8(k), Arr.C4.Nat.up(1n+K, 1n), Nat.double(Arr.C4.Nat.up(K, 1n)), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), T3(k), 1n+K, e), up.s(K, 1n))

# the size field reads back as size
def UNO(+size: U32) -> {Ustar.unoctal(Ustar.octal(11n, size, "\0"), 0, Ustar.head_digit(Ustar.octal(11n, size, "\0"))) == size : U32}:
  +X = Ustar.octal(11n, size, SNil{})
  +ev = Nt.uinj(uall(X, 0), size, UVAL(11n, size, Nt.lt.sub2(U32.to_nat(size), E8(11n), Nat.double(Arr.C4.Nat.up(32n, 1n)), E8.up(11n, 32n, {==}), lt.dbl(U32.to_nat(size), Arr.C4.Nat.up(32n, 1n), Nt.u.val(size)))))
  Equal.trans(U32, Ustar.unoctal(Ustar.octal(11n, size, "\0"), 0, Ustar.head_digit(Ustar.octal(11n, size, "\0"))), Ustar.unoctal(String.append(X, "\0"), 0, Ustar.head_digit(String.append(X, "\0"))), size,
    Equal.cong(String, U32, s => Ustar.unoctal(s, 0, Ustar.head_digit(s)), Ustar.octal(11n, size, "\0"), String.append(X, "\0"), OA(11n, size, "\0")),
    Equal.trans(U32, Ustar.unoctal(String.append(X, "\0"), 0, Ustar.head_digit(String.append(X, "\0"))), uall(X, 0), size, UA(X, "\0", 0, alld.oct(11n, size, SNil{}, {==})), ev))

# The padding
# -----------

def ddN(+Z: Nat) -> Nat:
  Nat.double(Nat.double(Z))

def sub.lt(a: Nat, +b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      Lk.lt.self(x)
    case 1n+(+x) 1n+(+y):
      Arr.V.Lt.succ(Nat.sub(x, y), 1n+x, sub.lt(x, y))

def sub.lt512(+b: Nat) -> {Nat.is_lt(Nat.sub(U32.to_nat(512), 1n+b), U32.to_nat(512)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.sub(U32.to_nat(512), 1n+b), U32.to_nat(512)), Nat.is_lt(Nat.sub(1n+U32.to_nat(511), 1n+b), 1n+U32.to_nat(511)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.sub(z, 1n+b), z), U32.to_nat(512), 1n+U32.to_nat(511), {==}), sub.lt(U32.to_nat(511), b))

def pad.c(Rr: Nat, +n: U32, +eR: {U32.to_nat((n % 512 : U32)) == Rr : Nat}, +hR: {Nat.is_lt(Rr, U32.to_nat(512)) == True{} : Bool}) -> Sigma<&2, &2, Nat, z => {Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n))) == ddN(z) : Nat}>:
  match Rr:
    case 0n:
      +N = U32.to_nat(n)
      +Qn = U32.to_nat((n / 512 : U32))
      +M = Nat.mul(Qn, U32.to_nat(512))
      +e = Nt.d512.eq(n)
      +ep = Equal.cong(U32, U32, z => ((512 - z) % 512 : U32), (n % 512 : U32), 0, Nt.uinj((n % 512 : U32), 0, eR))
      +e1 = Equal.trans(Nat, Nat.add(N, U32.to_nat(Ustar.padding(n))), Nat.add(N, 0n), N, Equal.cong(U32, Nat, z => Nat.add(N, U32.to_nat(z)), Ustar.padding(n), 0, ep), Arr.C4.Nat.add_zero(N))
      +e2 = Equal.trans(Nat, Nat.add(M, 0n), Nat.add(M, U32.to_nat((n % 512 : U32))), N, Equal.cong(Nat, Nat, z => Nat.add(M, z), 0n, U32.to_nat((n % 512 : U32)), Equal.sym(Nat, U32.to_nat((n % 512 : U32)), 0n, eR)), e)
      +e3 = Equal.trans(Nat, N, Nat.add(M, 0n), M, Equal.sym(Nat, Nat.add(M, 0n), N, e2), Arr.C4.Nat.add_zero(M))
      (Nat.mul(Qn, 128n), Equal.trans(Nat, Nat.add(N, U32.to_nat(Ustar.padding(n))), N, ddN(Nat.mul(Qn, 128n)), e1, Equal.trans(Nat, N, M, ddN(Nat.mul(Qn, 128n)), e3, MULDD(Qn, 128n))))
    case 1n+(+R1):
      +N = U32.to_nat(n)
      +Qn = U32.to_nat((n / 512 : U32))
      +M = Nat.mul(Qn, U32.to_nat(512))
      +e = Nt.d512.eq(n)
      +r = (n % 512 : U32)
      +nl = Arr.V.Lt.asym(1n+R1, U32.to_nat(512), hR)
      +h512 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(512), U32.to_nat(r)), Nat.is_lt(U32.to_nat(512), 1n+R1), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(512), z), U32.to_nat(r), 1n+R1, eR), nl)
      +et = Equal.trans(Nat, U32.to_nat((512 - r : U32)), Nat.sub(U32.to_nat(512), U32.to_nat(r)), Nat.sub(U32.to_nat(512), 1n+R1), Arr.BP.U.sub(512, r, h512), Equal.cong(Nat, Nat, z => Nat.sub(U32.to_nat(512), z), U32.to_nat(r), 1n+R1, eR))
      +ht = Equal.trans(Bool, Nat.is_lt(U32.to_nat((512 - r : U32)), U32.to_nat(512)), Nat.is_lt(Nat.sub(U32.to_nat(512), 1n+R1), U32.to_nat(512)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(512)), U32.to_nat((512 - r : U32)), Nat.sub(U32.to_nat(512), 1n+R1), et), sub.lt512(R1))
      +ep = Equal.trans(Nat, U32.to_nat(Ustar.padding(n)), U32.to_nat((512 - r : U32)), Nat.sub(U32.to_nat(512), 1n+R1), mod512.small((512 - r : U32), ht), et)
      +eN = Equal.trans(Nat, N, Nat.add(M, U32.to_nat(r)), Nat.add(M, 1n+R1), Equal.sym(Nat, Nat.add(M, U32.to_nat(r)), N, e), Equal.cong(Nat, Nat, z => Nat.add(M, z), U32.to_nat(r), 1n+R1, eR))
      +s1 = Equal.trans(Nat, Nat.add(N, U32.to_nat(Ustar.padding(n))), Nat.add(Nat.add(M, 1n+R1), Nat.sub(U32.to_nat(512), 1n+R1)), Nat.add(M, Nat.add(1n+R1, Nat.sub(U32.to_nat(512), 1n+R1))),
        Equal.trans(Nat, Nat.add(N, U32.to_nat(Ustar.padding(n))), Nat.add(Nat.add(M, 1n+R1), U32.to_nat(Ustar.padding(n))), Nat.add(Nat.add(M, 1n+R1), Nat.sub(U32.to_nat(512), 1n+R1)), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(Ustar.padding(n))), N, Nat.add(M, 1n+R1), eN), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(M, 1n+R1), z), U32.to_nat(Ustar.padding(n)), Nat.sub(U32.to_nat(512), 1n+R1), ep)),
        Arr.C4.Nat.add_assoc(M, 1n+R1, Nat.sub(U32.to_nat(512), 1n+R1)))
      +s2 = Equal.trans(Nat, Nat.add(N, U32.to_nat(Ustar.padding(n))), Nat.add(M, Nat.add(1n+R1, Nat.sub(U32.to_nat(512), 1n+R1))), Nat.add(M, U32.to_nat(512)), s1, Equal.cong(Nat, Nat, z => Nat.add(M, z), Nat.add(1n+R1, Nat.sub(U32.to_nat(512), 1n+R1)), U32.to_nat(512), Arr.V.Sub.back(U32.to_nat(512), 1n+R1, nl)))
      +s3 = Equal.trans(Nat, Nat.add(M, U32.to_nat(512)), Nat.add(ddN(Nat.mul(Qn, 128n)), ddN(128n)), ddN(Nat.add(Nat.mul(Qn, 128n), 128n)), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(512)), M, ddN(Nat.mul(Qn, 128n)), MULDD(Qn, 128n)), Equal.sym(Nat, ddN(Nat.add(Nat.mul(Qn, 128n), 128n)), Nat.add(ddN(Nat.mul(Qn, 128n)), ddN(128n)), Nt.DDA(Nat.mul(Qn, 128n), 128n)))
      (Nat.add(Nat.mul(Qn, 128n), 128n), Equal.trans(Nat, Nat.add(N, U32.to_nat(Ustar.padding(n))), Nat.add(M, U32.to_nat(512)), ddN(Nat.add(Nat.mul(Qn, 128n), 128n)), s2, s3))

# a size plus its padding is a multiple of 4
def PAD(+n: U32) -> Sigma<&2, &2, Nat, z => {Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n))) == ddN(z) : Nat}>:
  pad.c(U32.to_nat((n % 512 : U32)), n, {==}, Nt.d512.lt(n))

# Lengths and bytes
# -----------------

def bytes.ok(xs: List<&2, U32>, +h: {BL.bytes_ok(xs) == True{} : Bool}) -> {BL.bytes(xs) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +e1 = Nt.M255(x, Arr.BP.and.l(U32.is_lt(x, 256), BL.bytes_ok(t), h))
      +e2 = bytes.ok(t, Arr.BP.and.r(U32.is_lt(x, 256), BL.bytes_ok(t), h))
      Equal.trans(List<&2, U32>, Con{BL.byte(x), BL.bytes(t)}, Con{x, BL.bytes(t)}, Con{x, t}, Equal.cong(U32, List<&2, U32>, z => Con{z, BL.bytes(t)}, BL.byte(x), x, e1), Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, BL.bytes(t), t, e2))

def bytes.app(a: List<&2, U32>, +b: List<&2, U32>) -> {BL.bytes(BL.app(a, b)) == BL.app(BL.bytes(a), BL.bytes(b)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{BL.byte(x), z}, BL.bytes(BL.app(t, b)), BL.app(BL.bytes(t), BL.bytes(b)), bytes.app(t, b))

def bytes.zeros(k: Nat) -> {BL.bytes(BL.zeros(k)) == BL.zeros(k) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{0, z}, BL.bytes(BL.zeros(p)), BL.zeros(p), bytes.zeros(p))

# the header's tail is bytes
def cok.HT(+F: String, +size: U32) -> {BL.chars_ok(T1.HT(F, size)) == True{} : Bool}:
  +O = Ustar.octal(11n, size, "\0")
  +CK = Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Kt(size)), 0), "\0 ")
  +h5 = Lk.chars_ok.app(CK, Ustar.sdrop(20n, T1.C2()), cok.oct(6n, Ustar.ssum(String.append(F, T1.Kt(size)), 0), "\0 ", {==}), {==})
  +h4 = Lk.chars_ok.app(Ustar.stake(12n, T1.C2()), String.append(CK, Ustar.sdrop(20n, T1.C2())), {==}, h5)
  +h3 = Lk.chars_ok.app(O, String.append(Ustar.stake(12n, T1.C2()), String.append(CK, Ustar.sdrop(20n, T1.C2()))), cok.oct(11n, size, "\0", {==}), h4)
  Lk.chars_ok.app(T1.C1(), String.append(O, String.append(Ustar.stake(12n, T1.C2()), String.append(CK, Ustar.sdrop(20n, T1.C2())))), {==}, h3)
