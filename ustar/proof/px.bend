# The pax record's length (Ustar.pax_record). A record is "L path=NAME\n"
# where L, in decimal, counts the whole record, its own digits included.
# Ustar.rec_len picks L from the rest's length b = |NAME| + 7; for every b
# up to 4103 (a name of at most 4096 bytes), L is b plus its digit count,
# and L is below 10^(that count) (PROP, by b's digit count).
# Then L's digits read back as L (UVAL, unoctal_dec stopping at the
# space: REC.l) and the record is L bytes long (REC.len).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/divmod.bend as DM
import ./tar1.bend as T1
import ../ustar.bend as Ustar
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/lists.bend as BL

# Decimal digits
# --------------

def d10.eq(+v: U32) -> {Nat.add(Nat.mul(U32.to_nat((v / 10 : U32)), 10n), U32.to_nat((v % 10 : U32))) == U32.to_nat(v) : Nat}:
  Nt.ud.eq(v, 10, DM.div.ok(v, 10, {==}, {==}))

def d10.lt(+v: U32) -> {Nat.is_lt(U32.to_nat((v % 10 : U32)), 10n) == True{} : Bool}:
  Nt.ud.lt(v, 10, DM.div.ok(v, 10, {==}, {==}))

def dg(+c: U32) -> Bool:
  (c >= 48 : U32) && (c <= 57 : U32)

def dga(+r: U32) -> Bool:
  Bool.and(Bool.and(U32.is_lt((48 + r : U32), 256), dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r))

def dg.k(R: Nat, +r: U32, +hr: {U32.to_nat(r) == R : Nat}, hR: {Nat.is_lt(R, 10n) == True{} : Bool}) -> {dga(r) == True{} : Bool}:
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
                                  match R8:
                                    case 0n:
                                      %Equal.sym(U32, r, 8, Nt.uinj(r, 8, hr)) : {dga(_) == True{} : Bool}
                                      {==}
                                    case 1n+(+R9):
                                      match R9:
                                        case 0n:
                                          %Equal.sym(U32, r, 9, Nt.uinj(r, 9, hr)) : {dga(_) == True{} : Bool}
                                          {==}
                                        case 1n+(+R10):
                                          Arr.C1.Bool.clash.ft({dga(r) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(R10, 0n), True{}, Equal.sym(Bool, Nat.is_lt(R10, 0n), False{}, Arr.V.Lt.no0(R10)), hR))

def dgv(+v: U32) -> {dga((v % 10 : U32)) == True{} : Bool}:
  dg.k(U32.to_nat((v % 10 : U32)), (v % 10 : U32), {==}, d10.lt(v))

def dg.dig(+v: U32) -> {dg((48 + v % 10 : U32)) == True{} : Bool}:
  +r = (v % 10 : U32)
  Arr.BP.and.r(U32.is_lt((48 + r : U32), 256), dg((48 + r : U32)), Arr.BP.and.l(Bool.and(U32.is_lt((48 + r : U32), 256), dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), dgv(v)))

def dg.lt(+v: U32) -> {U32.is_lt((48 + v % 10 : U32), 256) == True{} : Bool}:
  +r = (v % 10 : U32)
  Arr.BP.and.l(U32.is_lt((48 + r : U32), 256), dg((48 + r : U32)), Arr.BP.and.l(Bool.and(U32.is_lt((48 + r : U32), 256), dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), dgv(v)))

def dg.sub(+v: U32) -> {((48 + v % 10 : U32) - 48 : U32) == (v % 10 : U32) : U32}:
  +r = (v % 10 : U32)
  Nt.ueq(((48 + r : U32) - 48 : U32), r, Arr.BP.and.r(Bool.and(U32.is_lt((48 + r : U32), 256), dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), dgv(v)))

# every character a decimal digit
def alld(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(dg(c), alld(t))

def alld.w(k: Nat, +v: U32, +tail: String, +h: {alld(tail) == True{} : Bool}) -> {alld(Ustar.decw(k, v, tail)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      alld.w(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail}, Arr.BP.and.mk(dg((48 + v % 10 : U32)), alld(tail), dg.dig(v), h))

def cok.w(k: Nat, +v: U32, +tail: String, +h: {BL.chars_ok(tail) == True{} : Bool}) -> {BL.chars_ok(Ustar.decw(k, v, tail)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      cok.w(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail}, Arr.BP.and.mk(U32.is_lt((48 + v % 10 : U32), 256), BL.chars_ok(tail), dg.lt(v), h))

def len.w(k: Nat, +v: U32, +tail: String) -> {String.length(Ustar.decw(k, v, tail)) == Nat.add(k, String.length(tail)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, String.length(Ustar.decw(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail})), Nat.add(p, 1n+String.length(tail)), 1n+Nat.add(p, String.length(tail)), len.w(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail}), Arr.C4.Nat.add_succ(p, String.length(tail)))

# unoctal_dec's step on every character
def uall(s: String, +acc: U32) -> U32:
  match s:
    case SNil{}:
      acc
    case SCon{Chr{c}, t}:
      uall(t, (acc * 10 + (c - 48) : U32))

def WA(k: Nat, +v: U32, +tail: String) -> {Ustar.decw(k, v, tail) == String.append(Ustar.decw(k, v, SNil{}), tail) : String}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +q = (v / 10 : U32)
      +dc = (48 + v % 10 : U32)
      +X = Ustar.decw(p, q, SNil{})
      Equal.trans(String, Ustar.decw(p, q, SCon{Chr{dc}, tail}), String.append(X, SCon{Chr{dc}, tail}), String.append(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), tail), WA(p, q, SCon{Chr{dc}, tail}),
        Equal.sym(String, String.append(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), tail), String.append(X, SCon{Chr{dc}, tail}),
          Equal.trans(String, String.append(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), tail), String.append(String.append(X, SCon{Chr{dc}, SNil{}}), tail), String.append(X, SCon{Chr{dc}, tail}),
            Equal.cong(String, String, z => String.append(z, tail), Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), WA(p, q, SCon{Chr{dc}, SNil{}})),
            T1.sapp.assoc(X, SCon{Chr{dc}, SNil{}}, tail))))

def uall.app(a: String, +b: String, +acc: U32) -> {uall(String.append(a, b), acc) == uall(b, uall(a, acc)) : U32}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      uall.app(t, b, (acc * 10 + (c - 48) : U32))

# unoctal_dec through a run of digits
def UA(X: String, +Y: String, +acc: U32, +h: {alld(X) == True{} : Bool}) -> {Ustar.unoctal_dec(String.append(X, Y), acc, Ustar.head_digit_dec(String.append(X, Y))) == Ustar.unoctal_dec(Y, uall(X, acc), Ustar.head_digit_dec(Y)) : U32}:
  match X:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(dg(c), alld(t), h)
      +h2 = Arr.BP.and.r(dg(c), alld(t), h)
      %Equal.sym(Bool, dg(c), True{}, h1) : {Ustar.unoctal_dec(SCon{Chr{c}, String.append(t, Y)}, acc, _) == Ustar.unoctal_dec(Y, uall(t, (acc * 10 + (c - 48) : U32)), Ustar.head_digit_dec(Y)) : U32}
      UA(t, Y, (acc * 10 + (c - 48) : U32), h2)

# 10^k
def E10(k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+p:
      Nat.mul(E10(p), 10n)

# q 10 + r < e 10: q < e
def lt10(Q: Nat, E: Nat, +R: Nat, h: {Nat.is_lt(Nat.add(Nat.mul(Q, 10n), R), Nat.mul(E, 10n)) == True{} : Bool}) -> {Nat.is_lt(Q, E) == True{} : Bool}:
  match Q, E:
    case q, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(q, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(Nat.mul(q, 10n), R), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Nat.mul(q, 10n), R), 0n), False{}, Arr.V.Lt.no0(Nat.add(Nat.mul(q, 10n), R))), h))
    case 0n, 1n+e:
      {==}
    case 1n+(+q), 1n+(+e):
      +X = Nat.mul(q, 10n)
      +Y = Nat.mul(e, 10n)
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(10n, Nat.add(X, R)), Nat.add(10n, Y)), Nat.is_lt(Nat.add(Nat.add(10n, X), R), Nat.add(10n, Y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(10n, Y)), Nat.add(10n, Nat.add(X, R)), Nat.add(Nat.add(10n, X), R), Equal.sym(Nat, Nat.add(Nat.add(10n, X), R), Nat.add(10n, Nat.add(X, R)), Arr.C4.Nat.add_assoc(10n, X, R))), h)
      lt10(q, e, R, Equal.trans(Bool, Nat.is_lt(Nat.add(X, R), Y), Nat.is_lt(Nat.add(10n, Nat.add(X, R)), Nat.add(10n, Y)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(10n, Nat.add(X, R)), Nat.add(10n, Y)), Nat.is_lt(Nat.add(X, R), Y), Arr.V.Lt.sh(10n, Nat.add(X, R), Y)), h2))

def uv.em(+Y: U32, +Qn: Nat, +Rn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, 10n), Rn) == V : Nat}, +hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((Y * 10 : U32)) == Nat.mul(Qn, 10n) : Nat}:
  Equal.trans(Nat, U32.to_nat((Y * 10 : U32)), Nat.mul(U32.to_nat(Y), U32.to_nat(10)), Nat.mul(Qn, 10n),
    Nt.mulfit(Y, 10, Nt.lt.sub(Nat.mul(U32.to_nat(Y), U32.to_nat(10)), Nat.mul(Qn, 10n), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => Nat.mul(z, 10n), U32.to_nat(Y), Qn, ih), Arr.V.Lt.mono(Nat.mul(Qn, 10n), Rn, Arr.C4.Nat.up(32n, 1n), Nt.lt.sub(Nat.add(Nat.mul(Qn, 10n), Rn), V, Arr.C4.Nat.up(32n, 1n), ed, hV)))),
    Equal.cong(Nat, Nat, z => Nat.mul(z, 10n), U32.to_nat(Y), Qn, ih))

def uv.ea(+Y: U32, +Qn: Nat, +Rn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, 10n), Rn) == V : Nat}, +hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.add(U32.to_nat((Y * 10 : U32)), Rn) == V : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat((Y * 10 : U32)), Rn), Nat.add(Nat.mul(Qn, 10n), Rn), V, Equal.cong(Nat, Nat, z => Nat.add(z, Rn), U32.to_nat((Y * 10 : U32)), Nat.mul(Qn, 10n), uv.em(Y, Qn, Rn, V, ih, ed, hV)), ed)

def uv.fin(+Y: U32, +r: U32, +Qn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, 10n), U32.to_nat(r)) == V : Nat}, +hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((Y * 10 + r : U32)) == V : Nat}:
  Equal.trans(Nat, U32.to_nat((Y * 10 + r : U32)), Nat.add(U32.to_nat((Y * 10 : U32)), U32.to_nat(r)), V, Arr.BP.U.add((Y * 10 : U32), r, Nt.lt.sub(Nat.add(U32.to_nat((Y * 10 : U32)), U32.to_nat(r)), V, Arr.C4.Nat.up(32n, 1n), uv.ea(Y, Qn, U32.to_nat(r), V, ih, ed, hV), hV)), uv.ea(Y, Qn, U32.to_nat(r), V, ih, ed, hV))

# a step: v's last 1 + p digits read back as v, when v / 10's p digits do
def UVAL.s(+p: Nat, +v: U32, ih: {U32.to_nat(uall(Ustar.decw(p, (v / 10 : U32), SNil{}), 0)) == U32.to_nat((v / 10 : U32)) : Nat}) -> {U32.to_nat(uall(Ustar.decw(1n+p, v, SNil{}), 0)) == U32.to_nat(v) : Nat}:
  +q = (v / 10 : U32)
  +r = (v % 10 : U32)
  +dc = (48 + r : U32)
  +X = Ustar.decw(p, q, SNil{})
  +Y = uall(X, 0)
  +V = U32.to_nat(v)
  +Qn = U32.to_nat(q)
  +ed = d10.eq(v)
  +e1 = Equal.trans(U32, uall(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), 0), uall(String.append(X, SCon{Chr{dc}, SNil{}}), 0), (Y * 10 + ((48 + r : U32) - 48) : U32), Equal.cong(String, U32, s => uall(s, 0), Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), WA(p, q, SCon{Chr{dc}, SNil{}})), uall.app(X, SCon{Chr{dc}, SNil{}}, 0))
  +e2 = Equal.trans(U32, uall(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), 0), (Y * 10 + ((48 + r : U32) - 48) : U32), (Y * 10 + r : U32), e1, Equal.cong(U32, U32, z => (Y * 10 + z : U32), ((48 + r : U32) - 48 : U32), r, dg.sub(v)))
  Equal.trans(Nat, U32.to_nat(uall(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), 0)), U32.to_nat((Y * 10 + r : U32)), V, Equal.cong(U32, Nat, z => U32.to_nat(z), uall(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), 0), (Y * 10 + r : U32), e2), uv.fin(Y, r, Qn, V, ih, ed, Nt.u.val(v)))

# v below 10^k: its k digits read back as v
def UVAL(k: Nat, +v: U32, +hv: {Nat.is_lt(U32.to_nat(v), E10(k)) == True{} : Bool}) -> {U32.to_nat(uall(Ustar.decw(k, v, SNil{}), 0)) == U32.to_nat(v) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, U32.to_nat(v), 0n, Arr.AR.lt1.k(U32.to_nat(v), hv))
    case 1n+(+p):
      +q = (v / 10 : U32)
      +hq = lt10(U32.to_nat(q), E10(p), U32.to_nat((v % 10 : U32)), Nt.lt.sub(Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat((v % 10 : U32))), U32.to_nat(v), Nat.mul(E10(p), 10n), d10.eq(v), hv))
      UVAL.s(p, v, UVAL(p, q, hq))

# Byte counts
# -----------

# slen counts the bytes (below Bd(11))
def SLNd(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, s: String, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +h: {Nat.is_lt(Nat.add(String.length(s), A), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, acc)) == Nat.add(String.length(s), A) : Nat}:
  match s:
    case SNil{}:
      ha
    case SCon{+c, +t}:
      +es = Arr.C4.Nat.add_succ(String.length(t), A)
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(t), 1n+A), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(String.length(t), A), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(String.length(t), 1n+A), 1n+Nat.add(String.length(t), A), es), h)
      +hA = Arr.V.Lt.mono(1n+A, String.length(t), Lk.Bd(d), Equal.trans(Bool, Nat.is_lt(1n+Nat.add(A, String.length(t)), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(String.length(t), A), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+z, Lk.Bd(d)), Nat.add(A, String.length(t)), Nat.add(String.length(t), A), Arr.C4.Nat.add_comm(A, String.length(t))), h))
      Equal.trans(Nat, U32.to_nat(Ustar.slen(t, (acc + 1 : U32))), Nat.add(String.length(t), 1n+A), 1n+Nat.add(String.length(t), A), SLNd(d, h2, t, (acc + 1 : U32), 1n+A, Lk.succ.ok(d, h2, acc, A, ha, hA), h1), es)

def SLN(s: String, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +h: {Nat.is_lt(Nat.add(String.length(s), A), Lk.Bd(11n)) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, acc)) == Nat.add(String.length(s), A) : Nat}:
  SLNd(11n, {==}, s, acc, A, ha, h)

# x + 7 below U, 7 as a U32
def N7(+x: Nat, +U: Nat, +h: {Nat.is_lt(Nat.add(x, 7n), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(x, U32.to_nat(7)), U) == True{} : Bool}:
  h

# a name of at most 4096 bytes: the record's rest b = |name| + 7
def BN(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat((Ustar.slen(name, 0) + 7 : U32)) == Nat.add(String.length(name), 7n) : Nat}:
  +N = String.length(name)
  +hN = Arr.BP.lt.trans(Nat.add(N, 0n), 4097n, Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(Nat.add(N, 0n), 4097n), Nat.is_lt(N, 4097n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4097n), Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N)), hb), {==})
  +es = Equal.trans(Nat, U32.to_nat(Ustar.slen(name, 0)), Nat.add(N, 0n), N, SLN(name, 0, 0n, {==}, hN), Arr.C4.Nat.add_zero(N))
  +h7 = Arr.BP.lt.trans(Nat.add(U32.to_nat(Ustar.slen(name, 0)), U32.to_nat(7)), Lk.Bd(11n), Arr.C4.Nat.up(32n, 1n), N7(U32.to_nat(Ustar.slen(name, 0)), Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(Ustar.slen(name, 0)), 7n), Lk.Bd(11n)), Nat.is_lt(Nat.add(N, 7n), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 7n), Lk.Bd(11n)), U32.to_nat(Ustar.slen(name, 0)), N, es), Arr.BP.lt.trans(Nat.add(N, 7n), 4104n, Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(Nat.add(N, 7n), 4104n), Nat.is_lt(Nat.add(7n, N), 4104n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4104n), Nat.add(N, 7n), Nat.add(7n, N), Arr.C4.Nat.add_comm(N, 7n)), hb), {==}))), Lk.Bd.lt(11n, {==}))
  Equal.trans(Nat, U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), Nat.add(U32.to_nat(Ustar.slen(name, 0)), 7n), Nat.add(N, 7n), Arr.BP.U.add(Ustar.slen(name, 0), 7, h7), Equal.cong(Nat, Nat, z => Nat.add(z, 7n), U32.to_nat(Ustar.slen(name, 0)), N, es))

# k + b without wrapping, for k at most 4 and b below 4104
def SUMB(K: Nat, +B: Nat, +hK: {Nat.is_lt(4n, K) == False{} : Bool}, +hB: {Nat.is_lt(B, 4104n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(K, B), Lk.Bd(11n)) == True{} : Bool}:
  match K:
    case 0n:
      Arr.BP.le.lt.trans(Nat.add(0n, B), 4104n, Lk.Bd(11n), Arr.V.Lt.asym(Nat.add(0n, B), 4104n, hB), {==})
    case 1n+(+K1):
      match K1:
        case 0n:
          Arr.BP.le.lt.trans(Nat.add(1n, B), 4105n, Lk.Bd(11n), Arr.V.Lt.asym(Nat.add(1n, B), 4105n, hB), {==})
        case 1n+(+K2):
          match K2:
            case 0n:
              Arr.BP.le.lt.trans(Nat.add(2n, B), 4106n, Lk.Bd(11n), Arr.V.Lt.asym(Nat.add(2n, B), 4106n, hB), {==})
            case 1n+(+K3):
              match K3:
                case 0n:
                  Arr.BP.le.lt.trans(Nat.add(3n, B), 4107n, Lk.Bd(11n), Arr.V.Lt.asym(Nat.add(3n, B), 4107n, hB), {==})
                case 1n+(+K4):
                  match K4:
                    case 0n:
                      Arr.BP.le.lt.trans(Nat.add(4n, B), 4108n, Lk.Bd(11n), Arr.V.Lt.asym(Nat.add(4n, B), 4108n, hB), {==})
                    case 1n+(+K5):
                      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.add(5n+K5, B), Lk.Bd(11n)) == True{} : Bool}, hK)

def notT(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def SUMK(+k: U32, +b: U32, +h4: {U32.is_le(k, 4) == True{} : Bool}, +hB: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}) -> {U32.to_nat((k + b : U32)) == Nat.add(U32.to_nat(k), U32.to_nat(b)) : Nat}:
  +hK = notT(Nat.is_lt(4n, U32.to_nat(k)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(4), U32.to_nat(k))), U32.is_le(k, 4), True{}, Equal.sym(Bool, U32.is_le(k, 4), Bool.not(Nat.is_lt(U32.to_nat(4), U32.to_nat(k))), Arr.BP.U.le(k, 4)), h4))
  Arr.BP.U.add(k, b, Arr.BP.lt.trans(Nat.add(U32.to_nat(k), U32.to_nat(b)), Lk.Bd(11n), Arr.C4.Nat.up(32n, 1n), SUMB(U32.to_nat(k), U32.to_nat(b), hK, hB), Lk.Bd.lt(11n, {==})))

# The record's length, by b's digits
# ----------------------------------
# rec_len(b) is b + d, d = ndigits(b), unless b + d has more digits (b =
# 9, 98, 99, 997, 998, 999: computed, XB). For b in [10^(d-1), 10^d - d)
# b and b + d both have d digits (NDd), so the length is b + d (RL) and
# prop holds (PR, PL).

def p10(+k: U32) -> U32:
  Ustar.pick(U32.is_eq(k, 1), 10, Ustar.pick(U32.is_eq(k, 2), 100, Ustar.pick(U32.is_eq(k, 3), 1000, 10000)))

def prop.l(+b: U32, +l: U32, +k: U32) -> Bool:
  Bool.and(U32.is_eq((k + b : U32), l), Bool.and(U32.is_lt(0, k), Bool.and(U32.is_le(k, 4), Bool.and(U32.is_lt(l, p10(k)), U32.is_lt(l, 10000)))))

def prop.k(+b: U32, +l: U32) -> Bool:
  prop.l(b, l, Ustar.ndigits(l))

def prop(+b: U32) -> Bool:
  prop.k(b, Ustar.rec_len(b))

# Nat order

# c <= b <= a: a not below c
def ge.tr(a: Nat, b: Nat, c: Nat, h1: {Nat.is_lt(a, b) == False{} : Bool}, h2: {Nat.is_lt(b, c) == False{} : Bool}) -> {Nat.is_lt(a, c) == False{} : Bool}:
  match a b c:
    case a b 0n:
      Arr.V.Lt.no0(a)
    case 0n 0n 1n+c2:
      h2
    case 0n 1n+b2 1n+c2:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+c2) == False{} : Bool}, h1)
    case 1n+a2 0n 1n+c2:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+a2, 1n+c2) == False{} : Bool}, h2)
    case 1n+a2 1n+b2 1n+c2:
      ge.tr(a2, b2, c2, h1, h2)

# a < b <= c: a below c
def lt.le(a: Nat, b: Nat, c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(c, b) == False{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a 0n c:
      Arr.C1.Bool.clash.ft({Nat.is_lt(a, c) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Arr.V.Lt.no0(a)), h1))
    case a 1n+b2 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(a, 0n) == True{} : Bool}, h2)
    case 0n 1n+b2 1n+c2:
      {==}
    case 1n+a2 1n+b2 1n+c2:
      lt.le(a2, b2, c2, h1, h2)

def nlt.s(y: Nat, x: Nat, h: {Nat.is_lt(y, x) == False{} : Bool}) -> {Nat.is_lt(1n+y, x) == False{} : Bool}:
  match y x:
    case y 0n:
      Arr.V.Lt.no0(1n+y)
    case 0n 1n+x2:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n+x2) == False{} : Bool}, h)
    case 1n+y2 1n+x2:
      nlt.s(y2, x2, h)

# a not below x: k + a not below x
def nlt.add(k: Nat, +a: Nat, +x: Nat, +h: {Nat.is_lt(a, x) == False{} : Bool}) -> {Nat.is_lt(Nat.add(k, a), x) == False{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+k2):
      nlt.s(Nat.add(k2, a), x, nlt.add(k2, a, x, h))

# below 1 + n, not below n: n
def eqn(B: Nat, n: Nat, h1: {Nat.is_lt(B, 1n+n) == True{} : Bool}, h2: {Nat.is_lt(B, n) == False{} : Bool}) -> {B == n : Nat}:
  match B n:
    case 0n 0n:
      {==}
    case 0n 1n+n2:
      Arr.C1.Bool.clash.tf({0n == 1n+n2 : Nat}, h2)
    case 1n+B2 0n:
      Arr.C1.Bool.clash.ft({1n+B2 == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(B2, 0n), True{}, Equal.sym(Bool, Nat.is_lt(B2, 0n), False{}, Arr.V.Lt.no0(B2)), h1))
    case 1n+(+B2) 1n+(+n2):
      Equal.cong(Nat, Nat, z => 1n+z, B2, n2, eqn(B2, n2, h1, h2))

# U32

def bfin(a: Bool) -> {Word.cmp.fin(a, a, EQ{}) == EQ{} : Cmp}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def wcmp(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, wcmp(p, t)) : {Word.cmp.fin(a, a, _) == EQ{} : Cmp}
      bfin(a)

def ueqr(x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, wcmp(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def ult(+v: U32, +c: U32, -x: Bool, +h: {Nat.is_lt(U32.to_nat(v), U32.to_nat(c)) == x : Bool}) -> {U32.is_lt(v, c) == x : Bool}:
  Equal.trans(Bool, U32.is_lt(v, c), Nat.is_lt(U32.to_nat(v), U32.to_nat(c)), x, Arr.AR.u32.lt(v, c), h)

# b + D, for D at most 4 and b below 4104
def TB(+b: U32, +D: U32, +h4: {U32.is_le(D, 4) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}) -> {U32.to_nat((b + D : U32)) == Nat.add(U32.to_nat(D), U32.to_nat(b)) : Nat}:
  Equal.trans(Nat, U32.to_nat((b + D : U32)), U32.to_nat((D + b : U32)), Nat.add(U32.to_nat(D), U32.to_nat(b)), Equal.cong(U32, Nat, z => U32.to_nat(z), (b + D : U32), (D + b : U32), U32.add_comm(b, D)), SUMK(D, b, h4, hb))

# b below X: b + D below H, for H at most D + X
def HI(+b: U32, +D: U32, +X: Nat, +H: U32, +h4: {U32.is_le(D, 4) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(b), X) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(H), Nat.add(U32.to_nat(D), X)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat((b + D : U32)), U32.to_nat(H)) == True{} : Bool}:
  +s = U32.to_nat(D)
  +B = U32.to_nat(b)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(s, B), Nat.add(s, X)), Nat.is_lt(B, X), True{}, Arr.V.Lt.sh(s, B, X), hx)
  Nt.lt.sub(U32.to_nat((b + D : U32)), Nat.add(s, B), U32.to_nat(H), TB(b, D, h4, hb), lt.le(Nat.add(s, B), Nat.add(s, X), U32.to_nat(H), h1, hc))

# b not below L: nor is b + D
def LO(+b: U32, +D: U32, +L: U32, +h4: {U32.is_le(D, 4) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(b), U32.to_nat(L)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat((b + D : U32)), U32.to_nat(L)) == False{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((b + D : U32)), Nat.add(U32.to_nat(D), U32.to_nat(b)), TB(b, D, h4, hb)) : {Nat.is_lt(_, U32.to_nat(L)) == False{} : Bool}
  nlt.add(U32.to_nat(D), U32.to_nat(b), U32.to_nat(L), hl)

# Digit counts

# ndigits on its first four tests
def nd(+v: U32, c1: Bool, c2: Bool, c3: Bool, c4: Bool) -> U32:
  Ustar.pick(c1, 1, Ustar.pick(c2, 2, Ustar.pick(c3, 3, Ustar.pick(c4, 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)))))))))

def ND1(+v: U32, +h1: {Nat.is_lt(U32.to_nat(v), U32.to_nat(10)) == True{} : Bool}) -> {Ustar.ndigits(v) == 1 : U32}:
  %Equal.sym(Bool, U32.is_lt(v, 10), True{}, ult(v, 10, True{}, h1)) : {nd(v, _, U32.is_lt(v, 100), U32.is_lt(v, 1000), U32.is_lt(v, 10000)) == 1 : U32}
  {==}

def ND2(+v: U32, +l1: {Nat.is_lt(U32.to_nat(v), U32.to_nat(10)) == False{} : Bool}, +h2: {Nat.is_lt(U32.to_nat(v), U32.to_nat(100)) == True{} : Bool}) -> {Ustar.ndigits(v) == 2 : U32}:
  %Equal.sym(Bool, U32.is_lt(v, 10), False{}, ult(v, 10, False{}, l1)) : {nd(v, _, U32.is_lt(v, 100), U32.is_lt(v, 1000), U32.is_lt(v, 10000)) == 2 : U32}
  %Equal.sym(Bool, U32.is_lt(v, 100), True{}, ult(v, 100, True{}, h2)) : {nd(v, False{}, _, U32.is_lt(v, 1000), U32.is_lt(v, 10000)) == 2 : U32}
  {==}

def ND3(+v: U32, +l2: {Nat.is_lt(U32.to_nat(v), U32.to_nat(100)) == False{} : Bool}, +h3: {Nat.is_lt(U32.to_nat(v), U32.to_nat(1000)) == True{} : Bool}) -> {Ustar.ndigits(v) == 3 : U32}:
  +l1 = ge.tr(U32.to_nat(v), U32.to_nat(100), U32.to_nat(10), l2, {==})
  %Equal.sym(Bool, U32.is_lt(v, 10), False{}, ult(v, 10, False{}, l1)) : {nd(v, _, U32.is_lt(v, 100), U32.is_lt(v, 1000), U32.is_lt(v, 10000)) == 3 : U32}
  %Equal.sym(Bool, U32.is_lt(v, 100), False{}, ult(v, 100, False{}, l2)) : {nd(v, False{}, _, U32.is_lt(v, 1000), U32.is_lt(v, 10000)) == 3 : U32}
  %Equal.sym(Bool, U32.is_lt(v, 1000), True{}, ult(v, 1000, True{}, h3)) : {nd(v, False{}, False{}, _, U32.is_lt(v, 10000)) == 3 : U32}
  {==}

def ND4(+v: U32, +l3: {Nat.is_lt(U32.to_nat(v), U32.to_nat(1000)) == False{} : Bool}, +h4: {Nat.is_lt(U32.to_nat(v), U32.to_nat(10000)) == True{} : Bool}) -> {Ustar.ndigits(v) == 4 : U32}:
  +l2 = ge.tr(U32.to_nat(v), U32.to_nat(1000), U32.to_nat(100), l3, {==})
  +l1 = ge.tr(U32.to_nat(v), U32.to_nat(100), U32.to_nat(10), l2, {==})
  %Equal.sym(Bool, U32.is_lt(v, 10), False{}, ult(v, 10, False{}, l1)) : {nd(v, _, U32.is_lt(v, 100), U32.is_lt(v, 1000), U32.is_lt(v, 10000)) == 4 : U32}
  %Equal.sym(Bool, U32.is_lt(v, 100), False{}, ult(v, 100, False{}, l2)) : {nd(v, False{}, _, U32.is_lt(v, 1000), U32.is_lt(v, 10000)) == 4 : U32}
  %Equal.sym(Bool, U32.is_lt(v, 1000), False{}, ult(v, 1000, False{}, l3)) : {nd(v, False{}, False{}, _, U32.is_lt(v, 10000)) == 4 : U32}
  %Equal.sym(Bool, U32.is_lt(v, 10000), True{}, ult(v, 10000, True{}, h4)) : {nd(v, False{}, False{}, False{}, _) == 4 : U32}
  {==}

# The length and prop at d digits

def RL(+b: U32, +D: U32, +e1: {Ustar.ndigits(b) == D : U32}, +e2: {Ustar.ndigits((b + D : U32)) == D : U32}, +hd: {U32.is_eq(D, D) == True{} : Bool}) -> {Ustar.rec_len(b) == (b + D : U32) : U32}:
  %Equal.sym(U32, Ustar.ndigits(b), D, e1) : {Ustar.pick(U32.is_eq(Ustar.ndigits((b + _ : U32)), _), (b + _ : U32), ((b + _ : U32) + 1 : U32)) == (b + D : U32) : U32}
  %Equal.sym(U32, Ustar.ndigits((b + D : U32)), D, e2) : {Ustar.pick(U32.is_eq(_, D), (b + D : U32), ((b + D : U32) + 1 : U32)) == (b + D : U32) : U32}
  %Equal.sym(Bool, U32.is_eq(D, D), True{}, hd) : {Ustar.pick(_, (b + D : U32), ((b + D : U32) + 1 : U32)) == (b + D : U32) : U32}
  {==}

def EQC(+b: U32, +D: U32) -> {U32.is_eq((D + b : U32), (b + D : U32)) == True{} : Bool}:
  %U32.add_comm(b, D) : {U32.is_eq(_, (b + D : U32)) == True{} : Bool}
  ueqr((b + D : U32))

def PL(+b: U32, +D: U32, +h0: {U32.is_lt(0, D) == True{} : Bool}, +h4: {U32.is_le(D, 4) == True{} : Bool}, +hp: {U32.is_lt((b + D : U32), p10(D)) == True{} : Bool}, +hq: {U32.is_lt((b + D : U32), 10000) == True{} : Bool}) -> {prop.l(b, (b + D : U32), D) == True{} : Bool}:
  +l = (b + D : U32)
  Arr.BP.and.mk(U32.is_eq((D + b : U32), l), Bool.and(U32.is_lt(0, D), Bool.and(U32.is_le(D, 4), Bool.and(U32.is_lt(l, p10(D)), U32.is_lt(l, 10000)))), EQC(b, D),
    Arr.BP.and.mk(U32.is_lt(0, D), Bool.and(U32.is_le(D, 4), Bool.and(U32.is_lt(l, p10(D)), U32.is_lt(l, 10000))), h0,
      Arr.BP.and.mk(U32.is_le(D, 4), Bool.and(U32.is_lt(l, p10(D)), U32.is_lt(l, 10000)), h4,
        Arr.BP.and.mk(U32.is_lt(l, p10(D)), U32.is_lt(l, 10000), hp, hq))))

def PR(+b: U32, +D: U32, +rl: {Ustar.rec_len(b) == (b + D : U32) : U32}, +e2: {Ustar.ndigits((b + D : U32)) == D : U32}, +hl: {prop.l(b, (b + D : U32), D) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  %Equal.sym(U32, Ustar.rec_len(b), (b + D : U32), rl) : {prop.l(b, _, Ustar.ndigits(_)) == True{} : Bool}
  %Equal.sym(U32, Ustar.ndigits((b + D : U32)), D, e2) : {prop.l(b, (b + D : U32), _) == True{} : Bool}
  hl

# b at d digits with b + d too: H = 10^d, hh: b + d below H
def PD(+b: U32, +D: U32, +H: U32, +h0: {U32.is_lt(0, D) == True{} : Bool}, +h4: {U32.is_le(D, 4) == True{} : Bool}, +hd: {U32.is_eq(D, D) == True{} : Bool}, +e1: {Ustar.ndigits(b) == D : U32}, +e2: {Ustar.ndigits((b + D : U32)) == D : U32}, +hp: {p10(D) == H : U32}, +hh: {Nat.is_lt(U32.to_nat((b + D : U32)), U32.to_nat(H)) == True{} : Bool}, +hH: {Nat.is_lt(U32.to_nat(10000), U32.to_nat(H)) == False{} : Bool}) -> {prop(b) == True{} : Bool}:
  +l = (b + D : U32)
  +hl = ult(l, H, True{}, hh)
  +hq = ult(l, 10000, True{}, lt.le(U32.to_nat(l), U32.to_nat(H), U32.to_nat(10000), hh, hH))
  +hp2 = Equal.trans(Bool, U32.is_lt(l, p10(D)), U32.is_lt(l, H), True{}, Equal.cong(U32, Bool, z => U32.is_lt(l, z), p10(D), H, hp), hl)
  PR(b, D, RL(b, D, e1, e2, hd), e2, PL(b, D, h0, h4, hp2, hq))

def I1(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, +hi: {Nat.is_lt(U32.to_nat(b), 9n) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  +hh = HI(b, 1, 9n, 10, {==}, hb, hi, {==})
  PD(b, 1, 10, {==}, {==}, {==}, ND1(b, lt.le(U32.to_nat(b), 9n, U32.to_nat(10), hi, {==})), ND1((b + 1 : U32), hh), {==}, hh, {==})

def I2(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, +lo: {Nat.is_lt(U32.to_nat(b), 10n) == False{} : Bool}, +hi: {Nat.is_lt(U32.to_nat(b), 98n) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  +l1 = ge.tr(U32.to_nat(b), 10n, U32.to_nat(10), lo, {==})
  +hh = HI(b, 2, 98n, 100, {==}, hb, hi, {==})
  +e1 = ND2(b, l1, lt.le(U32.to_nat(b), 98n, U32.to_nat(100), hi, {==}))
  PD(b, 2, 100, {==}, {==}, {==}, e1, ND2((b + 2 : U32), LO(b, 2, 10, {==}, hb, l1), hh), {==}, hh, {==})

def I3(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, +lo: {Nat.is_lt(U32.to_nat(b), 100n) == False{} : Bool}, +hi: {Nat.is_lt(U32.to_nat(b), 997n) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  +l2 = ge.tr(U32.to_nat(b), 100n, U32.to_nat(100), lo, {==})
  +hh = HI(b, 3, 997n, 1000, {==}, hb, hi, {==})
  +e1 = ND3(b, l2, lt.le(U32.to_nat(b), 997n, U32.to_nat(1000), hi, {==}))
  PD(b, 3, 1000, {==}, {==}, {==}, e1, ND3((b + 3 : U32), LO(b, 3, 100, {==}, hb, l2), hh), {==}, hh, {==})

def I4(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, +lo: {Nat.is_lt(U32.to_nat(b), 1000n) == False{} : Bool}) -> {prop(b) == True{} : Bool}:
  +l3 = ge.tr(U32.to_nat(b), 1000n, U32.to_nat(1000), lo, {==})
  +hh = HI(b, 4, 4104n, 10000, {==}, hb, hb, {==})
  +e1 = ND4(b, l3, lt.le(U32.to_nat(b), 4104n, U32.to_nat(10000), hb, {==}))
  PD(b, 4, 10000, {==}, {==}, {==}, e1, ND4((b + 4 : U32), LO(b, 4, 1000, {==}, hb, l3), hh), {==}, hh, {==})

# b is n: prop(n), computed (N <= n < 1 + n <= M, by is_lt facts only)
def XB(+b: U32, +n: U32, +N: Nat, +M: Nat, +c1: {Nat.is_lt(N, U32.to_nat(n)) == False{} : Bool}, +c2: {Nat.is_lt(1n+U32.to_nat(n), M) == False{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(b), M) == True{} : Bool}, +h2: {Nat.is_lt(U32.to_nat(b), N) == False{} : Bool}, +hp: {prop(n) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  +B = U32.to_nat(b)
  +eb = Nt.uinj(b, n, eqn(B, U32.to_nat(n), lt.le(B, M, 1n+U32.to_nat(n), h1, c2), ge.tr(B, N, U32.to_nat(n), h2, c1)))
  %Equal.sym(U32, b, n, eb) : {prop(_) == True{} : Bool}
  hp

# b is n, or not below M (k)
def XS(+b: U32, +n: U32, +N: Nat, +M: Nat, +c1: {Nat.is_lt(N, U32.to_nat(n)) == False{} : Bool}, +c2: {Nat.is_lt(1n+U32.to_nat(n), M) == False{} : Bool}, +hp: {prop(n) == True{} : Bool}, +lo: {Nat.is_lt(U32.to_nat(b), N) == False{} : Bool}, x: Bool, +e: {Nat.is_lt(U32.to_nat(b), M) == x : Bool}, k: @h: {Nat.is_lt(U32.to_nat(b), M) == False{} : Bool} -> {prop(b) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  match x:
    case True{}:
      XB(b, n, N, M, c1, c2, e, lo, hp)
    case False{}:
      k(e)

# below 1000: three digits, or 997..999
def CS3(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, +lo: {Nat.is_lt(U32.to_nat(b), 100n) == False{} : Bool}, x: Bool, +e: {Nat.is_lt(U32.to_nat(b), 997n) == x : Bool}) -> {prop(b) == True{} : Bool}:
  match x:
    case True{}:
      I3(b, hb, lo, e)
    case False{}:
      XS(b, 997, 997n, 998n, {==}, {==}, {==}, e, Nat.is_lt(U32.to_nat(b), 998n), {==}, h1 =>
        XS(b, 998, 998n, 999n, {==}, {==}, {==}, h1, Nat.is_lt(U32.to_nat(b), 999n), {==}, h2 =>
          XS(b, 999, 999n, 1000n, {==}, {==}, {==}, h2, Nat.is_lt(U32.to_nat(b), 1000n), {==}, h3 => I4(b, hb, h3))))

# below 100: two digits, or 98, 99
def CS2(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, +lo: {Nat.is_lt(U32.to_nat(b), 10n) == False{} : Bool}, x: Bool, +e: {Nat.is_lt(U32.to_nat(b), 98n) == x : Bool}) -> {prop(b) == True{} : Bool}:
  match x:
    case True{}:
      I2(b, hb, lo, e)
    case False{}:
      XS(b, 98, 98n, 99n, {==}, {==}, {==}, e, Nat.is_lt(U32.to_nat(b), 99n), {==}, h1 =>
        XS(b, 99, 99n, 100n, {==}, {==}, {==}, h1, Nat.is_lt(U32.to_nat(b), 100n), {==}, h2 => CS3(b, hb, h2, Nat.is_lt(U32.to_nat(b), 997n), {==})))

# below 10: one digit, or 9
def CS1(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}, x: Bool, +e: {Nat.is_lt(U32.to_nat(b), 9n) == x : Bool}) -> {prop(b) == True{} : Bool}:
  match x:
    case True{}:
      I1(b, hb, e)
    case False{}:
      XS(b, 9, 9n, 10n, {==}, {==}, {==}, e, Nat.is_lt(U32.to_nat(b), 10n), {==}, h1 => CS2(b, hb, h1, Nat.is_lt(U32.to_nat(b), 98n), {==}))

def PROP(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  CS1(b, hb, Nat.is_lt(U32.to_nat(b), 9n), {==})

# L's K digits read back as L, for K from 1 to 4
def PV(K: Nat, +k: U32, +l: U32, +hk: {U32.to_nat(k) == K : Nat}, +h0: {U32.is_lt(0, k) == True{} : Bool}, +h4: {U32.is_le(k, 4) == True{} : Bool}, +hl: {U32.is_lt(l, p10(k)) == True{} : Bool}, +hq: {U32.is_lt(l, 10000) == True{} : Bool}) -> {U32.to_nat(uall(Ustar.decw(K, l, SNil{}), 0)) == U32.to_nat(l) : Nat}:
  match K:
    case 0n:
      +ek = Nt.uinj(k, 0, hk)
      Arr.C1.Bool.clash.ft({U32.to_nat(uall(Ustar.decw(0n, l, SNil{}), 0)) == U32.to_nat(l) : Nat}, Equal.trans(Bool, False{}, U32.is_lt(0, k), True{}, Equal.cong(U32, Bool, z => U32.is_lt(0, z), 0, k, Equal.sym(U32, k, 0, ek)), h0))
    case 1n+(+K1):
      match K1:
        case 0n:
          +ek = Nt.uinj(k, 1, hk)
          UVAL(1n, l, lt.le(U32.to_nat(l), U32.to_nat(10), E10(1n), Nt.u.lt(l, 10, Equal.trans(Bool, U32.is_lt(l, 10), U32.is_lt(l, p10(k)), True{}, Equal.cong(U32, Bool, z => U32.is_lt(l, p10(z)), 1, k, Equal.sym(U32, k, 1, ek)), hl)), {==}))
        case 1n+(+K2):
          match K2:
            case 0n:
              +ek = Nt.uinj(k, 2, hk)
              UVAL(2n, l, lt.le(U32.to_nat(l), U32.to_nat(100), E10(2n), Nt.u.lt(l, 100, Equal.trans(Bool, U32.is_lt(l, 100), U32.is_lt(l, p10(k)), True{}, Equal.cong(U32, Bool, z => U32.is_lt(l, p10(z)), 2, k, Equal.sym(U32, k, 2, ek)), hl)), {==}))
            case 1n+(+K3):
              match K3:
                case 0n:
                  +ek = Nt.uinj(k, 3, hk)
                  UVAL(3n, l, lt.le(U32.to_nat(l), U32.to_nat(1000), E10(3n), Nt.u.lt(l, 1000, Equal.trans(Bool, U32.is_lt(l, 1000), U32.is_lt(l, p10(k)), True{}, Equal.cong(U32, Bool, z => U32.is_lt(l, p10(z)), 3, k, Equal.sym(U32, k, 3, ek)), hl)), {==}))
                case 1n+(+K4):
                  match K4:
                    case 0n:
                      UVAL(4n, l, lt.le(U32.to_nat(l), U32.to_nat(10000), E10(4n), Nt.u.lt(l, 10000, hq), {==}))
                    case 1n+(+K5):
                      +e4 = Equal.trans(Bool, U32.is_le(k, 4), Bool.not(Nat.is_lt(U32.to_nat(4), U32.to_nat(k))), Bool.not(Nat.is_lt(4n, 5n+K5)), Arr.BP.U.le(k, 4), Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(4n, z)), U32.to_nat(k), 5n+K5, hk))
                      Arr.C1.Bool.clash.ft({U32.to_nat(uall(Ustar.decw(5n+K5, l, SNil{}), 0)) == U32.to_nat(l) : Nat}, Equal.trans(Bool, False{}, U32.is_le(k, 4), True{}, Equal.sym(Bool, U32.is_le(k, 4), False{}, e4), h4))

# The record
# ----------

def hb7(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), 4104n) == True{} : Bool}:
  +N = String.length(name)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), 4104n), Nat.is_lt(Nat.add(7n, N), 4104n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4104n), U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), Nat.add(7n, N), Equal.trans(Nat, U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), Nat.add(N, 7n), Nat.add(7n, N), BN(name, hb), Arr.C4.Nat.add_comm(N, 7n))), hb)

# the record's length L read back by pax_path's unoctal_dec
def REC.l(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Ustar.unoctal_dec(Ustar.pax_record(name), 0, Ustar.head_digit_dec(Ustar.pax_record(name))) == Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32)) : U32}:
  +b = (Ustar.slen(name, 0) + 7 : U32)
  +l = Ustar.rec_len(b)
  +k = Ustar.ndigits(l)
  +K = U32.to_nat(k)
  +X = Ustar.decw(K, l, SNil{})
  +Y = String.append(" path=", String.append(name, "\n"))
  +hp = PROP(b, hb7(name, hb))
  +A1 = U32.is_eq((k + b : U32), l)
  +A2 = U32.is_lt(0, k)
  +A3 = U32.is_le(k, 4)
  +A4 = U32.is_lt(l, p10(k))
  +A5 = U32.is_lt(l, 10000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +r3 = Arr.BP.and.r(A3, Bool.and(A4, A5), r2)
  +pv = PV(K, k, l, {==}, Arr.BP.and.l(A2, Bool.and(A3, Bool.and(A4, A5)), r1), Arr.BP.and.l(A3, Bool.and(A4, A5), r2), Arr.BP.and.l(A4, A5, r3), Arr.BP.and.r(A4, A5, r3))
  Equal.trans(U32, Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), uall(X, 0), l, UA(X, Y, 0, alld.w(K, l, SNil{}, {==})), Nt.uinj(uall(X, 0), l, pv))

# the record is L bytes long
def REC.len(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {String.length(Ustar.pax_record(name)) == U32.to_nat(Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))) : Nat}:
  +b = (Ustar.slen(name, 0) + 7 : U32)
  +l = Ustar.rec_len(b)
  +k = Ustar.ndigits(l)
  +K = U32.to_nat(k)
  +N = String.length(name)
  +X = Ustar.decw(K, l, SNil{})
  +Y = String.append(" path=", String.append(name, "\n"))
  +hp = PROP(b, hb7(name, hb))
  +A1 = U32.is_eq((k + b : U32), l)
  +A2 = U32.is_lt(0, k)
  +A3 = U32.is_le(k, 4)
  +A4 = U32.is_lt(l, p10(k))
  +A5 = U32.is_lt(l, 10000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +ekb = Nt.ueq((k + b : U32), l, Arr.BP.and.l(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp))
  +el = Equal.trans(Nat, U32.to_nat(l), U32.to_nat((k + b : U32)), Nat.add(K, Nat.add(N, 7n)), Equal.cong(U32, Nat, z => U32.to_nat(z), l, (k + b : U32), Equal.sym(U32, (k + b : U32), l, ekb)),
    Equal.trans(Nat, U32.to_nat((k + b : U32)), Nat.add(K, U32.to_nat(b)), Nat.add(K, Nat.add(N, 7n)), SUMK(k, b, Arr.BP.and.l(A3, Bool.and(A4, A5), r2), hb7(name, hb)), Equal.cong(Nat, Nat, z => Nat.add(K, z), U32.to_nat(b), Nat.add(N, 7n), BN(name, hb))))
  +eY = Equal.trans(Nat, String.length(Y), Nat.add(7n, N), Nat.add(N, 7n), Equal.cong(Nat, Nat, z => Nat.add(6n, z), String.length(String.append(name, "\n")), Nat.add(1n, N), Equal.trans(Nat, String.length(String.append(name, "\n")), Nat.add(N, 1n), Nat.add(1n, N), T1.slen.app(name, "\n"), Arr.C4.Nat.add_comm(N, 1n))), Arr.C4.Nat.add_comm(7n, N))
  +eX = Equal.trans(Nat, String.length(X), Nat.add(K, 0n), K, len.w(K, l, SNil{}), Arr.C4.Nat.add_zero(K))
  +eL = Equal.trans(Nat, String.length(String.append(X, Y)), Nat.add(String.length(X), String.length(Y)), Nat.add(K, Nat.add(N, 7n)), T1.slen.app(X, Y),
    Equal.trans(Nat, Nat.add(String.length(X), String.length(Y)), Nat.add(K, String.length(Y)), Nat.add(K, Nat.add(N, 7n)), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(Y)), String.length(X), K, eX), Equal.cong(Nat, Nat, z => Nat.add(K, z), String.length(Y), Nat.add(N, 7n), eY)))
  Equal.trans(Nat, String.length(String.append(X, Y)), Nat.add(K, Nat.add(N, 7n)), U32.to_nat(l), eL, Equal.sym(Nat, U32.to_nat(l), Nat.add(K, Nat.add(N, 7n)), el))

# Reading the record back
# -----------------------

def ltS(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      ltS(p)

def K4(+k: U32, +h4: {U32.is_le(k, 4) == True{} : Bool}) -> {Nat.is_lt(4n, U32.to_nat(k)) == False{} : Bool}:
  notT(Nat.is_lt(4n, U32.to_nat(k)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(4), U32.to_nat(k))), U32.is_le(k, 4), True{}, Equal.sym(Bool, U32.is_le(k, 4), Bool.not(Nat.is_lt(U32.to_nat(4), U32.to_nat(k))), Arr.BP.U.le(k, 4)), h4))

# the record's length is its digits' count plus |name| + 7, below Bd(11)
def REC.el(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(String.length(Ustar.pax_record(name)), Lk.Bd(11n)) == True{} : Bool}:
  +b = (Ustar.slen(name, 0) + 7 : U32)
  +l = Ustar.rec_len(b)
  +k = Ustar.ndigits(l)
  +K = U32.to_nat(k)
  +N = String.length(name)
  +hp = PROP(b, hb7(name, hb))
  +A1 = U32.is_eq((k + b : U32), l)
  +A2 = U32.is_lt(0, k)
  +A3 = U32.is_le(k, 4)
  +A4 = U32.is_lt(l, p10(k))
  +A5 = U32.is_lt(l, 10000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +h4 = Arr.BP.and.l(A3, Bool.and(A4, A5), r2)
  +ekb = Nt.ueq((k + b : U32), l, Arr.BP.and.l(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp))
  +hB = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), 4104n), Nat.is_lt(U32.to_nat(b), 4104n), True{}, {==}, hb7(name, hb))
  +el = Equal.trans(Nat, U32.to_nat(l), U32.to_nat((k + b : U32)), Nat.add(K, U32.to_nat(b)), Equal.cong(U32, Nat, z => U32.to_nat(z), l, (k + b : U32), Equal.sym(U32, (k + b : U32), l, ekb)), SUMK(k, b, h4, hB))
  +eL = Equal.trans(Nat, String.length(Ustar.pax_record(name)), U32.to_nat(l), Nat.add(K, U32.to_nat(b)), REC.len(name, hb), el)
  Equal.trans(Bool, Nat.is_lt(String.length(Ustar.pax_record(name)), Lk.Bd(11n)), Nat.is_lt(Nat.add(K, U32.to_nat(b)), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), String.length(Ustar.pax_record(name)), Nat.add(K, U32.to_nat(b)), eL), SUMB(K, U32.to_nat(b), K4(k, h4), hB))

# x is not 0 when its value is a successor
def eqF.go(c: Bool, +x: U32, +e: {U32.is_eq(x, 0) == c : Bool}, +M: Nat, +h: {U32.to_nat(x) == 1n+M : Nat}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      +ex = Nt.ueq(x, 0, e)
      +e0 = Equal.trans(Nat, 0n, U32.to_nat(x), 1n+M, Equal.cong(U32, Nat, z => U32.to_nat(z), 0, x, Equal.sym(U32, x, 0, ex)), h)
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), 0n, 1n+M, e0))
    case False{}:
      {==}

def srr0(+s: String) -> {Ustar.srev(Ustar.srev(s, SNil{}), SNil{}) == s : String}:
  Equal.trans(String, Ustar.srev(Ustar.srev(s, SNil{}), SNil{}), String.append(s, SNil{}), s, T1.srr(s, SNil{}, SNil{}), T1.sapp.nil(s))

# stake of a whole string
def STK(+s: String) -> {Ustar.stake(String.length(s), s) == s : String}:
  Equal.trans(String, Ustar.srev(Ustar.stake_rev(String.length(s), s, SNil{}), SNil{}), Ustar.srev(Ustar.srev(s, SNil{}), SNil{}), s, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(String.length(s), s, SNil{}), Ustar.srev(s, SNil{}), T1.sts(s, String.length(s), SNil{}, ltS(String.length(s)))), srr0(s))

# sdrop of a whole string
def SDK(+s: String) -> {Ustar.sdrop(String.length(s), s) == SNil{} : String}:
  +e1 = Equal.cong(Nat, String, z => Ustar.sdrop(z, s), String.length(s), Nat.add(String.length(s), 0n), Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))))
  +e2 = Equal.cong(String, String, z => Ustar.sdrop(Nat.add(String.length(s), 0n), z), s, String.append(s, SNil{}), Equal.sym(String, String.append(s, SNil{}), s, T1.sapp.nil(s)))
  Equal.trans(String, Ustar.sdrop(String.length(s), s), Ustar.sdrop(Nat.add(String.length(s), 0n), s), SNil{}, e1, Equal.trans(String, Ustar.sdrop(Nat.add(String.length(s), 0n), s), Ustar.sdrop(Nat.add(String.length(s), 0n), String.append(s, SNil{})), SNil{}, e2, T1.sdr(s, 0n, SNil{})))

# sdrop_digits through a run of digits
def SDD(X: String, +Y: String, +h: {alld(X) == True{} : Bool}) -> {Ustar.sdrop_digits(String.append(X, Y), Ustar.head_digit_dec(String.append(X, Y))) == Ustar.sdrop_digits(Y, Ustar.head_digit_dec(Y)) : String}:
  match X:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(dg(c), alld(t), h)
      +h2 = Arr.BP.and.r(dg(c), alld(t), h)
      %Equal.sym(Bool, dg(c), True{}, h1) : {Ustar.sdrop_digits(SCon{Chr{c}, String.append(t, Y)}, _) == Ustar.sdrop_digits(Y, Ustar.head_digit_dec(Y)) : String}
      SDD(t, Y, h2)

def sub0(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

# a path= body's value
def PVAL(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Ustar.path_value(String.append("path=", String.append(name, "\n"))) == name : String}:
  +N = String.length(name)
  +v = String.append(name, "\n")
  +eN = Equal.trans(Nat, String.length(v), Nat.add(N, 1n), 1n+N, T1.slen.app(name, "\n"), Arr.C4.Nat.add_comm(N, 1n))
  +hv = Arr.BP.lt.trans(Nat.add(String.length(v), 0n), 4098n, Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(v), 0n), 4098n), Nat.is_lt(1n+N, 4098n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4098n), Nat.add(String.length(v), 0n), 1n+N, Equal.trans(Nat, Nat.add(String.length(v), 0n), String.length(v), 1n+N, Arr.C4.Nat.add_zero(String.length(v)), eN)), hb), {==})
  +es = Equal.trans(Nat, U32.to_nat(Ustar.slen(v, 0)), Nat.add(String.length(v), 0n), 1n+N, SLN(v, 0, 0n, {==}, hv), Equal.trans(Nat, Nat.add(String.length(v), 0n), String.length(v), 1n+N, Arr.C4.Nat.add_zero(String.length(v)), eN))
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(v, 0)), U32.to_nat(1)), Nat.is_lt(1n+N, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), U32.to_nat(Ustar.slen(v, 0)), 1n+N, es), Arr.V.Lt.no0(N))
  +eM = Equal.trans(Nat, U32.to_nat((Ustar.slen(v, 0) - 1 : U32)), Nat.sub(U32.to_nat(Ustar.slen(v, 0)), 1n), N, Arr.BP.U.sub(Ustar.slen(v, 0), 1, h1), Equal.trans(Nat, Nat.sub(U32.to_nat(Ustar.slen(v, 0)), 1n), Nat.sub(N, 0n), N, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Ustar.slen(v, 0)), 1n+N, es), sub0(N)))
  +eT = Equal.trans(String, Ustar.stake_rev(N, v, SNil{}), Ustar.stake_rev(Nat.add(N, 0n), v, SNil{}), Ustar.srev(name, SNil{}), Equal.cong(Nat, String, z => Ustar.stake_rev(z, v, SNil{}), N, Nat.add(N, 0n), Equal.sym(Nat, Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N))), T1.srt(name, 0n, "\n", SNil{}))
  Equal.trans(String, Ustar.stake(U32.to_nat((Ustar.slen(v, 0) - 1 : U32)), v), Ustar.stake(N, v), name, Equal.cong(Nat, String, z => Ustar.stake(z, v), U32.to_nat((Ustar.slen(v, 0) - 1 : U32)), N, eM),
    Equal.trans(String, Ustar.srev(Ustar.stake_rev(N, v, SNil{}), SNil{}), Ustar.srev(Ustar.srev(name, SNil{}), SNil{}), name, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(N, v, SNil{}), Ustar.srev(name, SNil{}), eT), srr0(name)))

# pax_path's step on a record of length L, read back whole
def PP(+p: Nat, +s: String, +found: String, +L: U32, +eL: {Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)) == L : U32}, +e0: {U32.is_eq(L, 0) == False{} : Bool}, +e1: {U32.is_lt(Ustar.slen(s, 0), L) == False{} : Bool}, +er: {Ustar.sdrop(U32.to_nat(L), s) == SNil{} : String}, +Bd: String, +eb: {Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))) == Bd : String}) -> {Ustar.pax_path(1n+p, s, found) == Ustar.pax_path(p, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}:
  %Equal.sym(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), L, eL) : {Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(s, 0), _)), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(_), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), found))) == Ustar.pax_path(p, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(Bool, U32.is_eq(L, 0), False{}, e0) : {Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(s, 0), L)), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == Ustar.pax_path(p, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(Bool, U32.is_lt(Ustar.slen(s, 0), L), False{}, e1) : {Ustar.pick_s(Bool.or(False{}, _), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == Ustar.pax_path(p, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(String, Ustar.sdrop(U32.to_nat(L), s), SNil{}, er) : {Ustar.pax_path(p, _, Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found)) == Ustar.pax_path(p, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Bd, eb) : {Ustar.pax_path(p, SNil{}, Ustar.pick_s(Ustar.starts_path(_), Ustar.path_value(_), found)) == Ustar.pax_path(p, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  {==}

# pax_path on nothing left: what it found
def PNIL(P: Nat, +f: String, +g: String, +e: {f == g : String}) -> {Ustar.pax_path(P, SNil{}, f) == g : String}:
  match P:
    case 0n:
      e
    case 1n+q:
      e

# pax_path reads the record back as the name
def REC.path(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Ustar.pax_path(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}) == name : String}:
  +s = Ustar.pax_record(name)
  +L = Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(L))
  +X = Ustar.decw(K, L, SNil{})
  +Y = String.append(" path=", String.append(name, "\n"))
  +Bd = String.append("path=", String.append(name, "\n"))
  +eLs = REC.len(name, hb)
  +eLn = Equal.trans(Nat, String.length(s), Nat.add(String.length(s), 0n), U32.to_nat(L), Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), U32.to_nat(L), Arr.C4.Nat.add_zero(String.length(s)), eLs))
  +esl = Nt.uinj(Ustar.slen(s, 0), L, Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(String.length(s), 0n), U32.to_nat(L), SLN(s, 0, 0n, {==}, Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(s), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(s), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), REC.el(name, hb))), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), U32.to_nat(L), Arr.C4.Nat.add_zero(String.length(s)), eLs)))
  +e1 = Equal.trans(Bool, U32.is_lt(Ustar.slen(s, 0), L), U32.is_lt(L, L), False{}, Equal.cong(U32, Bool, z => U32.is_lt(z, L), Ustar.slen(s, 0), L, esl), Equal.trans(Bool, U32.is_lt(L, L), Nat.is_lt(U32.to_nat(L), U32.to_nat(L)), False{}, Arr.AR.u32.lt(L, L), Pk.lt.irrefl(U32.to_nat(L))))
  +eY7 = Equal.trans(Nat, String.length(s), Nat.add(String.length(X), String.length(Y)), Nat.add(String.length(X), 6n+String.length(String.append(name, "\n"))), T1.slen.app(X, Y), {==})
  +e0 = eqF.go(U32.is_eq(L, 0), L, {==}, 5n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), Equal.trans(Nat, U32.to_nat(L), String.length(s), 6n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs), Equal.trans(Nat, String.length(s), Nat.add(String.length(X), 6n+String.length(String.append(name, "\n"))), 6n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), eY7, Arr.C4.Nat.add_comm(String.length(X), 6n+String.length(String.append(name, "\n"))))))
  +er = Equal.trans(String, Ustar.sdrop(U32.to_nat(L), s), Ustar.sdrop(String.length(s), s), SNil{}, Equal.cong(Nat, String, z => Ustar.sdrop(z, s), U32.to_nat(L), String.length(s), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs)), SDK(s))
  +est = Equal.trans(String, Ustar.stake(U32.to_nat(L), s), Ustar.stake(String.length(s), s), s, Equal.cong(Nat, String, z => Ustar.stake(z, s), U32.to_nat(L), String.length(s), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs)), STK(s))
  +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Ustar.sdrop(1n, Ustar.sdrop_digits(s, Ustar.head_digit_dec(s))), Bd, Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), Ustar.stake(U32.to_nat(L), s), s, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(String.append(X, Y), Ustar.head_digit_dec(String.append(X, Y))), Y, SDD(X, Y, alld.w(K, L, SNil{}, {==}))))
  +P = {5n+Nat.add(String.length(String.append(name, "\n")), String.length(X)) : Nat}
  +eLen = Equal.trans(Nat, String.length(s), Nat.add(String.length(X), 6n+String.length(String.append(name, "\n"))), 1n+P, eY7, Arr.C4.Nat.add_comm(String.length(X), 6n+String.length(String.append(name, "\n"))))
  Equal.trans(String, Ustar.pax_path(String.length(s), s, SNil{}), Ustar.pax_path(1n+P, s, SNil{}), name, Equal.cong(Nat, String, z => Ustar.pax_path(z, s, SNil{}), String.length(s), 1n+P, eLen),
    Equal.trans(String, Ustar.pax_path(1n+P, s, SNil{}), Ustar.pax_path(P, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), SNil{})), name, PP(P, s, SNil{}, L, REC.l(name, hb), e0, e1, er, Bd, eb), PNIL(P, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), SNil{}), name, Equal.cong(String, String, z => Ustar.pick_s(Ustar.starts_path(Bd), z, SNil{}), Ustar.path_value(Bd), name, PVAL(name, hb)))))
