# The pax record's length (Ustar.pax_record). A record is "L path=NAME\n"
# where L, in decimal, counts the whole record, its own digits included.
# Ustar.rec_len picks L from the rest's length b = |NAME| + 7; for every b
# up to 4103 (a name of at most 4096 bytes), checked by computation (CHK),
# L is b plus its digit count, and L is below 10^(that count) (PROP).
# Then L's digits read back as L (UVAL, unoctal_dec stopping at the
# space: REC.l) and the record is L bytes long (REC.len).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/divmod.bend as DM
import ../../deflate/proof/hft.bend as Hf
import ../../deflate/proof/sink.bend as Sk
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../ustar/ustar.bend as Ustar

# Decimal digits
# --------------

def d10.eq(+v: U32) -> {Nat.add(Nat.mul(U32.to_nat((v / 10 : U32)), 10n), U32.to_nat((v % 10 : U32))) == U32.to_nat(v) : Nat}:
  T2.ud.eq(v, 10, DM.div.ok(v, 10, {==}, {==}))

def d10.lt(+v: U32) -> {Nat.is_lt(U32.to_nat((v % 10 : U32)), 10n) == True{} : Bool}:
  T2.ud.lt(v, 10, DM.div.ok(v, 10, {==}, {==}))

def dg(+c: U32) -> Bool:
  (c >= 48 : U32) && (c <= 57 : U32)

def dga(+r: U32) -> Bool:
  Bool.and(Bool.and(U32.is_lt((48 + r : U32), 256), dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r))

def dg.k(R: Nat, +r: U32, +hr: {U32.to_nat(r) == R : Nat}, hR: {Nat.is_lt(R, 10n) == True{} : Bool}) -> {dga(r) == True{} : Bool}:
  match R:
    case 0n:
      %Equal.sym(U32, r, 0, Hf.uinj(r, 0, hr)) : {dga(_) == True{} : Bool}
      {==}
    case 1n+(+R1):
      match R1:
        case 0n:
          %Equal.sym(U32, r, 1, Hf.uinj(r, 1, hr)) : {dga(_) == True{} : Bool}
          {==}
        case 1n+(+R2):
          match R2:
            case 0n:
              %Equal.sym(U32, r, 2, Hf.uinj(r, 2, hr)) : {dga(_) == True{} : Bool}
              {==}
            case 1n+(+R3):
              match R3:
                case 0n:
                  %Equal.sym(U32, r, 3, Hf.uinj(r, 3, hr)) : {dga(_) == True{} : Bool}
                  {==}
                case 1n+(+R4):
                  match R4:
                    case 0n:
                      %Equal.sym(U32, r, 4, Hf.uinj(r, 4, hr)) : {dga(_) == True{} : Bool}
                      {==}
                    case 1n+(+R5):
                      match R5:
                        case 0n:
                          %Equal.sym(U32, r, 5, Hf.uinj(r, 5, hr)) : {dga(_) == True{} : Bool}
                          {==}
                        case 1n+(+R6):
                          match R6:
                            case 0n:
                              %Equal.sym(U32, r, 6, Hf.uinj(r, 6, hr)) : {dga(_) == True{} : Bool}
                              {==}
                            case 1n+(+R7):
                              match R7:
                                case 0n:
                                  %Equal.sym(U32, r, 7, Hf.uinj(r, 7, hr)) : {dga(_) == True{} : Bool}
                                  {==}
                                case 1n+(+R8):
                                  match R8:
                                    case 0n:
                                      %Equal.sym(U32, r, 8, Hf.uinj(r, 8, hr)) : {dga(_) == True{} : Bool}
                                      {==}
                                    case 1n+(+R9):
                                      match R9:
                                        case 0n:
                                          %Equal.sym(U32, r, 9, Hf.uinj(r, 9, hr)) : {dga(_) == True{} : Bool}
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
  T2.ueq(((48 + r : U32) - 48 : U32), r, Arr.BP.and.r(Bool.and(U32.is_lt((48 + r : U32), 256), dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), dgv(v)))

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

def cok.w(k: Nat, +v: U32, +tail: String, +h: {T2.cok(tail) == True{} : Bool}) -> {T2.cok(Ustar.decw(k, v, tail)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      cok.w(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail}, Arr.BP.and.mk(U32.is_lt((48 + v % 10 : U32), 256), T2.cok(tail), dg.lt(v), h))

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
    Sk.mulfit(Y, 10, T2.lt.sub(Nat.mul(U32.to_nat(Y), U32.to_nat(10)), Nat.mul(Qn, 10n), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => Nat.mul(z, 10n), U32.to_nat(Y), Qn, ih), Arr.V.Lt.mono(Nat.mul(Qn, 10n), Rn, Arr.C4.Nat.up(32n, 1n), T2.lt.sub(Nat.add(Nat.mul(Qn, 10n), Rn), V, Arr.C4.Nat.up(32n, 1n), ed, hV)))),
    Equal.cong(Nat, Nat, z => Nat.mul(z, 10n), U32.to_nat(Y), Qn, ih))

def uv.ea(+Y: U32, +Qn: Nat, +Rn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, 10n), Rn) == V : Nat}, +hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.add(U32.to_nat((Y * 10 : U32)), Rn) == V : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat((Y * 10 : U32)), Rn), Nat.add(Nat.mul(Qn, 10n), Rn), V, Equal.cong(Nat, Nat, z => Nat.add(z, Rn), U32.to_nat((Y * 10 : U32)), Nat.mul(Qn, 10n), uv.em(Y, Qn, Rn, V, ih, ed, hV)), ed)

def uv.fin(+Y: U32, +r: U32, +Qn: Nat, +V: Nat, +ih: {U32.to_nat(Y) == Qn : Nat}, +ed: {Nat.add(Nat.mul(Qn, 10n), U32.to_nat(r)) == V : Nat}, +hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((Y * 10 + r : U32)) == V : Nat}:
  Equal.trans(Nat, U32.to_nat((Y * 10 + r : U32)), Nat.add(U32.to_nat((Y * 10 : U32)), U32.to_nat(r)), V, Arr.BP.U.add((Y * 10 : U32), r, T2.lt.sub(Nat.add(U32.to_nat((Y * 10 : U32)), U32.to_nat(r)), V, Arr.C4.Nat.up(32n, 1n), uv.ea(Y, Qn, U32.to_nat(r), V, ih, ed, hV), hV)), uv.ea(Y, Qn, U32.to_nat(r), V, ih, ed, hV))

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
  Equal.trans(Nat, U32.to_nat(uall(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), 0)), U32.to_nat((Y * 10 + r : U32)), V, Equal.cong(U32, Nat, z => U32.to_nat(z), uall(Ustar.decw(p, q, SCon{Chr{dc}, SNil{}}), 0), (Y * 10 + r : U32), e2), uv.fin(Y, r, Qn, V, ih, ed, T2.u.val(v)))

# v below 10^k: its k digits read back as v
def UVAL(k: Nat, +v: U32, +hv: {Nat.is_lt(U32.to_nat(v), E10(k)) == True{} : Bool}) -> {U32.to_nat(uall(Ustar.decw(k, v, SNil{}), 0)) == U32.to_nat(v) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, U32.to_nat(v), 0n, Arr.AR.lt1.k(U32.to_nat(v), hv))
    case 1n+(+p):
      +q = (v / 10 : U32)
      +hq = lt10(U32.to_nat(q), E10(p), U32.to_nat((v % 10 : U32)), T2.lt.sub(Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat((v % 10 : U32))), U32.to_nat(v), Nat.mul(E10(p), 10n), d10.eq(v), hv))
      UVAL.s(p, v, UVAL(p, q, hq))

# The record's length, checked
# ----------------------------

def p10(+k: U32) -> U32:
  Ustar.pick(U32.is_eq(k, 1), 10, Ustar.pick(U32.is_eq(k, 2), 100, Ustar.pick(U32.is_eq(k, 3), 1000, 10000)))

def prop.l(+b: U32, +l: U32, +k: U32) -> Bool:
  Bool.and(U32.is_eq((k + b : U32), l), Bool.and(U32.is_lt(0, k), Bool.and(U32.is_le(k, 4), Bool.and(U32.is_lt(l, p10(k)), U32.is_lt((l / 10 : U32), 1000)))))

def prop.k(+b: U32, +l: U32) -> Bool:
  prop.l(b, l, Ustar.ndigits(l))

def prop(+b: U32) -> Bool:
  prop.k(b, Ustar.rec_len(b))

def chk(n: Nat, +b: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(prop(b), chk(p, (b + 1 : U32)))

def CHK() -> {chk(4104n, 0) == True{} : Bool}:
  {==}

def CHKg(n: Nat, +c: U32, +C: Nat, +hC: {U32.to_nat(c) == C : Nat}, +h: {chk(n, c) == True{} : Bool}, +b: U32, K: Nat, +e: {U32.to_nat(b) == Nat.add(K, C) : Nat}, +hk: {Nat.is_lt(K, n) == True{} : Bool}, +hc: {Nat.is_lt(Nat.add(n, C), Lk.Bd(11n)) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  match n:
    case 0n:
      Arr.C1.Bool.clash.ft({prop(b) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(K, 0n), True{}, Equal.sym(Bool, Nat.is_lt(K, 0n), False{}, Arr.V.Lt.no0(K)), hk))
    case 1n+(+p):
      match K:
        case 0n:
          +eb = Hf.uinj(b, c, Equal.trans(Nat, U32.to_nat(b), C, U32.to_nat(c), e, Equal.sym(Nat, U32.to_nat(c), C, hC)))
          Equal.trans(Bool, prop(b), prop(c), True{}, Equal.cong(U32, Bool, z => prop(z), b, c, eb), Arr.BP.and.l(prop(c), chk(p, (c + 1 : U32)), h))
        case 1n+(+k):
          +e2 = Equal.trans(Nat, U32.to_nat(b), 1n+Nat.add(k, C), Nat.add(k, 1n+C), e, Equal.sym(Nat, Nat.add(k, 1n+C), 1n+Nat.add(k, C), Arr.C4.Nat.add_succ(k, C)))
          +hc2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+C), Lk.Bd(11n)), Nat.is_lt(1n+Nat.add(p, C), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(p, 1n+C), 1n+Nat.add(p, C), Arr.C4.Nat.add_succ(p, C)), hc)
          +h1 = Arr.V.Lt.mono(1n+C, p, Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(1n+Nat.add(C, p), Lk.Bd(11n)), Nat.is_lt(1n+Nat.add(p, C), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+z, Lk.Bd(11n)), Nat.add(C, p), Nat.add(p, C), Arr.C4.Nat.add_comm(C, p)), hc))
          +hC2 = Lk.succ.ok(11n, {==}, c, C, hC, h1)
          CHKg(p, (c + 1 : U32), 1n+C, hC2, Arr.BP.and.r(prop(c), chk(p, (c + 1 : U32)), h), b, k, e2, hk, hc2)

def PROP(+b: U32, +hb: {Nat.is_lt(U32.to_nat(b), 4104n) == True{} : Bool}) -> {prop(b) == True{} : Bool}:
  CHKg(4104n, 0, 0n, {==}, CHK(), b, U32.to_nat(b), Equal.sym(Nat, Nat.add(U32.to_nat(b), 0n), U32.to_nat(b), Arr.C4.Nat.add_zero(U32.to_nat(b))), hb, {==})

# L's K digits read back as L, for K from 1 to 4
def PV(K: Nat, +k: U32, +l: U32, +hk: {U32.to_nat(k) == K : Nat}, +h0: {U32.is_lt(0, k) == True{} : Bool}, +h4: {U32.is_le(k, 4) == True{} : Bool}, +hl: {U32.is_lt(l, p10(k)) == True{} : Bool}, +hq: {U32.is_lt((l / 10 : U32), 1000) == True{} : Bool}) -> {U32.to_nat(uall(Ustar.decw(K, l, SNil{}), 0)) == U32.to_nat(l) : Nat}:
  match K:
    case 0n:
      +ek = Hf.uinj(k, 0, hk)
      Arr.C1.Bool.clash.ft({U32.to_nat(uall(Ustar.decw(0n, l, SNil{}), 0)) == U32.to_nat(l) : Nat}, Equal.trans(Bool, False{}, U32.is_lt(0, k), True{}, Equal.cong(U32, Bool, z => U32.is_lt(0, z), 0, k, Equal.sym(U32, k, 0, ek)), h0))
    case 1n+(+K1):
      match K1:
        case 0n:
          +ek = Hf.uinj(k, 1, hk)
          UVAL(1n, l, T1.u.lt(l, 10, Equal.trans(Bool, U32.is_lt(l, 10), U32.is_lt(l, p10(k)), True{}, Equal.cong(U32, Bool, z => U32.is_lt(l, p10(z)), 1, k, Equal.sym(U32, k, 1, ek)), hl)))
        case 1n+(+K2):
          match K2:
            case 0n:
              +ek = Hf.uinj(k, 2, hk)
              UVAL(2n, l, T1.u.lt(l, 100, Equal.trans(Bool, U32.is_lt(l, 100), U32.is_lt(l, p10(k)), True{}, Equal.cong(U32, Bool, z => U32.is_lt(l, p10(z)), 2, k, Equal.sym(U32, k, 2, ek)), hl)))
            case 1n+(+K3):
              match K3:
                case 0n:
                  +ek = Hf.uinj(k, 3, hk)
                  UVAL(3n, l, T1.u.lt(l, 1000, Equal.trans(Bool, U32.is_lt(l, 1000), U32.is_lt(l, p10(k)), True{}, Equal.cong(U32, Bool, z => U32.is_lt(l, p10(z)), 3, k, Equal.sym(U32, k, 3, ek)), hl)))
                case 1n+(+K4):
                  match K4:
                    case 0n:
                      +hq3 = T1.u.lt((l / 10 : U32), 1000, hq)
                      UVAL.s(3n, l, UVAL(3n, (l / 10 : U32), hq3))
                    case 1n+(+K5):
                      +e4 = Equal.trans(Bool, U32.is_le(k, 4), Bool.not(Nat.is_lt(U32.to_nat(4), U32.to_nat(k))), Bool.not(Nat.is_lt(4n, 5n+K5)), Arr.BP.U.le(k, 4), Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(4n, z)), U32.to_nat(k), 5n+K5, hk))
                      Arr.C1.Bool.clash.ft({U32.to_nat(uall(Ustar.decw(5n+K5, l, SNil{}), 0)) == U32.to_nat(l) : Nat}, Equal.trans(Bool, False{}, U32.is_le(k, 4), True{}, Equal.sym(Bool, U32.is_le(k, 4), False{}, e4), h4))

# Byte counts
# -----------

# slen counts the bytes (below Bd(11))
def SLN(s: String, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +h: {Nat.is_lt(Nat.add(String.length(s), A), Lk.Bd(11n)) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, acc)) == Nat.add(String.length(s), A) : Nat}:
  match s:
    case SNil{}:
      ha
    case SCon{+c, +t}:
      +es = Arr.C4.Nat.add_succ(String.length(t), A)
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(t), 1n+A), Lk.Bd(11n)), Nat.is_lt(1n+Nat.add(String.length(t), A), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(t), 1n+A), 1n+Nat.add(String.length(t), A), es), h)
      +hA = Arr.V.Lt.mono(1n+A, String.length(t), Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(1n+Nat.add(A, String.length(t)), Lk.Bd(11n)), Nat.is_lt(1n+Nat.add(String.length(t), A), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+z, Lk.Bd(11n)), Nat.add(A, String.length(t)), Nat.add(String.length(t), A), Arr.C4.Nat.add_comm(A, String.length(t))), h))
      Equal.trans(Nat, U32.to_nat(Ustar.slen(t, (acc + 1 : U32))), Nat.add(String.length(t), 1n+A), 1n+Nat.add(String.length(t), A), SLN(t, (acc + 1 : U32), 1n+A, Lk.succ.ok(11n, {==}, acc, A, ha, hA), h1), es)

# a name of at most 4096 bytes: the record's rest b = |name| + 7
def BN(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat((Ustar.slen(name, 0) + 7 : U32)) == Nat.add(String.length(name), 7n) : Nat}:
  +N = String.length(name)
  +hN = Arr.BP.lt.trans(Nat.add(N, 0n), 4097n, Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(Nat.add(N, 0n), 4097n), Nat.is_lt(N, 4097n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4097n), Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N)), hb), {==})
  +es = Equal.trans(Nat, U32.to_nat(Ustar.slen(name, 0)), Nat.add(N, 0n), N, SLN(name, 0, 0n, {==}, hN), Arr.C4.Nat.add_zero(N))
  +h7 = Arr.BP.lt.trans(Nat.add(U32.to_nat(Ustar.slen(name, 0)), U32.to_nat(7)), Lk.Bd(11n), Arr.C4.Nat.up(32n, 1n), Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(Ustar.slen(name, 0)), 7n), Lk.Bd(11n)), Nat.is_lt(Nat.add(N, 7n), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 7n), Lk.Bd(11n)), U32.to_nat(Ustar.slen(name, 0)), N, es), Arr.BP.lt.trans(Nat.add(N, 7n), 4104n, Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(Nat.add(N, 7n), 4104n), Nat.is_lt(Nat.add(7n, N), 4104n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4104n), Nat.add(N, 7n), Nat.add(7n, N), Arr.C4.Nat.add_comm(N, 7n)), hb), {==})), Lk.Bd.lt(11n, {==}))
  Equal.trans(Nat, U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), Nat.add(U32.to_nat(Ustar.slen(name, 0)), 7n), Nat.add(N, 7n), Arr.BP.U.add(Ustar.slen(name, 0), 7, h7), Equal.cong(Nat, Nat, z => Nat.add(z, 7n), U32.to_nat(Ustar.slen(name, 0)), N, es))

# k + b without wrapping, for k at most 4 and b below 4104
def SUMB(K: Nat, +B: Nat, +hK: {Nat.is_lt(4n, K) == False{} : Bool}, +hB: {Nat.is_lt(B, 4104n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(K, B), Lk.Bd(11n)) == True{} : Bool}:
  match K:
    case 0n:
      Arr.BP.lt.trans(B, 4104n, 8192n, hB, {==})
    case 1n+(+K1):
      match K1:
        case 0n:
          Arr.BP.lt.trans(B, 4104n, 8191n, hB, {==})
        case 1n+(+K2):
          match K2:
            case 0n:
              Arr.BP.lt.trans(B, 4104n, 8190n, hB, {==})
            case 1n+(+K3):
              match K3:
                case 0n:
                  Arr.BP.lt.trans(B, 4104n, 8189n, hB, {==})
                case 1n+(+K4):
                  match K4:
                    case 0n:
                      Arr.BP.lt.trans(B, 4104n, 8188n, hB, {==})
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
  +A5 = U32.is_lt((l / 10 : U32), 1000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +r3 = Arr.BP.and.r(A3, Bool.and(A4, A5), r2)
  +pv = PV(K, k, l, {==}, Arr.BP.and.l(A2, Bool.and(A3, Bool.and(A4, A5)), r1), Arr.BP.and.l(A3, Bool.and(A4, A5), r2), Arr.BP.and.l(A4, A5, r3), Arr.BP.and.r(A4, A5, r3))
  Equal.trans(U32, Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), uall(X, 0), l, UA(X, Y, 0, alld.w(K, l, SNil{}, {==})), Hf.uinj(uall(X, 0), l, pv))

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
  +A5 = U32.is_lt((l / 10 : U32), 1000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +ekb = T2.ueq((k + b : U32), l, Arr.BP.and.l(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp))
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
  +A5 = U32.is_lt((l / 10 : U32), 1000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +h4 = Arr.BP.and.l(A3, Bool.and(A4, A5), r2)
  +ekb = T2.ueq((k + b : U32), l, Arr.BP.and.l(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp))
  +hB = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), 4104n), Nat.is_lt(U32.to_nat(b), 4104n), True{}, {==}, hb7(name, hb))
  +el = Equal.trans(Nat, U32.to_nat(l), U32.to_nat((k + b : U32)), Nat.add(K, U32.to_nat(b)), Equal.cong(U32, Nat, z => U32.to_nat(z), l, (k + b : U32), Equal.sym(U32, (k + b : U32), l, ekb)), SUMK(k, b, h4, hB))
  +eL = Equal.trans(Nat, String.length(Ustar.pax_record(name)), U32.to_nat(l), Nat.add(K, U32.to_nat(b)), REC.len(name, hb), el)
  Equal.trans(Bool, Nat.is_lt(String.length(Ustar.pax_record(name)), Lk.Bd(11n)), Nat.is_lt(Nat.add(K, U32.to_nat(b)), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), String.length(Ustar.pax_record(name)), Nat.add(K, U32.to_nat(b)), eL), SUMB(K, U32.to_nat(b), K4(k, h4), hB))

# x is not 0 when its value is a successor
def eqF.go(c: Bool, +x: U32, +e: {U32.is_eq(x, 0) == c : Bool}, +M: Nat, +h: {U32.to_nat(x) == 1n+M : Nat}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      +ex = T2.ueq(x, 0, e)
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

# pax_path reads the record back as the name
def REC.path(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Ustar.pax_path(64n, Ustar.pax_record(name), SNil{}) == name : String}:
  +s = Ustar.pax_record(name)
  +L = Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(L))
  +X = Ustar.decw(K, L, SNil{})
  +Y = String.append(" path=", String.append(name, "\n"))
  +Bd = String.append("path=", String.append(name, "\n"))
  +eLs = REC.len(name, hb)
  +eLn = Equal.trans(Nat, String.length(s), Nat.add(String.length(s), 0n), U32.to_nat(L), Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), U32.to_nat(L), Arr.C4.Nat.add_zero(String.length(s)), eLs))
  +esl = Hf.uinj(Ustar.slen(s, 0), L, Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(String.length(s), 0n), U32.to_nat(L), SLN(s, 0, 0n, {==}, Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(s), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(s), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), REC.el(name, hb))), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), U32.to_nat(L), Arr.C4.Nat.add_zero(String.length(s)), eLs)))
  +e1 = Equal.trans(Bool, U32.is_lt(Ustar.slen(s, 0), L), U32.is_lt(L, L), False{}, Equal.cong(U32, Bool, z => U32.is_lt(z, L), Ustar.slen(s, 0), L, esl), Equal.trans(Bool, U32.is_lt(L, L), Nat.is_lt(U32.to_nat(L), U32.to_nat(L)), False{}, Arr.AR.u32.lt(L, L), Pk.lt.irrefl(U32.to_nat(L))))
  +eY7 = Equal.trans(Nat, String.length(s), Nat.add(String.length(X), String.length(Y)), Nat.add(String.length(X), 6n+String.length(String.append(name, "\n"))), T1.slen.app(X, Y), {==})
  +e0 = eqF.go(U32.is_eq(L, 0), L, {==}, 5n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), Equal.trans(Nat, U32.to_nat(L), String.length(s), 6n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs), Equal.trans(Nat, String.length(s), Nat.add(String.length(X), 6n+String.length(String.append(name, "\n"))), 6n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), eY7, Arr.C4.Nat.add_comm(String.length(X), 6n+String.length(String.append(name, "\n"))))))
  +er = Equal.trans(String, Ustar.sdrop(U32.to_nat(L), s), Ustar.sdrop(String.length(s), s), SNil{}, Equal.cong(Nat, String, z => Ustar.sdrop(z, s), U32.to_nat(L), String.length(s), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs)), SDK(s))
  +est = Equal.trans(String, Ustar.stake(U32.to_nat(L), s), Ustar.stake(String.length(s), s), s, Equal.cong(Nat, String, z => Ustar.stake(z, s), U32.to_nat(L), String.length(s), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs)), STK(s))
  +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Ustar.sdrop(1n, Ustar.sdrop_digits(s, Ustar.head_digit_dec(s))), Bd, Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), Ustar.stake(U32.to_nat(L), s), s, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(String.append(X, Y), Ustar.head_digit_dec(String.append(X, Y))), Y, SDD(X, Y, alld.w(K, L, SNil{}, {==}))))
  Equal.trans(String, Ustar.pax_path(64n, s, SNil{}), Ustar.pax_path(63n, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), SNil{})), name, PP(63n, s, SNil{}, L, REC.l(name, hb), e0, e1, er, Bd, eb), Equal.cong(String, String, z => Ustar.pax_path(63n, SNil{}, Ustar.pick_s(Ustar.starts_path(Bd), z, SNil{})), Ustar.path_value(Bd), name, PVAL(name, hb)))
