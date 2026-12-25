# The drive's windows (drive.bend), for decode_verified's good case: a
# drive that ends ok (Dr.ok) showed every window it has shown so far
# right (DA, DOKW: induction on the fuel, one step of drive a witness SW
# built from the request, STEPW); the last window ends where the output
# ends (DOKL); a right window is the output's bytes from its base (WOK).
import Base
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# Bools
def ANDL(+a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, h)

def ANDR(+a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Nt.clash.ft({b == True{} : Bool}, h)

def AND2(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, b), a, True{}, ha), hb)

# every window right
def all_ok(+out: List<&2, U32>, ws: List<&2, Dr.Wv>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, t}:
      Bool.and(Dr.win_ok(out, w), all_ok(out, t))

# wins_ok: every window right
def WA(+ws: List<&2, Dr.Wv>, +out: List<&2, U32>, +h: {Dr.wins_ok(ws, out) == True{} : Bool}) -> {all_ok(out, ws) == True{} : Bool}:
  match ws:
    case Nil{}:
      Nt.clash.ft({True{} == True{} : Bool}, h)
    case Con{+w, +t}:
      match w:
        case Dr.Wv{+b, +bs}:
          match t:
            case Nil{}:
              AND2(Dr.win_ok(out, Dr.Wv{b, bs}), True{}, ANDL(Dr.win_ok(out, Dr.Wv{b, bs}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)), h), {==})
            case Con{+t1, +tt}:
              AND2(Dr.win_ok(out, Dr.Wv{b, bs}), all_ok(out, Con{t1, tt}), ANDL(Dr.win_ok(out, Dr.Wv{b, bs}), Dr.wins_ok(Con{t1, tt}, out), h), WA(Con{t1, tt}, out, ANDR(Dr.win_ok(out, Dr.Wv{b, bs}), Dr.wins_ok(Con{t1, tt}, out), h)))

# all_ok of a reversal
def ARL(+xs: List<&2, Dr.Wv>, +L: List<&2, Dr.Wv>, +out: List<&2, U32>, +h: {all_ok(out, List.reverse.go(&2, Dr.Wv, xs, L)) == True{} : Bool}) -> {all_ok(out, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      ANDR(Dr.win_ok(out, x), all_ok(out, L), ARL(t, Con{x, L}, out, h))

def AR(+xs: List<&2, Dr.Wv>, +L: List<&2, Dr.Wv>, +out: List<&2, U32>, +h: {all_ok(out, List.reverse.go(&2, Dr.Wv, xs, L)) == True{} : Bool}) -> {all_ok(out, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      AND2(Dr.win_ok(out, x), all_ok(out, t), ANDL(Dr.win_ok(out, x), all_ok(out, L), ARL(t, Con{x, L}, out, h)), AR(t, Con{x, L}, out, h))

# a drive's end read out ok: every window right
def ENDOK(+x: List<&2, Dr.Wv>, st: Rr.Rs, +out: List<&2, U32>, +h: {Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, x), st}) == True{} : Bool}) -> {all_ok(out, x) == True{} : Bool}:
  match st:
    case Rr.RDone{}:
      AR(x, [], out, WA(List.reverse(&2, Dr.Wv, x), out, h))
    case Rr.RGo{}:
      Nt.clash.ft({all_ok(out, x) == True{} : Bool}, h)
    case Rr.RFull{}:
      Nt.clash.ft({all_ok(out, x) == True{} : Bool}, h)
    case Rr.RIn{}:
      Nt.clash.ft({all_ok(out, x) == True{} : Bool}, h)
    case Rr.RBadCrc{}:
      Nt.clash.ft({all_ok(out, x) == True{} : Bool}, h)
    case Rr.RBadSize{}:
      Nt.clash.ft({all_ok(out, x) == True{} : Bool}, h)
    case Rr.RBadData{}:
      Nt.clash.ft({all_ok(out, x) == True{} : Bool}, h)

def DRE(+f: Nat, +x: List<&2, Dr.Wv>, -st: Rr.Rs, +z: List<&2, U32>, +lim: U32) -> {Dr.drive(f, Dr.DEnd{x, st}, z, lim) == Dr.Dv{List.reverse(&2, Dr.Wv, x), st} : Dr.Dv}:
  match f:
    case 0n:
      {==}
    case 1n+(+g):
      {==}

# one drive step from acc: it ends or goes on with acc, or with one more
# window on acc
type SW<-v: Dr.Ds, -acc: List<&2, Dr.Wv>> is Type:
  E0{st: Rr.Rs, hd: {v == Dr.DEnd{acc, st} : Dr.Ds}}
  E1{w: Dr.Wv, st: Rr.Rs, hd: {v == Dr.DEnd{w <> acc, st} : Dr.Ds}}
  Q0{q: Rr.Gq, ss: List<&2, U32>, base: U64.U64, hd: {v == Dr.DQ{q, ss, base, acc} : Dr.Ds}}
  Q1{q: Rr.Gq, ss: List<&2, U32>, base: U64.U64, w: Dr.Wv, hd: {v == Dr.DQ{q, ss, base, w <> acc} : Dr.Ds}}

def SWN(+n: U32, s: Rr.Gs, +base: U64.U64, +w: Dr.Wv, +acc: List<&2, Dr.Wv>, +lim: U32, a: Array<U32>, r: U32 & List<&2, U32>) -> SW<Dr.dw_next(r, a, n, s, base, w <> acc, lim), acc>:
  match r:
    case (+want, +ss2):
      Q1{Rr.gs_next_l(a, s, Rr.drop_for(n, want), lim), ss2, U64.add_u32(base, Rr.drop_for(n, want)), w, {==}}

def SWW(+n: U32, s: Rr.Gs, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +lim: U32, eof: Bool, g: Dr.Gb) -> SW<Dr.dw_win(g, n, eof, s, ss, base, acc, lim), acc>:
  match eof:
    case True{}:
      match g:
        case Dr.Gb{a, +bs}:
          E1{Dr.Wv{base, List.reverse(&2, U32, bs)}, Rr.RDone{}, {==}}
    case False{}:
      match g:
        case Dr.Gb{a, +bs}:
          SWN(n, s, base, Dr.Wv{base, List.reverse(&2, U32, bs)}, acc, lim, a, Dr.ask(ss))

def STEPW(q: Rr.Gq, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32) -> SW<Dr.dstep(lim, q, z, ss, base, acc), acc>:
  match q:
    case Rr.GWin{a, +n, eof, s}:
      SWW(n, s, ss, base, acc, lim, eof, Dr.get_bytes(U32.to_nat(n), Dr.Gb{a, []}, 0))
    case Rr.GFill{a, +off, +start, +k, s}:
      Q0{Rr.gs_fed_l(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, s, lim), ss, base, {==}}
    case Rr.GYield{s}:
      Q0{Rr.gs_go_l(s, lim), ss, base, {==}}
    case Rr.GBad{st}:
      E0{st, {==}}

# Exported: a drive that ends ok has every window shown so far right
def DA(+f: Nat, -q: Rr.Gq, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32, +out: List<&2, U32>, +h: {Dr.ok(out, Dr.drive(f, Dr.DQ{q, ss, base, acc}, z, lim)) == True{} : Bool}, sw: SW<Dr.dstep(lim, q, z, ss, base, acc), acc>) -> {all_ok(out, acc) == True{} : Bool}:
  match f:
    case 0n:
      Nt.clash.ft({all_ok(out, acc) == True{} : Bool}, h)
    case 1n+(+g):
      match sw:
        case E0{st, +hd}:
          +h1 = Equal.trans(Bool, Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}), Dr.ok(out, Dr.drive(g, Dr.dstep(lim, q, z, ss, base, acc), z, lim)), True{},
            Equal.trans(Bool, Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}), Dr.ok(out, Dr.drive(g, Dr.DEnd{acc, st}, z, lim)), Dr.ok(out, Dr.drive(g, Dr.dstep(lim, q, z, ss, base, acc), z, lim)),
              Equal.cong(Dr.Dv, Bool, y => Dr.ok(out, y), Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}, Dr.drive(g, Dr.DEnd{acc, st}, z, lim), Equal.sym(Dr.Dv, Dr.drive(g, Dr.DEnd{acc, st}, z, lim), Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}, DRE(g, acc, st, z, lim))),
              Equal.cong(Dr.Ds, Bool, y => Dr.ok(out, Dr.drive(g, y, z, lim)), Dr.DEnd{acc, st}, Dr.dstep(lim, q, z, ss, base, acc), Equal.sym(Dr.Ds, Dr.dstep(lim, q, z, ss, base, acc), Dr.DEnd{acc, st}, hd))),
            h)
          ENDOK(acc, st, out, h1)
        case E1{+w, st, +hd}:
          +h1 = Equal.trans(Bool, Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, w <> acc), st}), Dr.ok(out, Dr.drive(g, Dr.dstep(lim, q, z, ss, base, acc), z, lim)), True{},
            Equal.trans(Bool, Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, w <> acc), st}), Dr.ok(out, Dr.drive(g, Dr.DEnd{w <> acc, st}, z, lim)), Dr.ok(out, Dr.drive(g, Dr.dstep(lim, q, z, ss, base, acc), z, lim)),
              Equal.cong(Dr.Dv, Bool, y => Dr.ok(out, y), Dr.Dv{List.reverse(&2, Dr.Wv, w <> acc), st}, Dr.drive(g, Dr.DEnd{w <> acc, st}, z, lim), Equal.sym(Dr.Dv, Dr.drive(g, Dr.DEnd{w <> acc, st}, z, lim), Dr.Dv{List.reverse(&2, Dr.Wv, w <> acc), st}, DRE(g, w <> acc, st, z, lim))),
              Equal.cong(Dr.Ds, Bool, y => Dr.ok(out, Dr.drive(g, y, z, lim)), Dr.DEnd{w <> acc, st}, Dr.dstep(lim, q, z, ss, base, acc), Equal.sym(Dr.Ds, Dr.dstep(lim, q, z, ss, base, acc), Dr.DEnd{w <> acc, st}, hd))),
            h)
          ANDR(Dr.win_ok(out, w), all_ok(out, acc), ENDOK(w <> acc, st, out, h1))
        case Q0{q2, +ss2, +base2, +hd}:
          +h1 = Equal.trans(Bool, Dr.ok(out, Dr.drive(g, Dr.DQ{q2, ss2, base2, acc}, z, lim)), Dr.ok(out, Dr.drive(g, Dr.dstep(lim, q, z, ss, base, acc), z, lim)), True{},
            Equal.cong(Dr.Ds, Bool, y => Dr.ok(out, Dr.drive(g, y, z, lim)), Dr.DQ{q2, ss2, base2, acc}, Dr.dstep(lim, q, z, ss, base, acc), Equal.sym(Dr.Ds, Dr.dstep(lim, q, z, ss, base, acc), Dr.DQ{q2, ss2, base2, acc}, hd)), h)
          DA(g, q2, ss2, base2, acc, z, lim, out, h1, STEPW(q2, ss2, base2, acc, z, lim))
        case Q1{q2, +ss2, +base2, +w, +hd}:
          +h1 = Equal.trans(Bool, Dr.ok(out, Dr.drive(g, Dr.DQ{q2, ss2, base2, w <> acc}, z, lim)), Dr.ok(out, Dr.drive(g, Dr.dstep(lim, q, z, ss, base, acc), z, lim)), True{},
            Equal.cong(Dr.Ds, Bool, y => Dr.ok(out, Dr.drive(g, y, z, lim)), Dr.DQ{q2, ss2, base2, w <> acc}, Dr.dstep(lim, q, z, ss, base, acc), Equal.sym(Dr.Ds, Dr.dstep(lim, q, z, ss, base, acc), Dr.DQ{q2, ss2, base2, w <> acc}, hd)), h)
          ANDR(Dr.win_ok(out, w), all_ok(out, acc), DA(g, q2, ss2, base2, w <> acc, z, lim, out, h1, STEPW(q2, ss2, base2, w <> acc, z, lim)))

# Exported: the newest window of an ok drive is right (q live; DOKW.s with
# STEPW's witness built elsewhere)
def DOKW.s(+f: Nat, -q: Rr.Gq, +ss: List<&2, U32>, +base: U64.U64, +w: Dr.Wv, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32, +out: List<&2, U32>, +h: {Dr.ok(out, Dr.drive(f, Dr.DQ{q, ss, base, w <> acc}, z, lim)) == True{} : Bool}, sw: SW<Dr.dstep(lim, q, z, ss, base, w <> acc), w <> acc>) -> {Dr.win_ok(out, w) == True{} : Bool}:
  ANDL(Dr.win_ok(out, w), all_ok(out, acc), DA(f, q, ss, base, w <> acc, z, lim, out, h, sw))

def DOKW(+f: Nat, q: Rr.Gq, +ss: List<&2, U32>, +base: U64.U64, +w: Dr.Wv, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32, +out: List<&2, U32>, +h: {Dr.ok(out, Dr.drive(f, Dr.DQ{q, ss, base, w <> acc}, z, lim)) == True{} : Bool}) -> {Dr.win_ok(out, w) == True{} : Bool}:
  DOKW.s(f, q, ss, base, w, acc, z, lim, out, h, STEPW(q, ss, base, w <> acc, z, lim))

# wins_ok of a list holds of its nonempty suffixes
def SUF(+xs: List<&2, Dr.Wv>, +l: Dr.Wv, +lt: List<&2, Dr.Wv>, +out: List<&2, U32>, +h: {Dr.wins_ok(List.reverse.go(&2, Dr.Wv, xs, Con{l, lt}), out) == True{} : Bool}) -> {Dr.wins_ok(Con{l, lt}, out) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      match x:
        case Dr.Wv{+xb, +xbs}:
          ANDR(Dr.win_ok(out, Dr.Wv{xb, xbs}), Dr.wins_ok(Con{l, lt}, out), SUF(t, Dr.Wv{xb, xbs}, Con{l, lt}, out, h))

# Exported: the last window ends where the output ends ...
def DOKL(+b: U64.U64, +bs: List<&2, U32>, +acc: List<&2, Dr.Wv>, +out: List<&2, U32>, +h: {Dr.wins_ok(List.reverse(&2, Dr.Wv, Dr.Wv{b, bs} <> acc), out) == True{} : Bool}) -> {Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)) == True{} : Bool}:
  ANDR(Dr.win_ok(out, Dr.Wv{b, bs}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)), SUF(acc, Dr.Wv{b, bs}, [], out, h))

# ... and is right
def DOKL.w(+b: U64.U64, +bs: List<&2, U32>, +acc: List<&2, Dr.Wv>, +out: List<&2, U32>, +h: {Dr.wins_ok(List.reverse(&2, Dr.Wv, Dr.Wv{b, bs} <> acc), out) == True{} : Bool}) -> {Dr.win_ok(out, Dr.Wv{b, bs}) == True{} : Bool}:
  ANDL(Dr.win_ok(out, Dr.Wv{b, bs}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)), SUF(acc, Dr.Wv{b, bs}, [], out, h))

# Nat order
def GE1(+c: Nat, +a: Nat, +h: {Nat.is_lt(a, c) == False{} : Bool}) -> {Nat.is_lt(1n+a, c) == False{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+(+e):
      match a:
        case 0n:
          Nt.clash.ft({Nat.is_lt(1n, 1n+e) == False{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, 1n+e), False{}, h))
        case 1n+(+p):
          GE1(e, p, h)

def NLT(+c: Nat, +x: Nat, +y: Nat, +h1: {Nat.is_lt(y, x) == False{} : Bool}, +h2: {Nat.is_lt(y, c) == True{} : Bool}) -> {Nat.is_lt(x, c) == True{} : Bool}:
  match c:
    case 0n:
      Nt.lt0.no({Nat.is_lt(x, 0n) == True{} : Bool}, y, h2)
    case 1n+(+e):
      match x:
        case 0n:
          {==}
        case 1n+(+p):
          match y:
            case 0n:
              Nt.clash.ft({Nat.is_lt(1n+p, 1n+e) == True{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, 1n+p), False{}, h1))
            case 1n+(+r):
              NLT(e, p, r, h1, h2)

# take and drop are no longer than their list
def TL(+xs: List<&2, U32>, +k: Nat) -> {Nat.is_lt(Pk.lenn(xs), Pk.lenn(List.take(&2, U32, xs, k))) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      match k:
        case 0n:
          {==}
        case 1n+(+p):
          TL(t, p)

def DL(+xs: List<&2, U32>, +k: Nat) -> {Nat.is_lt(Pk.lenn(xs), Pk.lenn(List.drop(&2, U32, xs, k))) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      match k:
        case 0n:
          Pk.lt.irrefl(1n+Pk.lenn(t))
        case 1n+(+p):
          GE1(Pk.lenn(List.drop(&2, U32, t, p)), Pk.lenn(t), DL(t, p))

# B <= |out|: B and a take from B fit in out
def TD(+out: List<&2, U32>, +B: Nat, +k: Nat, +hB: {Nat.is_lt(Pk.lenn(out), B) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), Nat.add(B, Pk.lenn(List.take(&2, U32, List.drop(&2, U32, out, B), k)))) == False{} : Bool}:
  match out:
    case Nil{}:
      match B:
        case 0n:
          {==}
        case 1n+(+p):
          Nt.clash.ft({Nat.is_lt(0n, Nat.add(1n+p, Pk.lenn(List.take(&2, U32, List.drop(&2, U32, [], 1n+p), k)))) == False{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, 1n+p), False{}, hB))
    case Con{+x, +t}:
      match B:
        case 0n:
          TL(Con{x, t}, k)
        case 1n+(+p):
          TD(t, p, k, hB)

# leq is equality
def LEQ(+xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Dr.leq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, +yt}:
          Nt.clash.ft({[] == Con{y, yt} : List<&2, U32>}, h)
    case Con{+x, +xt}:
      match ys:
        case Nil{}:
          Nt.clash.ft({Con{x, xt} == [] : List<&2, U32>}, h)
        case Con{+y, +yt}:
          +ex = Nt.ueq(x, y, ANDL(U32.is_eq(x, y), Dr.leq(xt, yt), h))
          +et = LEQ(xt, yt, ANDR(U32.is_eq(x, y), Dr.leq(xt, yt), h))
          Equal.trans(List<&2, U32>, Con{x, xt}, Con{y, xt}, Con{y, yt}, Equal.cong(U32, List<&2, U32>, a => Con{a, xt}, x, y, ex), Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{y, l}, xt, yt, et))

# Exported: a right window is the output's bytes from its base
def WOK(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +out: List<&2, U32>, +ho: {Nat.is_lt(Pk.lenn(out), Lk.Bd(d)) == True{} : Bool}, +b: U64.U64, +bs: List<&2, U32>, +h: {Dr.win_ok(out, Dr.Wv{b, bs}) == True{} : Bool}) -> {bs == List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(b)), Pk.lenn(bs)) : List<&2, U32>}:
  +B = U64.to_nat(b)
  +K = U32.to_nat(BL.len(bs))
  +Dp = List.drop(&2, U32, out, B)
  +e1 = LEQ(bs, List.take(&2, U32, Dp, K), h)
  +hy = NLT(Lk.Bd(d), Pk.lenn(Dp), Pk.lenn(out), DL(out, B), ho)
  +hx = NLT(Lk.Bd(d), Pk.lenn(List.take(&2, U32, Dp, K)), Pk.lenn(Dp), TL(Dp, K), hy)
  +hbs = Equal.trans(Bool, Nat.is_lt(Pk.lenn(bs), Lk.Bd(d)), Nat.is_lt(Pk.lenn(List.take(&2, U32, Dp, K)), Lk.Bd(d)), True{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(l), Lk.Bd(d)), bs, List.take(&2, U32, Dp, K), e1), hx)
  Equal.trans(List<&2, U32>, bs, List.take(&2, U32, Dp, K), List.take(&2, U32, Dp, Pk.lenn(bs)), e1, Equal.cong(Nat, List<&2, U32>, k => List.take(&2, U32, Dp, k), K, Pk.lenn(bs), Lk.len.vd(bs, d, h2, hbs)))

# Exported: a right window from a base B <= |out| ends by out's end. (B
# <= |out| is needed: an empty window past the end is right.)
def WOK.le(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +out: List<&2, U32>, +ho: {Nat.is_lt(Pk.lenn(out), Lk.Bd(d)) == True{} : Bool}, +b: U64.U64, +bs: List<&2, U32>, +h: {Dr.win_ok(out, Dr.Wv{b, bs}) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(b), Pk.lenn(bs))) == False{} : Bool}:
  +B = U64.to_nat(b)
  -T = List.take(&2, U32, List.drop(&2, U32, out, B), Pk.lenn(bs))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), Nat.add(B, Pk.lenn(bs))), Nat.is_lt(Pk.lenn(out), Nat.add(B, Pk.lenn(T))), False{},
    Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(out), Nat.add(B, Pk.lenn(l))), bs, T, WOK(d, h2, out, ho, b, bs, h)),
    TD(out, B, Pk.lenn(bs), hB))
