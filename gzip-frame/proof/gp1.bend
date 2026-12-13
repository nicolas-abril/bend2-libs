# Law source_complete_any (gz-complete): the caller's progress. PT is the
# part of gq1's JS that ties a state to the way the caller reached it
# (sched.bend's base and moves): the base b is the history's length |G|
# (the bytes dropped from windows so far), at most |out| < 2^64, and the
# moves c are at most |G| + (I + N) + (eof ? 1 : 0), the input read so far
# and the output dropped so far, so c <= |z| + |out| + 1. PS: the start;
# PW: a window step dropping dw bytes (a move when dw > 0); PF: a feed (a
# move: it reads a byte more, or the size turns known and eof True).
import Base
import ../sched.bend as Sc
import ../../u64/u64.bend as U64
import ../../deflate/proof/wu64.bend as Wu
import ../../deflate/proof/wdv.bend as Wv
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# the eof bit: 1 once the input's end is known to be in the window
def pb(eof: Bool) -> Nat:
  match eof:
    case True{}:
      1n
    case False{}:
      0n

# Exported: the progress facts of a state reached with base b in c moves
def PT(+b: U64.U64, +c: Nat, +out: List<&2, U32>, +I: Nat, +N: Nat, +G: List<&2, U32>, +eof: Bool) -> Data:
  Sigma<&2, &2, {U64.to_nat(b) == Pk.lenn(G) : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(G), 1n+Pk.lenn(out)) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, _ =>
  {Nat.is_lt(c, 1n+Nat.add(Pk.lenn(G), Nat.add(pb(eof), Nat.add(I, N)))) == True{} : Bool}>>>

# Exported: the start (no history, no moves)
def PS(+out: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}) -> PT(U64.zero(), 0n, out, I, N, [], eof):
  ({==}, ({==}, (ho, {==})))

# c <= Gl + R and m <= D: c + m <= (D + Gl) + R
def ARW(+c: Nat, +Gl: Nat, +R: Nat, +m: Nat, +D: Nat, +h1: {Nat.is_lt(c, 1n+Nat.add(Gl, R)) == True{} : Bool}, +h2: {Nat.is_lt(m, 1n+D) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, m), 1n+Nat.add(Nat.add(D, Gl), R)) == True{} : Bool}:
  +h = Nt.add.le(c, m, Nat.add(Gl, R), D, h1, h2)
  +e = Equal.trans(Nat, Nat.add(Nat.add(Gl, R), D), Nat.add(D, Nat.add(Gl, R)), Nat.add(Nat.add(D, Gl), R), Arr.C4.Nat.add_comm(Nat.add(Gl, R), D), Equal.sym(Nat, Nat.add(Nat.add(D, Gl), R), Nat.add(D, Nat.add(Gl, R)), Arr.C4.Nat.add_assoc(D, Gl, R)))
  Nt.le.rwb(Nat.add(c, m), Nat.add(Nat.add(Gl, R), D), Nat.add(Nat.add(D, Gl), R), e, h)

# a window answer's move is at most the bytes it drops (a drop of 0 is no
# move; any other is at least 1 byte)
def MLD(q: Bool, +dw: U32, +D: Nat, +hD: {U32.to_nat(dw) == D : Nat}, +hq: {U32.is_eq(dw, 0) == q : Bool}) -> {Nat.is_lt(Sc.moved(q), 1n+D) == True{} : Bool}:
  match q D:
    case True{} D:
      {==}
    case False{} 0n:
      +e = Nt.uinj(dw, 0, hD)
      +h = Equal.trans(Bool, True{}, U32.is_eq(0, 0), False{}, {==}, Equal.trans(Bool, U32.is_eq(0, 0), U32.is_eq(dw, 0), False{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), 0, dw, Equal.sym(U32, dw, 0, e)), hq))
      Arr.C1.Bool.clash.tf({Nat.is_lt(Sc.moved(False{}), 1n+0n) == True{} : Bool}, h)
    case False{} 1n+(+k):
      {==}

# Exported: the window step: dw bytes dropped (dp, |G| + dw <= |out|)
def PW(+b: U64.U64, +c: Nat, +out: List<&2, U32>, +I: Nat, +N: Nat, +G: List<&2, U32>, +eof: Bool, pt: PT(b, c, out, I, N, G, eof), +dw: U32, +dp: List<&2, U32>, +hdp: {Pk.lenn(dp) == U32.to_nat(dw) : Nat}, +hDY: {Nat.is_lt(Nat.add(Pk.lenn(G), U32.to_nat(dw)), 1n+Pk.lenn(out)) == True{} : Bool})
    -> PT(U64.add_u32(b, dw), Nat.add(c, Sc.moved(U32.is_eq(dw, 0))), out, I, N, Lk.lapp(dp, G), eof):
  match pt:
    case (+hb, q1):
      match q1:
        case (+hGo, q2):
          match q2:
            case (+ho, +hc):
              +D = U32.to_nat(dw)
              +eL = Equal.trans(Nat, Pk.lenn(Lk.lapp(dp, G)), Nat.add(Pk.lenn(dp), Pk.lenn(G)), Nat.add(D, Pk.lenn(G)), Wv.LL(dp, G), Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(G)), Pk.lenn(dp), D, hdp))
              +eL2 = Equal.trans(Nat, Pk.lenn(Lk.lapp(dp, G)), Nat.add(D, Pk.lenn(G)), Nat.add(Pk.lenn(G), D), eL, Arr.C4.Nat.add_comm(D, Pk.lenn(G)))
              +hW = Nt.le.lt(Nat.add(Pk.lenn(G), D), Pk.lenn(out), U64.up(64n, 1n), hDY, ho)
              +hb2 = Equal.trans(Nat, U64.to_nat(U64.add_u32(b, dw)), Nat.add(Pk.lenn(G), D), Pk.lenn(Lk.lapp(dp, G)), Wu.ADD32(b, dw, Pk.lenn(G), hb, U64.up(64n, 1n), {==}, hW), Equal.sym(Nat, Pk.lenn(Lk.lapp(dp, G)), Nat.add(Pk.lenn(G), D), eL2))
              +hGo2 = Nt.le.rw(Pk.lenn(Lk.lapp(dp, G)), Nat.add(Pk.lenn(G), D), Pk.lenn(out), eL2, hDY)
              +R = Nat.add(pb(eof), Nat.add(I, N))
              +hm = MLD(U32.is_eq(dw, 0), dw, D, {==}, {==})
              +h3 = ARW(c, Pk.lenn(G), R, Sc.moved(U32.is_eq(dw, 0)), D, hc, hm)
              +hc2 = Nt.le.rwb(Nat.add(c, Sc.moved(U32.is_eq(dw, 0))), Nat.add(Nat.add(D, Pk.lenn(G)), R), Nat.add(Pk.lenn(Lk.lapp(dp, G)), R), Equal.cong(Nat, Nat, x => Nat.add(x, R), Nat.add(D, Pk.lenn(G)), Pk.lenn(Lk.lapp(dp, G)), Equal.sym(Nat, Pk.lenn(Lk.lapp(dp, G)), Nat.add(D, Pk.lenn(G)), eL)), h3)
              (hb2, (hGo2, (ho, hc2)))

# a feed's progress: a byte more, or eof turned True
def OG(eof2: Bool, +g: Nat, +h: {Bool.or(eof2, Nat.is_lt(0n, g)) == True{} : Bool}) -> {Nat.is_lt(1n, 1n+Nat.add(pb(eof2), g)) == True{} : Bool}:
  match eof2 g:
    case True{} g:
      {==}
    case False{} 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, 1n+Nat.add(pb(False{}), 0n)) == True{} : Bool}, h)
    case False{} 1n+(+k):
      {==}

# c <= Gl + Y and 1 <= e + g: 1 + c <= Gl + (e + (Y + g))
def ARF(+c: Nat, +Gl: Nat, +Y: Nat, +e: Nat, +g: Nat, +h1: {Nat.is_lt(c, 1n+Nat.add(Gl, Y)) == True{} : Bool}, +h2: {Nat.is_lt(1n, 1n+Nat.add(e, g)) == True{} : Bool}) -> {Nat.is_lt(1n+c, 1n+Nat.add(Gl, Nat.add(e, Nat.add(Y, g)))) == True{} : Bool}:
  +h = Nt.add.le(c, 1n, Nat.add(Gl, Y), Nat.add(e, g), h1, h2)
  +eY = Equal.trans(Nat, Nat.add(Y, Nat.add(e, g)), Nat.add(Nat.add(Y, e), g), Nat.add(e, Nat.add(Y, g)), Equal.sym(Nat, Nat.add(Nat.add(Y, e), g), Nat.add(Y, Nat.add(e, g)), Arr.C4.Nat.add_assoc(Y, e, g)),
    Equal.trans(Nat, Nat.add(Nat.add(Y, e), g), Nat.add(Nat.add(e, Y), g), Nat.add(e, Nat.add(Y, g)), Equal.cong(Nat, Nat, x => Nat.add(x, g), Nat.add(Y, e), Nat.add(e, Y), Arr.C4.Nat.add_comm(Y, e)), Arr.C4.Nat.add_assoc(e, Y, g)))
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(Gl, Y), Nat.add(e, g)), Nat.add(Gl, Nat.add(Y, Nat.add(e, g))), Nat.add(Gl, Nat.add(e, Nat.add(Y, g))), Arr.C4.Nat.add_assoc(Gl, Y, Nat.add(e, g)), Equal.cong(Nat, Nat, x => Nat.add(Gl, x), Nat.add(Y, Nat.add(e, g)), Nat.add(e, Nat.add(Y, g)), eY))
  +h3 = Nt.le.rwb(Nat.add(c, 1n), Nat.add(Nat.add(Gl, Y), Nat.add(e, g)), Nat.add(Gl, Nat.add(e, Nat.add(Y, g))), e1, h)
  +ec = Equal.trans(Nat, 1n+c, Nat.add(1n, c), Nat.add(c, 1n), {==}, Arr.C4.Nat.add_comm(1n, c))
  Nt.le.rw(1n+c, Nat.add(c, 1n), Nat.add(Gl, Nat.add(e, Nat.add(Y, g))), ec, h3)

# N <= S + (N - S)
def MX(N: Nat, S: Nat) -> {Nat.is_lt(N, 1n+Nat.add(S, Nat.sub(N, S))) == True{} : Bool}:
  match N S:
    case 0n S:
      {==}
    case 1n+(+n) 0n:
      Nt.lt.self(n)
    case 1n+(+n) 1n+(+s):
      MX(n, s)

# I + N <= (I + S) + (N - S): a slide by S keeps the input read so far
def GE(+I: Nat, +N: Nat, +S: Nat) -> {Nat.is_lt(Nat.add(I, N), 1n+Nat.add(Nat.add(I, S), Nat.sub(N, S))) == True{} : Bool}:
  Nt.le.rwb(Nat.add(I, N), Nat.add(I, Nat.add(S, Nat.sub(N, S))), Nat.add(Nat.add(I, S), Nat.sub(N, S)), Equal.sym(Nat, Nat.add(Nat.add(I, S), Nat.sub(N, S)), Nat.add(I, Nat.add(S, Nat.sub(N, S))), Arr.C4.Nat.add_assoc(I, S, Nat.sub(N, S))), Nt.add.le.r(I, N, Nat.add(S, Nat.sub(N, S)), MX(N, S)))

# the feed's progress from eof False
def PF.f(+b: U64.U64, +c: Nat, +out: List<&2, U32>, +I: Nat, +N: Nat, +G: List<&2, U32>, pt: PT(b, c, out, I, N, G, False{}), +S: Nat, +g: Nat, +eof2: Bool, +hg: {Bool.or(eof2, Nat.is_lt(0n, g)) == True{} : Bool})
    -> PT(b, 1n+c, out, Nat.add(I, S), Nat.add(Nat.sub(N, S), g), G, eof2):
  match pt:
    case (+hb, q1):
      match q1:
        case (+hGo, q2):
          match q2:
            case (+ho, +hc):
              +Y = Nat.add(Nat.add(I, S), Nat.sub(N, S))
              +hc1 = Nt.le.trans(c, Nat.add(Pk.lenn(G), Nat.add(I, N)), Nat.add(Pk.lenn(G), Y), hc, Nt.add.le.r(Pk.lenn(G), Nat.add(I, N), Y, GE(I, N, S)))
              +h = ARF(c, Pk.lenn(G), Y, pb(eof2), g, hc1, OG(eof2, g, hg))
              +e = Equal.cong(Nat, Nat, x => Nat.add(Pk.lenn(G), Nat.add(pb(eof2), x)), Nat.add(Y, g), Nat.add(Nat.add(I, S), Nat.add(Nat.sub(N, S), g)), Arr.C4.Nat.add_assoc(Nat.add(I, S), Nat.sub(N, S), g))
              (hb, (hGo, (ho, Nt.le.rwb(1n+c, Nat.add(Pk.lenn(G), Nat.add(pb(eof2), Nat.add(Y, g))), Nat.add(Pk.lenn(G), Nat.add(pb(eof2), Nat.add(Nat.add(I, S), Nat.add(Nat.sub(N, S), g)))), e, h))))

# Exported: the feed step (more input wanted: eof False): the window slid
# by S and filled with g bytes, g > 0 or eof2 (the input's end known)
def PF(+b: U64.U64, +c: Nat, +out: List<&2, U32>, +I: Nat, +N: Nat, +G: List<&2, U32>, eof: Bool, +hef: {eof == False{} : Bool}, pt: PT(b, c, out, I, N, G, eof), +S: Nat, +g: Nat, +eof2: Bool, +hg: {Bool.or(eof2, Nat.is_lt(0n, g)) == True{} : Bool})
    -> PT(b, 1n+c, out, Nat.add(I, S), Nat.add(Nat.sub(N, S), g), G, eof2):
  match eof:
    case True{}:
      Arr.C1.Bool.clash.tf(PT(b, 1n+c, out, Nat.add(I, S), Nat.add(Nat.sub(N, S), g), G, eof2), hef)
    case False{}:
      PF.f(b, c, out, I, N, G, pt, S, g, eof2, hg)

# the eof bit is at most 1
def PB1(eof: Bool) -> {Nat.is_lt(pb(eof), 1n+1n) == True{} : Bool}:
  match eof:
    case True{}:
      {==}
    case False{}:
      {==}

# Exported: the moves bound PT gives, the input and the history within z
# and out
def PB(+b: U64.U64, +c: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +I: Nat, +N: Nat, +G: List<&2, U32>, +eof: Bool, pt: PT(b, c, out, I, N, G, eof), +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool})
    -> {Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n)) == True{} : Bool}:
  match pt:
    case (+hb, q1):
      match q1:
        case (+hGo, q2):
          match q2:
            case (+ho, +hc):
              +hp = PB1(eof)
              +h1 = Nt.add.le(Pk.lenn(G), Nat.add(pb(eof), Nat.add(I, N)), Pk.lenn(out), Nat.add(1n, Pk.lenn(z)), hGo, Nt.add.le(pb(eof), Nat.add(I, N), 1n, Pk.lenn(z), hp, Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI)))
              +h2 = Nt.le.trans(c, Nat.add(Pk.lenn(G), Nat.add(pb(eof), Nat.add(I, N))), Nat.add(Pk.lenn(out), Nat.add(1n, Pk.lenn(z))), hc, h1)
              +e = Equal.trans(Nat, Nat.add(Pk.lenn(out), Nat.add(1n, Pk.lenn(z))), Nat.add(Nat.add(1n, Pk.lenn(z)), Pk.lenn(out)), Nat.add(1n, Nat.add(Pk.lenn(z), Pk.lenn(out))), Arr.C4.Nat.add_comm(Pk.lenn(out), Nat.add(1n, Pk.lenn(z))), Arr.C4.Nat.add_assoc(1n, Pk.lenn(z), Pk.lenn(out)))
              +h3 = Nt.le.rwb(c, Nat.add(Pk.lenn(out), Nat.add(1n, Pk.lenn(z))), Nat.add(1n, Nat.add(Pk.lenn(z), Pk.lenn(out))), e, h2)
              Equal.trans(Bool, Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n)), Nat.is_lt(c, Nat.add(2n, Nat.add(Pk.lenn(z), Pk.lenn(out)))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(c, y), Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n), Nat.add(2n, Nat.add(Pk.lenn(z), Pk.lenn(out))), Arr.C4.Nat.add_comm(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n)), h3)
