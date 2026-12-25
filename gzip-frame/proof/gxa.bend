# gzip-frame soundness (PROOF-PLAN S6, xgs 9 task 2): a member's deflate
# data that starts at or past the input's end. At the input's end the
# header's fast path (hd_fits: eof) takes any header, even one whose fields
# run past the window (gx6's HFar, q >= n); its CRC16 may pass on the zero
# bytes the reader sees past the end, which puts the reader in the member's
# data (AMem, PHead) at byte q >= n. There the bit reader reads no byte of
# the window (bf_step's live test q < n fails), only zeros:
# - more than 8 bytes past n, avail's budget is 0 and the header slice asks
#   for input (PIn): damage at the input's end (rin);
# - else the budget is 64 and the zeros read as a stored block (BFINAL 0,
#   BTYPE 00) whose LEN 0 and NLEN 0 disagree: bad (PEnd, last False; LWH).
# Either way mem_new's status is RBadData (RUNB), so no drive from there
# ends done (QFAR). The arrays are only carried: any input window array A
# and any output window array OA (xgs 10: generalized from AZ(d, zw) and
# toArr(packr(e, os)) for the frame's far walk, gxb). Each lemma states the
# done point is False (xgs 12; it refuted "== True" before): the far walk
# then proves J.FAR's Bool.and(eof, Kx(..)) == False using each output
# array once, never computing the Bool.
import Base
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../crc32/crc32.bend as Crc32
import ../../u64/u64.bend as U64
import ./gx9.bend as Gx9
import ./gy7.bend as Gy7
import ./gso.bend as Go
import ./gsh.bend as Gh
import ./gch2.bend as H2
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr

# The status
# ----------

# the reader's status is damage
def bd(r: Rr.Rd) -> Bool:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case Rr.RBadData{}:
          True{}
        case _:
          False{}

# a run's end that mem_ph reads as damage
def phb(ph: W.Ph, last: Bool, eof: Bool) -> Bool:
  match ph:
    case W.PIn{q}:
      eof
    case W.PEnd{}:
      Bool.not(last)
    case W.PFull{q}:
      False{}
    case W.PHead{}:
      True{}
    case W.PHuf{hs}:
      True{}
    case W.PSto{left}:
      True{}

# Numbers
# -------

# x >= y as Nats: not x < y as U32s
def ULF(+x: U32, +y: U32, +X: Nat, +Y: Nat, +hx: {U32.to_nat(x) == X : Nat}, +hy: {U32.to_nat(y) == Y : Nat}, +h: {Nat.is_lt(X, Y) == False{} : Bool}) -> {U32.is_lt(x, y) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(x, y), Nat.is_lt(U32.to_nat(x), U32.to_nat(y)), False{}, Arr.AR.u32.lt(x, y),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(y)), Nat.is_lt(X, U32.to_nat(y)), False{}, Equal.cong(Nat, Bool, a => Nat.is_lt(a, U32.to_nat(y)), U32.to_nat(x), X, hx),
      Equal.trans(Bool, Nat.is_lt(X, U32.to_nat(y)), Nat.is_lt(X, Y), False{}, Equal.cong(Nat, Bool, b => Nat.is_lt(X, b), U32.to_nat(y), Y, hy), h)))

# N <= Q: N <= Q + i
def NLQ(+i: Nat, +Q: Nat, +N: Nat, +hQN: {Nat.is_lt(Q, N) == False{} : Bool}) -> {Nat.is_lt(Nat.add(i, Q), N) == False{} : Bool}:
  Nt.le.nlt(N, Nat.add(i, Q), Nt.le.trans(N, Q, Nat.add(i, Q), Nt.nlt.le(N, Q, hQN), Nt.le.addl(i, Q)))

# 4 + (N + 8) < N + 1536
def K12(N: Nat) -> {Nat.is_lt(4n+Nat.add(N, 8n), Nat.add(N, 1536n)) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n+(+M):
      K12(M)

# Q <= X: 4 + Q <= 4 + X
def LE4(+Q: Nat, +X: Nat, +h: {Nat.is_lt(Q, 1n+X) == True{} : Bool}) -> {Nat.is_lt(4n+Q, 1n+(4n+X)) == True{} : Bool}:
  h

# The stored block of zeros
# -------------------------

# from byte q >= n with an empty buffer, the header's 3 bits are zeros
# (BFINAL 0, BTYPE 00: stored), LEN and NLEN are zeros: NLEN is not ~LEN
def LWH(-A: Array<U32>, +q: U32, +n: U32, -OA: Array<U32>, +pos: U32,
    +h0: {U32.is_lt(q, n) == False{} : Bool}, +h1: {U32.is_lt((q + 1 : U32), n) == False{} : Bool}, +h2: {U32.is_lt(((q + 1 : U32) + 1 : U32), n) == False{} : Bool},
    +h3: {U32.is_lt((((q + 1 : U32) + 1 : U32) + 1 : U32), n) == False{} : Bool}, +h4: {U32.is_lt(((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n) == False{} : Bool})
    -> {W.wh_head(D.br_bits(3n, D.Br{A, q, n, 0, 0}), OA, pos) == W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos) : W.Wz}:
  %Equal.sym(Bool, U32.is_lt(q, n), False{}, h0) : {W.wh_head(D.br_take(3n, 3, D.bf_br(D.bf_loop(3n, D.bf_step(A, q, n, 0, 0, 25, _), 25))), OA, pos) == W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos) : W.Wz}
  %Equal.sym(Bool, U32.is_lt((q + 1 : U32), n), False{}, h1) : {W.wh_head(D.br_take(3n, 3, D.bf_br(D.bf_loop(2n, D.bf_step(A, (q + 1 : U32), n, 0, 8, 25, _), 25))), OA, pos) == W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos) : W.Wz}
  %Equal.sym(Bool, U32.is_lt(((q + 1 : U32) + 1 : U32), n), False{}, h2) : {W.wh_head(D.br_take(3n, 3, D.bf_br(D.bf_loop(1n, D.bf_step(A, ((q + 1 : U32) + 1 : U32), n, 0, 16, 25, _), 25))), OA, pos) == W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos) : W.Wz}
  %Equal.sym(Bool, U32.is_lt((((q + 1 : U32) + 1 : U32) + 1 : U32), n), False{}, h3) : {W.wh_head(D.br_take(3n, 3, D.bf_br(D.bf_loop(0n, D.bf_step(A, (((q + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 24, 25, _), 25))), OA, pos) == W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos) : W.Wz}
  %Equal.sym(Bool, U32.is_lt(((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n), False{}, h4) : {W.wh_left(D.br_take(16n, 16, D.bf_br(D.bf_loop(3n, D.bf_step(A, ((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 8, 16, _), 16))), OA, pos, 0, False{}) == W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos) : W.Wz}
  {==}

# ... from Nats: Q >= N, the budget's test (n + 8 < q) false, N + 1536 < 2^32
def LWQ(-A: Array<U32>, +q: U32, +n: U32, -OA: Array<U32>, +pos: U32, +Q: Nat, +N: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +hn: {U32.to_nat(n) == N : Nat},
    +hQN: {Nat.is_lt(Q, N) == False{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e8: {U32.is_lt((n + 8 : U32), q) == False{} : Bool})
    -> {W.wh_head(D.br_bits(3n, D.Br{A, q, n, 0, 0}), OA, pos) == W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos) : W.Wz}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +X = Nat.add(N, 8n)
  +b8 = Arr.BP.lt.trans(X, Nat.add(N, 1536n), U, Nt.lt.addl(N, 8n, 1536n, {==}), hNU)
  +t8 = Gh.UA(n, 8, N, 8n, hn, {==}, b8)
  +EQ8 = Equal.trans(Bool, U32.is_lt((n + 8 : U32), q), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(q)), Nat.is_lt(X, Q), Arr.AR.u32.lt((n + 8 : U32), q),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(q)), Nat.is_lt(X, U32.to_nat(q)), Nat.is_lt(X, Q),
      Equal.cong(Nat, Bool, a => Nat.is_lt(a, U32.to_nat(q)), U32.to_nat((n + 8 : U32)), X, t8), Equal.cong(Nat, Bool, b => Nat.is_lt(X, b), U32.to_nat(q), Q, hq)))
  +hQ8 = Equal.trans(Bool, Nat.is_lt(X, Q), U32.is_lt((n + 8 : U32), q), False{}, Equal.sym(Bool, U32.is_lt((n + 8 : U32), q), Nat.is_lt(X, Q), EQ8), e8)
  +b4 = Nt.le.lt(4n+Q, 4n+X, U, LE4(Q, X, Nt.nlt.le(Q, X, hQ8)), Arr.BP.lt.trans(4n+X, Nat.add(N, 1536n), U, K12(N), hNU))
  +b3 = Arr.BP.lt.trans(3n+Q, 4n+Q, U, Nt.lt.self(3n+Q), b4)
  +b2 = Arr.BP.lt.trans(2n+Q, 3n+Q, U, Nt.lt.self(2n+Q), b3)
  +b1 = Arr.BP.lt.trans(1n+Q, 2n+Q, U, Nt.lt.self(1n+Q), b2)
  +t1 = Nt.succ.gen(q, Q, hq, b1)
  +t2 = Nt.succ.gen((q + 1 : U32), 1n+Q, t1, b2)
  +t3 = Nt.succ.gen(((q + 1 : U32) + 1 : U32), 2n+Q, t2, b3)
  +t4 = Nt.succ.gen((((q + 1 : U32) + 1 : U32) + 1 : U32), 3n+Q, t3, b4)
  LWH(A, q, n, OA, pos, ULF(q, n, Q, N, hq, hn, hQN),
    ULF((q + 1 : U32), n, 1n+Q, N, t1, hn, NLQ(1n, Q, N, hQN)),
    ULF(((q + 1 : U32) + 1 : U32), n, 2n+Q, N, t2, hn, NLQ(2n, Q, N, hQN)),
    ULF((((q + 1 : U32) + 1 : U32) + 1 : U32), n, 3n+Q, N, t3, hn, NLQ(3n, Q, N, hQN)),
    ULF(((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 4n+Q, N, t4, hn, NLQ(4n, Q, N, hQN)))

# The run
# -------

# a stopping status st (the request asks no more): no drive from there ends
# done
def NBG(+F: Nat, +k: Nat, -R: Rr.Rd, -st: Rr.Rs, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32,
    +hgo: {Rr.go(k, R, lim) == R : Rr.Rd}, +hq: {Rr.gs_after(R, g) == Rr.GBad{st} : Rr.Gq}, +hd: {Gx9.dn(Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}) == False{} : Bool}) -> {Gx9.pt(F, R, k, g, ss, base, acc, z, lim) == False{} : Bool}:
  match F:
    case 0n:
      {==}
    case 1n+(+F1):
      +e1 = Equal.cong(Rr.Rd, Bool, x => Gx9.dn(Dr.drive(1n+F1, Dr.DQ{Rr.gs_after(x, g), ss, base, acc}, z, lim)), Rr.go(k, R, lim), R, hgo)
      +e2 = Equal.cong(Rr.Gq, Bool, q => Gx9.dn(Dr.drive(1n+F1, Dr.DQ{q, ss, base, acc}, z, lim)), Rr.gs_after(R, g), Rr.GBad{st}, hq)
      +e3 = Equal.cong(Dr.Dv, Bool, v => Gx9.dn(v), Dr.drive(F1, Dr.DEnd{acc, st}, z, lim), Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}, Gy7.DRE(F1, acc, st, z, lim))
      Equal.trans(Bool, Gx9.pt(1n+F1, R, k, g, ss, base, acc, z, lim), Gx9.dn(Dr.drive(1n+F1, Dr.DQ{Rr.gs_after(R, g), ss, base, acc}, z, lim)), False{}, e1,
        Equal.trans(Bool, Gx9.dn(Dr.drive(1n+F1, Dr.DQ{Rr.gs_after(R, g), ss, base, acc}, z, lim)), Gx9.dn(Dr.drive(1n+F1, Dr.DQ{Rr.GBad{st}, ss, base, acc}, z, lim)), False{}, e2,
          Equal.trans(Bool, Gx9.dn(Dr.drive(F1, Dr.DEnd{acc, st}, z, lim)), Gx9.dn(Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}), False{}, e3, hd)))

# Exported: damage (RBadData)
def NBD(+F: Nat, +k: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof: Bool, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32) -> {Gx9.pt(F, Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadData{}}, k, g, ss, base, acc, z, lim) == False{} : Bool}:
  NBG(F, k, Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadData{}}, Rr.RBadData{}, g, ss, base, acc, z, lim, Go.GO.Bd(k, zz, crc, cnt, total, from, at, eof, lim), {==}, {==})

# Exported: ISIZE wrong (RBadSize)
def NBS(+F: Nat, +k: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof: Bool, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32) -> {Gx9.pt(F, Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadSize{}}, k, g, ss, base, acc, z, lim) == False{} : Bool}:
  NBG(F, k, Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadSize{}}, Rr.RBadSize{}, g, ss, base, acc, z, lim, Go.GO.Bs(k, zz, crc, cnt, total, from, at, eof, lim), {==}, {==})

# Exported: the CRC32 wrong (RBadCrc)
def NBC(+F: Nat, +k: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof: Bool, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32) -> {Gx9.pt(F, Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadCrc{}}, k, g, ss, base, acc, z, lim) == False{} : Bool}:
  NBG(F, k, Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadCrc{}}, Rr.RBadCrc{}, g, ss, base, acc, z, lim, Go.GO.Bc(k, zz, crc, cnt, total, from, at, eof, lim), {==}, {==})

# Exported: mem_crc (whatever the CRC) then mem_ph on a damaged result: no
# drive from there ends done (the CRC's pair matched once: the arrays are
# used once)
def MCPN(+F: Nat, +k: Nat, r: Array<U32> & U32, -br: D.Br, ph: W.Ph, +pos: U32, last: Bool, +cnt: U32, +total: U32, eof: Bool, +seen: U32,
    +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32, +h: {phb(ph, last, eof) == True{} : Bool})
    -> {Gx9.pt(F, Rr.mem_crc(r, br, ph, pos, last, cnt, total, eof, seen), k, g, ss, base, acc, z, lim) == False{} : Bool}:
  match r:
    case (o, +c):
      match ph:
        case W.PIn{q}:
          match eof:
            case True{}:
              NBD(F, k, W.Wz{br, o, pos, W.PIn{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, g, ss, base, acc, z, lim)
            case False{}:
              Nt.clash.ft({Gx9.pt(F, Rr.mem_crc((o, c), br, W.PIn{q}, pos, last, cnt, total, False{}, seen), k, g, ss, base, acc, z, lim) == False{} : Bool}, h)
        case W.PEnd{}:
          match last:
            case True{}:
              Nt.clash.ft({Gx9.pt(F, Rr.mem_crc((o, c), br, W.PEnd{}, pos, True{}, cnt, total, eof, seen), k, g, ss, base, acc, z, lim) == False{} : Bool}, h)
            case False{}:
              NBD(F, k, W.Wz{br, o, pos, W.PEnd{}, True{}}, c, cnt, total, pos, Rr.AMem{seen}, eof, g, ss, base, acc, z, lim)
        case W.PFull{q}:
          Nt.clash.ft({Gx9.pt(F, Rr.mem_crc((o, c), br, W.PFull{q}, pos, last, cnt, total, eof, seen), k, g, ss, base, acc, z, lim) == False{} : Bool}, h)
        case W.PHead{}:
          NBD(F, k, W.Wz{br, o, pos, W.PEnd{}, True{}}, c, cnt, total, pos, Rr.AMem{seen}, eof, g, ss, base, acc, z, lim)
        case W.PHuf{hs}:
          NBD(F, k, W.Wz{br, o, pos, W.PEnd{}, True{}}, c, cnt, total, pos, Rr.AMem{seen}, eof, g, ss, base, acc, z, lim)
        case W.PSto{left}:
          NBD(F, k, W.Wz{br, o, pos, W.PEnd{}, True{}}, c, cnt, total, pos, Rr.AMem{seen}, eof, g, ss, base, acc, z, lim)

# a done point after the member's run (go fuel k, drive fuel G)
def AP(+G: Nat, +k: Nat, y: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32) -> Bool:
  Gx9.pt(G, Rr.mem_new(y, crc, cnt, total, from, True{}, seen), k, g, ss, base, acc, z, lim)

# after the first slice's budget test (c8: n + 8 < q, budget 0, or 64)
def RUNC(F1: Nat, -A: Array<U32>, +q: U32, +n: U32, OA: Array<U32>, +pos: U32, +lim: U32, +mb: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32,
    +Q: Nat, +N: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hQN: {Nat.is_lt(Q, N) == False{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, c8: Bool, +e8: {U32.is_lt((n + 8 : U32), q) == c8 : Bool},
    +G: Nat, +k: Nat, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>)
    -> {AP(G, k, W.run(F1, W.sl_head(U32.is_le(1, D.pick(c8, 0, (0 + 64 : U32))), D.Br{A, q, n, 0, 0}, OA, pos), lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim) == False{} : Bool}:
  match F1:
    case 0n:
      match c8:
        case True{}:
          MCPN(G, k, Crc32.fast(OA, from, (pos - from : U32), crc), D.Br{A, q, n, 0, 0}, W.PIn{W.PHead{}}, pos, False{}, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==})
        case False{}:
          Equal.trans(Bool, AP(G, k, W.run(0n, W.wh_head(D.br_bits(3n, D.Br{A, q, n, 0, 0}), OA, pos), lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), AP(G, k, W.run(0n, W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos), lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), False{},
            Equal.cong(W.Wz, Bool, x => AP(G, k, W.run(0n, x, lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), W.wh_head(D.br_bits(3n, D.Br{A, q, n, 0, 0}), OA, pos), W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos), LWQ(A, q, n, OA, pos, Q, N, hq, hn, hQN, hNU, e8)),
            MCPN(G, k, Crc32.fast(OA, from, (pos - from : U32), crc), D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, W.PEnd{}, pos, False{}, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==}))
    case 1n+(+F2):
      match c8:
        case True{}:
          MCPN(G, k, Crc32.fast(OA, from, (pos - from : U32), crc), D.Br{A, q, n, 0, 0}, W.PIn{W.PHead{}}, pos, False{}, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==})
        case False{}:
          Equal.trans(Bool, AP(G, k, W.run(1n+F2, W.wh_head(D.br_bits(3n, D.Br{A, q, n, 0, 0}), OA, pos), lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), AP(G, k, W.run(1n+F2, W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos), lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), False{},
            Equal.cong(W.Wz, Bool, x => AP(G, k, W.run(1n+F2, x, lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), W.wh_head(D.br_bits(3n, D.Br{A, q, n, 0, 0}), OA, pos), W.bad(D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, OA, pos), LWQ(A, q, n, OA, pos, Q, N, hq, hn, hQN, hNU, e8)),
            MCPN(G, k, Crc32.fast(OA, from, (pos - from : U32), crc), D.Br{A, (((((q + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32) + 1 : U32), n, 0, 0}, W.PEnd{}, pos, False{}, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==}))

# Exported: the member's run from byte q >= n (the input's end) with an
# empty buffer, any fuel, any floor: mem_new says damage, so no drive from
# its result ends done
def RUNB(F: Nat, -A: Array<U32>, +q: U32, +n: U32, OA: Array<U32>, +pos: U32, +lim: U32, +mb: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32,
    +Q: Nat, +N: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hQN: {Nat.is_lt(Q, N) == False{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +G: Nat, +k: Nat, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>)
    -> {AP(G, k, W.run(F, W.Wz{D.Br{A, q, n, 0, 0}, OA, pos, W.PHead{}, False{}}, lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim) == False{} : Bool}:
  match F:
    case 0n:
      MCPN(G, k, Crc32.fast(OA, from, (pos - from : U32), crc), D.Br{A, q, n, 0, 0}, W.PHead{}, pos, False{}, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==})
    case 1n+(+F1):
      +hlt = ULF(q, n, Q, N, hq, hn, hQN)
      Equal.trans(Bool, AP(G, k, W.run(F1, W.sl_head(U32.is_le(1, D.pick(U32.is_lt((n + 8 : U32), q), 0, (D.pick(U32.is_lt(q, n), (n - q : U32), 0) + 64 : U32))), D.Br{A, q, n, 0, 0}, OA, pos), lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim),
        AP(G, k, W.run(F1, W.sl_head(U32.is_le(1, D.pick(U32.is_lt((n + 8 : U32), q), 0, (D.pick(False{}, (n - q : U32), 0) + 64 : U32))), D.Br{A, q, n, 0, 0}, OA, pos), lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), False{},
        Equal.cong(Bool, Bool, b => AP(G, k, W.run(F1, W.sl_head(U32.is_le(1, D.pick(U32.is_lt((n + 8 : U32), q), 0, (D.pick(b, (n - q : U32), 0) + 64 : U32))), D.Br{A, q, n, 0, 0}, OA, pos), lim, True{}, mb), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), U32.is_lt(q, n), False{}, hlt),
        RUNC(F1, A, q, n, OA, pos, lim, mb, crc, cnt, total, from, seen, Q, N, hq, hn, hQN, hNU, U32.is_lt((n + 8 : U32), q), {==}, G, k, g, ss, base, acc, z))

# The drive
# ---------

# Exported: the reader in a member's data at byte q >= n (the input's end),
# an empty buffer, before its first block: no drive from there ends done
# (any drive and go fuel)
def QFAR(F: Nat, k: Nat, -A: Array<U32>, +q: U32, +n: U32, OA: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32,
    +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32,
    +Q: Nat, +N: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hQN: {Nat.is_lt(Q, N) == False{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Gx9.pt(F, Rr.Rd{W.Wz{D.Br{A, q, n, 0, 0}, OA, pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, True{}, Rr.RGo{}}, k, g, ss, base, acc, z, lim) == False{} : Bool}:
  match F:
    case 0n:
      {==}
    case 1n+(+F1):
      match k:
        case 0n:
          QFAR(F1, Nat.add(U32.to_nat(n), 8n), A, q, n, OA, pos, crc, cnt, total, from, seen, g, ss, base, acc, z, lim, Q, N, hq, hn, hQN, hNU)
        case 1n+(+k1):
          RUNB(Rr.fuel(n, lim), A, q, n, OA, pos, lim, Rr.mem_floor(from, seen), crc, cnt, total, from, seen, Q, N, hq, hn, hQN, hNU, 1n+F1, k1, g, ss, base, acc, z)
