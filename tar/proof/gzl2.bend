# tar cz's create loop, part 2: the batches as functions of the batch
# count nb, from a batch's state (g the stream state, H the history before
# it, most recent first, dc its start: 0 for the first, 32768 after; k the
# batches before it). bsF is the payloads, gzt the turns, crcF and totF the
# CRC and size the trailer gets; gzok is the bundle: each batch's fill
# facts (pok, bf), with nothing asked past the last batch (Bool.or) and the
# last one reached within nb (gzok of 0 is False). The bundle's projections
# (bf.1 .. bf.14, ok.*) and what they give (st.*).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./fm.bend as M
import ./fs1.bend as F1
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./em.bend as EM
import ./gzm.bend as GZM
import ./gzb.bend as GB
import ./gzl1.bend as G1

# The batches
# -----------

def pick_bs(d: Bool, x: List<&1, List<&2, U32>>) -> List<&1, List<&2, U32>>:
  match d:
    case True{}:
      []
    case False{}:
      x

def pick_n(d: Bool, x: Nat) -> Nat:
  match d:
    case True{}:
      2n
    case False{}:
      x

def pick_u(d: Bool, x: U32, y: U32) -> U32:
  match d:
    case True{}:
      x
    case False{}:
      y

# the payloads
def bsF(nb: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> List<&1, List<&2, U32>>:
  match nb:
    case 0n:
      []
    case 1n+n:
      Con{G1.pb(g, dc, pay, W), pick_bs(M.pf.done(G1.fr(g, H, dc, pay, W)), bsF(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, pay, W))}

# the turns: each batch's fill requests, its parts' appends, and after the
# last the trailer's append and the stop
def gzt(nb: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +level: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> Nat:
  match nb:
    case 0n:
      0n
    case 1n+n:
      Nat.add(M.pf.k(G1.fr(g, H, dc, pay, W)), Nat.add(EM.pn(GB.bps(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), level, M.pf.done(G1.fr(g, H, dc, pay, W)))), pick_n(M.pf.done(G1.fr(g, H, dc, pay, W)), gzt(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, level, dep, pay, W))))

# the CRC after the last batch
def crcF(nb: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +crc: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> U32:
  match nb:
    case 0n:
      crc
    case 1n+n:
      pick_u(M.pf.done(G1.fr(g, H, dc, pay, W)), GB.bcv(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), crc), crcF(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, GB.bcv(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), crc), dep, pay, W))

# the size after the last batch
def totF(nb: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +total: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> U32:
  match nb:
    case 0n:
      total
    case 1n+n:
      pick_u(M.pf.done(G1.fr(g, H, dc, pay, W)), (total + (M.pf.pos(G1.fr(g, H, dc, pay, W)) - dc : U32) : U32), totF(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, (total + (M.pf.pos(G1.fr(g, H, dc, pay, W)) - dc : U32) : U32), pay, W))

# The bundle
# ----------

# a batch's facts (r its machine fill, b its payload, H the history
# before it, dc its start, k the batches before it, D the depth):
#  1. the position is the buffer's length
#  2. room past the buffer, at depth D
#  3. room past the buffer, at depth 23
#  4. the buffer's bytes are bytes
#  5. the buffer is not empty
#  6. the buffer is at most 2^24 bytes
#  7. dc is the window's length
#  8. the payload's R.len is its length
#  9. the window's R.len is its length
#  10. the history so far, this payload included, is below 2^31 bytes
#  11. the payload is at most 15237120 bytes
#  12. not the last: the buffer holds at least 32768 bytes
#  13. not the last: fewer than 2^13 batches before
#  14. the last: the stream is done
def bf(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat) -> Bool:
  Bool.and(Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D)), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23), Bool.and(T.bytes_ok(M.pf.acc(r)), Bool.and(Nat.is_lt(0n, Pk.lenn(M.pf.acc(r))), Bool.and(Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24), Bool.and(Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Bool.and(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))))))))))))))))

def bf.c1(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r))) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  F1.andl(C1, R2, h)

def bf.c2(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D)) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  F1.andl(C2, R3, h2)

def bf.c3(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  F1.andl(C3, R4, h3)

def bf.c4(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {T.bytes_ok(M.pf.acc(r)) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  F1.andl(C4, R5, h4)

def bf.c5(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_lt(0n, Pk.lenn(M.pf.acc(r))) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  F1.andl(C5, R6, h5)

def bf.c6(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  F1.andl(C6, R7, h6)

def bf.c7(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  +h7 = F1.andr(C6, R7, h6)
  F1.andl(C7, R8, h7)

def bf.c8(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  +h7 = F1.andr(C6, R7, h6)
  +h8 = F1.andr(C7, R8, h7)
  F1.andl(C8, R9, h8)

def bf.c9(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  +h7 = F1.andr(C6, R7, h6)
  +h8 = F1.andr(C7, R8, h7)
  +h9 = F1.andr(C8, R9, h8)
  F1.andl(C9, R10, h9)

def bf.c10(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  +h7 = F1.andr(C6, R7, h6)
  +h8 = F1.andr(C7, R8, h7)
  +h9 = F1.andr(C8, R9, h8)
  +h10 = F1.andr(C9, R10, h9)
  F1.andl(C10, R11, h10)

def bf.c11(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {R.batch_ok(b) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  +h7 = F1.andr(C6, R7, h6)
  +h8 = F1.andr(C7, R8, h7)
  +h9 = F1.andr(C8, R9, h8)
  +h10 = F1.andr(C9, R10, h9)
  +h11 = F1.andr(C10, R11, h10)
  F1.andl(C11, R12, h11)

def bf.c12(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  +h7 = F1.andr(C6, R7, h6)
  +h8 = F1.andr(C7, R8, h7)
  +h9 = F1.andr(C8, R9, h8)
  +h10 = F1.andr(C9, R10, h9)
  +h11 = F1.andr(C10, R11, h10)
  +h12 = F1.andr(C11, R12, h11)
  F1.andl(C12, R13, h12)

def bf.c13(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  +h7 = F1.andr(C6, R7, h6)
  +h8 = F1.andr(C7, R8, h7)
  +h9 = F1.andr(C8, R9, h8)
  +h10 = F1.andr(C9, R10, h9)
  +h11 = F1.andr(C10, R11, h10)
  +h12 = F1.andr(C11, R12, h11)
  +h13 = F1.andr(C12, R13, h12)
  F1.andl(C13, R14, h13)

def bf.c14(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +h: {bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}) -> {Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))) == True{} : Bool}:
  +C1 = Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r)))
  +C2 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D))
  +C3 = Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23)
  +C4 = T.bytes_ok(M.pf.acc(r))
  +C5 = Nat.is_lt(0n, Pk.lenn(M.pf.acc(r)))
  +C6 = Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24)
  +C7 = Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])))
  +C8 = Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b))
  +C9 = Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)))
  +C10 = Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29)
  +C11 = R.batch_ok(b)
  +C12 = Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)))
  +C13 = Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n)))
  +C14 = Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))
  +R14 = C14
  +R13 = Bool.and(C13, R14)
  +R12 = Bool.and(C12, R13)
  +R11 = Bool.and(C11, R12)
  +R10 = Bool.and(C10, R11)
  +R9 = Bool.and(C9, R10)
  +R8 = Bool.and(C8, R9)
  +R7 = Bool.and(C7, R8)
  +R6 = Bool.and(C6, R7)
  +R5 = Bool.and(C5, R6)
  +R4 = Bool.and(C4, R5)
  +R3 = Bool.and(C3, R4)
  +R2 = Bool.and(C2, R3)
  +R1 = Bool.and(C1, R2)
  +h2 = F1.andr(C1, R2, h)
  +h3 = F1.andr(C2, R3, h2)
  +h4 = F1.andr(C3, R4, h3)
  +h5 = F1.andr(C4, R5, h4)
  +h6 = F1.andr(C5, R6, h5)
  +h7 = F1.andr(C6, R7, h6)
  +h8 = F1.andr(C7, R8, h7)
  +h9 = F1.andr(C8, R9, h8)
  +h10 = F1.andr(C9, R10, h9)
  +h11 = F1.andr(C10, R11, h10)
  +h12 = F1.andr(C11, R12, h11)
  +h13 = F1.andr(C12, R13, h12)
  +h14 = F1.andr(C13, R14, h13)
  h14


# every batch's facts, up to the last, which comes within nb
def gzok(nb: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat) -> Bool:
  match nb:
    case 0n:
      False{}
    case 1n+n:
      Bool.and(Bool.and(M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + pay : U32), W, U32.to_nat(dep)), bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29)), Bool.or(M.pf.done(G1.fr(g, H, dc, pay, W)), gzok(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29)))

def ok.pk(+n: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat, +h: {gzok(1n+n, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + pay : U32), W, U32.to_nat(dep)) == True{} : Bool}:
  +r = G1.fr(g, H, dc, pay, W)
  +PK = M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + pay : U32), W, U32.to_nat(dep))
  +BF = bf(r, G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29)
  +NX = Bool.or(M.pf.done(r), gzok(n, M.pf.g(r), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29))
  F1.andl(PK, BF, F1.andl(Bool.and(PK, BF), NX, h))

def ok.bf(+n: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat, +h: {gzok(1n+n, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29) == True{} : Bool}:
  +r = G1.fr(g, H, dc, pay, W)
  +PK = M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + pay : U32), W, U32.to_nat(dep))
  +BF = bf(r, G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29)
  +NX = Bool.or(M.pf.done(r), gzok(n, M.pf.g(r), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29))
  F1.andr(PK, BF, F1.andl(Bool.and(PK, BF), NX, h))

def ok.nx(+n: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat, +h: {gzok(1n+n, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {Bool.or(M.pf.done(G1.fr(g, H, dc, pay, W)), gzok(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29)) == True{} : Bool}:
  +r = G1.fr(g, H, dc, pay, W)
  +PK = M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + pay : U32), W, U32.to_nat(dep))
  +BF = bf(r, G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29)
  +NX = Bool.or(M.pf.done(r), gzok(n, M.pf.g(r), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29))
  F1.andr(Bool.and(PK, BF), NX, h)

# not the last batch: the next ones' bundle
def ok.next(+n: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat, +ed: {M.pf.done(G1.fr(g, H, dc, pay, W)) == False{} : Bool}, +h: {gzok(1n+n, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {gzok(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29) == True{} : Bool}:
  PL.orf(M.pf.done(G1.fr(g, H, dc, pay, W)), gzok(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29), ed, ok.nx(n, g, H, dc, k, dep, pay, W, B23, P24, B29, h))

# What the facts give
# -------------------

def st.edc(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +pay: U32, +W: List<&2, Tar.Wf>, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +hb: {bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, D, B23, P24, B29) == True{} : Bool})
    -> {dc == R.len(R.carry(H)) : U32}:
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  G1.EDC(dc, R.carry(H), bf.c7(r, b, H, dc, k, D, B23, P24, B29, hb), bf.c9(r, b, H, dc, k, D, B23, P24, B29, hb))

def st.ep(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +pay: U32, +W: List<&2, Tar.Wf>, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +hb: {bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, D, B23, P24, B29) == True{} : Bool})
    -> {(M.pf.pos(G1.fr(g, H, dc, pay, W)) - dc : U32) == R.len(G1.pb(g, dc, pay, W)) : U32}:
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  G1.EP(M.pf.pos(r), dc, M.pf.acc(r), b, Lk.rev_onto(R.carry(H), []), G1.FA(g, H, dc, pay, W), bf.c1(r, b, H, dc, k, D, B23, P24, B29, hb), bf.c7(r, b, H, dc, k, D, B23, P24, B29, hb), bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb))

# the model's parts of the batch are the machine's
def st.mb(+fin: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +level: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat, 
    +h31: {Nat.is_lt(2n+U32.to_nat(dep), 31n) == True{} : Bool}, +hb: {bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29) == True{} : Bool}, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat})
    -> {D.parts_list(R.batch_parts(level, R.carry(H), G1.pb(g, dc, pay, W), fin), []) == GB.bps(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), level, fin) : List<&1, Words.Sink>}:
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +D = U32.to_nat(dep)
  G1.MB(level, H, b, fin, dep, M.pf.acc(r), M.pf.pos(r), dc, G1.FA(g, H, dc, pay, W), st.edc(g, H, dc, k, pay, W, D, B23, P24, B29, hb), st.ep(g, H, dc, k, pay, W, D, B23, P24, B29, hb), h31,
    G1.HL(R.carry(H), b, bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb), bf.c9(r, b, H, dc, k, D, B23, P24, B29, hb)),
    bf.c2(r, b, H, dc, k, D, B23, P24, B29, hb), T2.lt.sub2(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(23n), B23, e23, bf.c3(r, b, H, dc, k, D, B23, P24, B29, hb)), bf.c5(r, b, H, dc, k, D, B23, P24, B29, hb), T2.lt.sub2(Pk.lenn(M.pf.acc(r)), 1n+Arr.AR.P2(24n), P24, e24, bf.c6(r, b, H, dc, k, D, B23, P24, B29, hb)))

# the window the machine carries is the next history's
def st.win(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>)
    -> {Lk.rev_onto(R.carry(M.pf.acc(G1.fr(g, H, dc, pay, W))), []) == Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, pay, W), H)), []) : List<&2, U32>}:
  -L = List<&2, U32>
  +a = M.pf.acc(G1.fr(g, H, dc, pay, W))
  +b = G1.pb(g, dc, pay, W)
  +e1 = Equal.cong(L, L, z => R.carry(z), a, Lk.rev_onto(b, Lk.rev_onto(R.carry(H), [])), G1.FA(g, H, dc, pay, W))
  +e2 = GZM.CW(b, H)
  +e3 = Equal.cong(L, L, z => R.carry(z), Lk.rev_onto(b, H), R.push_bytes(b, H), Equal.sym(L, R.push_bytes(b, H), Lk.rev_onto(b, H), GZM.PB(b, H)))
  +ec = Equal.trans(L, R.carry(a), R.carry(Lk.rev_onto(b, Lk.rev_onto(R.carry(H), []))), R.carry(R.push_bytes(b, H)), e1, Equal.trans(L, R.carry(Lk.rev_onto(b, Lk.rev_onto(R.carry(H), []))), R.carry(Lk.rev_onto(b, H)), R.carry(R.push_bytes(b, H)), e2, e3))
  Equal.cong(L, L, z => Lk.rev_onto(z, []), R.carry(a), R.carry(R.push_bytes(b, H)), ec)

# not the last: the buffer holds a window
def st.h32(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +pay: U32, +W: List<&2, Tar.Wf>, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat, +hb: {bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, D, B23, P24, B29) == True{} : Bool}, +ed: {M.pf.done(G1.fr(g, H, dc, pay, W)) == False{} : Bool})
    -> {Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, pay, W))), 32768n) == False{} : Bool}:
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +x = Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n)
  G1.notf(x, PL.orf(M.pf.done(r), Bool.not(x), ed, bf.c12(r, b, H, dc, k, D, B23, P24, B29, hb)))
