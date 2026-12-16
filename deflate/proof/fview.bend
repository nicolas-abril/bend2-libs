# The fast loop's reader (fast.bend: the input's next word ip, the buffer
# hi:lo of bc bits) as a view of the input's bits, hblock's way: WF says it
# views V. TK takes bits off it, RF puts a word in, OUT gives a plain
# reader of the same view back (what fl_out returns), IN makes one of a
# plain reader (fl_in).
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./fbits.bend as Fb
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./outbuf.bend as Ob
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# The input's bits
# ----------------

# the bits of the bytes from P to E
def byt(+rs: List<&2, U32>, +E: Nat, +P: Nat) -> List<&2, Bool>:
  S.bbits(Rd.seg(Nat.sub(E, P), rs, P))

def BY8(+y: U32) -> {S.bitsn(8n, U32.and(y, 255)) == S.bitsn(8n, y) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(8n, U32.and(y, 255)), RB.zand(S.bitsn(8n, y), S.bitsn(8n, 255)), S.bitsn(8n, y), RB.bits.and(8n, y, 255), RB.zand.ones1(S.bitsn(8n, y)))

# byte i of word Q
def SW0(+d: Nat, +rs: List<&2, U32>, +Q: Nat, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bitsn(8n, Pk.Sp(rs, 0n+Ob.dd(Q))) == S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)) : List<&2, Bool>}:
  +rd = Pk.Read(d, rs, 0n+Ob.dd(Q), Nt.lt.rw(Pk.q4(0n+Ob.dd(Q)), Q, Arr.AR.P2(d), Pk.q4.c0(Q), hQ), hl)
  Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.Sp(rs, 0n+Ob.dd(Q))), S.bitsn(8n, Pk.M.byte(d, Pk.packr(d, rs), 0n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), Pk.Sp(rs, 0n+Ob.dd(Q)), Pk.M.byte(d, Pk.packr(d, rs), 0n+Ob.dd(Q)), Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, rs), 0n+Ob.dd(Q)), Pk.Sp(rs, 0n+Ob.dd(Q)), rd)), Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.M.byte(d, Pk.packr(d, rs), 0n+Ob.dd(Q))), S.bitsn(8n, U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), 255)), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), Pk.M.byte(d, Pk.packr(d, rs), 0n+Ob.dd(Q)), U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), 255), Ob.mb.eq(d, Pk.packr(d, rs), 0n+Ob.dd(Q), Q, 0n, Pk.q4.c0(Q), Pk.r4.c0(Q))), BY8(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))))

def SW1(+d: Nat, +rs: List<&2, U32>, +Q: Nat, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))) == S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)) : List<&2, Bool>}:
  +rd = Pk.Read(d, rs, 1n+Ob.dd(Q), Nt.lt.rw(Pk.q4(1n+Ob.dd(Q)), Q, Arr.AR.P2(d), Pk.q4.c1(Q), hQ), hl)
  Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))), S.bitsn(8n, Pk.M.byte(d, Pk.packr(d, rs), 1n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), Pk.Sp(rs, 1n+Ob.dd(Q)), Pk.M.byte(d, Pk.packr(d, rs), 1n+Ob.dd(Q)), Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, rs), 1n+Ob.dd(Q)), Pk.Sp(rs, 1n+Ob.dd(Q)), rd)), Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.M.byte(d, Pk.packr(d, rs), 1n+Ob.dd(Q))), S.bitsn(8n, U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), 255)), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), Pk.M.byte(d, Pk.packr(d, rs), 1n+Ob.dd(Q)), U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), 255), Ob.mb.eq(d, Pk.packr(d, rs), 1n+Ob.dd(Q), Q, 1n, Pk.q4.c1(Q), Pk.r4.c1(Q))), BY8(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))))

def SW2(+d: Nat, +rs: List<&2, U32>, +Q: Nat, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))) == S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)) : List<&2, Bool>}:
  +rd = Pk.Read(d, rs, 2n+Ob.dd(Q), Nt.lt.rw(Pk.q4(2n+Ob.dd(Q)), Q, Arr.AR.P2(d), Pk.q4.c2(Q), hQ), hl)
  Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.bitsn(8n, Pk.M.byte(d, Pk.packr(d, rs), 2n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), Pk.Sp(rs, 2n+Ob.dd(Q)), Pk.M.byte(d, Pk.packr(d, rs), 2n+Ob.dd(Q)), Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, rs), 2n+Ob.dd(Q)), Pk.Sp(rs, 2n+Ob.dd(Q)), rd)), Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.M.byte(d, Pk.packr(d, rs), 2n+Ob.dd(Q))), S.bitsn(8n, U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), 255)), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), Pk.M.byte(d, Pk.packr(d, rs), 2n+Ob.dd(Q)), U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), 255), Ob.mb.eq(d, Pk.packr(d, rs), 2n+Ob.dd(Q), Q, 2n, Pk.q4.c2(Q), Pk.r4.c2(Q))), BY8(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))))

def SW3(+d: Nat, +rs: List<&2, U32>, +Q: Nat, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))) == S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)) : List<&2, Bool>}:
  +rd = Pk.Read(d, rs, 3n+Ob.dd(Q), Nt.lt.rw(Pk.q4(3n+Ob.dd(Q)), Q, Arr.AR.P2(d), Pk.q4.c3(Q), hQ), hl)
  Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), S.bitsn(8n, Pk.M.byte(d, Pk.packr(d, rs), 3n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), Pk.Sp(rs, 3n+Ob.dd(Q)), Pk.M.byte(d, Pk.packr(d, rs), 3n+Ob.dd(Q)), Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, rs), 3n+Ob.dd(Q)), Pk.Sp(rs, 3n+Ob.dd(Q)), rd)), Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.M.byte(d, Pk.packr(d, rs), 3n+Ob.dd(Q))), S.bitsn(8n, U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), 255)), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), Pk.M.byte(d, Pk.packr(d, rs), 3n+Ob.dd(Q)), U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), 255), Ob.mb.eq(d, Pk.packr(d, rs), 3n+Ob.dd(Q), Q, 3n, Pk.q4.c3(Q), Pk.r4.c3(Q))), BY8(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))))

# bytes 0..3 of word Q are its bits from 0 on
def WB0(+d: Nat, +rs: List<&2, U32>, +Q: Nat, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bbits(Rd.seg(4n, rs, 0n+Ob.dd(Q))) == S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Pk.Sp(rs, 0n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.app(S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.bitsn(8n, Pk.Sp(rs, 0n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), SW0(d, rs, Q, hQ, hl)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(y, S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), SW1(d, rs, Q, hQ, hl)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(y, S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), SW2(d, rs, Q, hQ, hl)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])))), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), [])))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(y, [])))), S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), SW3(d, rs, Q, hQ, hl)), {==}))))

# bytes 1..3 of word Q are its bits from 8 on
def WB1(+d: Nat, +rs: List<&2, U32>, +Q: Nat, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bbits(Rd.seg(3n, rs, 1n+Ob.dd(Q))) == S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), []))), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), []))), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), []))), S.bitsn(8n, Pk.Sp(rs, 1n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), SW1(d, rs, Q, hQ, hl)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), []))), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), []))), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(y, S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), []))), S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), SW2(d, rs, Q, hQ, hl)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), []))), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), []))), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(y, []))), S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), SW3(d, rs, Q, hQ, hl)), {==})))

# bytes 2..3 of word Q are its bits from 16 on
def WB2(+d: Nat, +rs: List<&2, U32>, +Q: Nat, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bbits(Rd.seg(2n, rs, 2n+Ob.dd(Q))) == S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])), S.bitsn(8n, Pk.Sp(rs, 2n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), SW2(d, rs, Q, hQ, hl)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), [])), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), [])), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(y, [])), S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), SW3(d, rs, Q, hQ, hl)), {==}))

# bytes 3..3 of word Q are its bits from 24 on
def WB3(+d: Nat, +rs: List<&2, U32>, +Q: Nat, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bbits(Rd.seg(1n, rs, 3n+Ob.dd(Q))) == S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), []), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), []), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, []), S.bitsn(8n, Pk.Sp(rs, 3n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), SW3(d, rs, Q, hQ, hl)), {==})

def byt.s(+rs: List<&2, U32>, +E: Nat, +P: Nat, +h: {Nat.is_lt(P, E) == True{} : Bool}) -> {byt(rs, E, P) == S.app(S.bitsn(8n, Pk.Sp(rs, P)), byt(rs, E, 1n+P)) : List<&2, Bool>}:
  Equal.cong(Nat, List<&2, Bool>, m => S.bbits(Rd.seg(m, rs, P)), Nat.sub(E, P), 1n+Nat.sub(E, 1n+P), Rd.sub.s(E, P, h))

# K bytes, then the rest
def byt.k(+K: Nat, +rs: List<&2, U32>, +E: Nat, +P: Nat, +h: {Nat.is_lt(Nat.add(K, P), 1n+E) == True{} : Bool}) -> {byt(rs, E, P) == S.app(S.bbits(Rd.seg(K, rs, P)), byt(rs, E, Nat.add(K, P))) : List<&2, Bool>}:
  match K:
    case 0n:
      {==}
    case 1n+(+k):
      +hP = Nt.lt.k(k, P, E, h)
      +h2 = Nt.lt.rw(Nat.add(k, 1n+P), 1n+Nat.add(k, P), 1n+E, Arr.C4.Nat.add_succ(k, P), h)
      Equal.trans(List<&2, Bool>, byt(rs, E, P), S.app(S.bitsn(8n, Pk.Sp(rs, P)), byt(rs, E, 1n+P)), S.app(S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.bbits(Rd.seg(k, rs, 1n+P))), byt(rs, E, 1n+Nat.add(k, P))), byt.s(rs, E, P, hP), Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Pk.Sp(rs, P)), byt(rs, E, 1n+P)), S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.app(S.bbits(Rd.seg(k, rs, 1n+P)), byt(rs, E, Nat.add(k, 1n+P)))), S.app(S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.bbits(Rd.seg(k, rs, 1n+P))), byt(rs, E, 1n+Nat.add(k, P))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, Pk.Sp(rs, P)), y), byt(rs, E, 1n+P), S.app(S.bbits(Rd.seg(k, rs, 1n+P)), byt(rs, E, Nat.add(k, 1n+P))), byt.k(k, rs, E, 1n+P, h2)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.app(S.bbits(Rd.seg(k, rs, 1n+P)), byt(rs, E, Nat.add(k, 1n+P)))), S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.app(S.bbits(Rd.seg(k, rs, 1n+P)), byt(rs, E, 1n+Nat.add(k, P)))), S.app(S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.bbits(Rd.seg(k, rs, 1n+P))), byt(rs, E, 1n+Nat.add(k, P))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.app(S.bbits(Rd.seg(k, rs, 1n+P)), y)), byt(rs, E, Nat.add(k, 1n+P)), byt(rs, E, 1n+Nat.add(k, P)), Equal.cong(Nat, List<&2, Bool>, y => byt(rs, E, y), Nat.add(k, 1n+P), 1n+Nat.add(k, P), Arr.C4.Nat.add_succ(k, P))), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.bbits(Rd.seg(k, rs, 1n+P))), byt(rs, E, 1n+Nat.add(k, P))), S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.app(S.bbits(Rd.seg(k, rs, 1n+P)), byt(rs, E, 1n+Nat.add(k, P)))), RB.app.assoc(S.bitsn(8n, Pk.Sp(rs, P)), S.bbits(Rd.seg(k, rs, 1n+P)), byt(rs, E, 1n+Nat.add(k, P)))))))

def seg.len(+K: Nat, +rs: List<&2, U32>, +P: Nat) -> {S.blen(S.bbits(Rd.seg(K, rs, P))) == Rd.e8(K) : Nat}:
  match K:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.trans(Nat, S.blen(S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.bbits(Rd.seg(k, rs, 1n+P)))), 8n+S.blen(S.bbits(Rd.seg(k, rs, 1n+P))), Rd.e8(1n+k), {==}, Equal.trans(Nat, 8n+S.blen(S.bbits(Rd.seg(k, rs, 1n+P))), 8n+Rd.e8(k), Rd.e8(1n+k), Equal.cong(Nat, Nat, y => 8n+y, S.blen(S.bbits(Rd.seg(k, rs, 1n+P))), Rd.e8(k), seg.len(k, rs, 1n+P)), {==}))

# The view
# --------

# the witness of a view: I the next word, B the bits X in the buffer (z
# zeros above them); A and the bytes from P0 to word I's are the same bits
type Wn is Data:
  Wn{I: Nat, B: Nat, z: Nat, P0: Nat, j: Nat, X: List<&2, Bool>, A: List<&2, Bool>}

def WP(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +V: List<&2, Bool>, +w: Wn) -> Data:
  match w:
    case Wn{+I, +B, +z, +P0, +j, +X, +A}:
      Sigma<&2, &2, {U32.to_nat(ip) == I : Nat}, _ => Sigma<&2, &2, {U32.to_nat(bc) == B : Nat}, _ => Sigma<&2, &2, {Nat.add(B, z) == 64n : Nat}, _ => Sigma<&2, &2, {S.blen(X) == B : Nat}, _ => Sigma<&2, &2, {Fb.B64(lo, hi) == S.app(X, S.zeros(z)) : List<&2, Bool>}, _ => Sigma<&2, &2, {S.app(X, byt(rs, E, Ob.dd(I))) == V : List<&2, Bool>}, _ => Sigma<&2, &2, {S.app(A, byt(rs, E, P0)) == V : List<&2, Bool>}, _ => Sigma<&2, &2, {Nat.add(j, P0) == Ob.dd(I) : Nat}, _ => Sigma<&2, &2, {Nat.add(S.blen(A), Rd.e8(j)) == B : Nat}, _ => {Nat.is_lt(S.blen(A), 32n) == True{} : Bool}>>>>>>>>>

# Exported: the loop's reader views V
def WF(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +V: List<&2, Bool>) -> Data:
  Sigma<&2, &2, Wn, w => WP(rs, E, ip, lo, hi, bc, V, w)>

# Room
# ----

def e8.ge(+x: Nat, +h: {Nat.is_lt(Rd.e8(x), 64n) == False{} : Bool}) -> {Nat.is_lt(x, 8n) == False{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 8n) == False{} : Bool}, h)
    case 1n+(+x1):
      match x1:
        case 0n:
          Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 8n) == False{} : Bool}, h)
        case 1n+(+x2):
          match x2:
            case 0n:
              Arr.C1.Bool.clash.tf({Nat.is_lt(2n, 8n) == False{} : Bool}, h)
            case 1n+(+x3):
              match x3:
                case 0n:
                  Arr.C1.Bool.clash.tf({Nat.is_lt(3n, 8n) == False{} : Bool}, h)
                case 1n+(+x4):
                  match x4:
                    case 0n:
                      Arr.C1.Bool.clash.tf({Nat.is_lt(4n, 8n) == False{} : Bool}, h)
                    case 1n+(+x5):
                      match x5:
                        case 0n:
                          Arr.C1.Bool.clash.tf({Nat.is_lt(5n, 8n) == False{} : Bool}, h)
                        case 1n+(+x6):
                          match x6:
                            case 0n:
                              Arr.C1.Bool.clash.tf({Nat.is_lt(6n, 8n) == False{} : Bool}, h)
                            case 1n+(+x7):
                              match x7:
                                case 0n:
                                  Arr.C1.Bool.clash.tf({Nat.is_lt(7n, 8n) == False{} : Bool}, h)
                                case 1n+(+x8):
                                  Nt.lt0(x8)

def sub.ge(+E: Nat, +P: Nat, +h: {Nat.is_lt(Nat.sub(E, P), 8n) == False{} : Bool}) -> {Nat.is_lt(8n+P, 1n+E) == True{} : Bool}:
  match E P:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(8n, 1n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(9n+q, 1n) == True{} : Bool}, h)
    case 1n+(+e) 0n:
      Nt.ge.lt(1n+e, 8n, h)
    case 1n+(+e) 1n+(+q):
      sub.ge(e, q, h)

def ge.part(c: Bool, +B: Nat, +y: Nat, +hB: {Nat.is_lt(B, 65n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(B, y), 128n) == False{} : Bool}, +hc: {Nat.is_lt(y, 64n) == c : Bool}) -> {Nat.is_lt(y, 64n) == False{} : Bool}:
  match c:
    case False{}:
      hc
    case True{}:
      +e = Nt.lt.add2(y, 64n, B, 64n, hc, hB)
      +e2 = Nt.lt.rw(Nat.add(B, y), Nat.add(y, B), 128n, Nt.add.comm(B, y), e)
      Arr.C1.Bool.clash.tf({Nat.is_lt(y, 64n) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(Nat.add(B, y), 128n), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(B, y), 128n), True{}, e2), h))

# 128 bits of view: 8 bytes past the buffer are the input's
def ROOM(+rs: List<&2, U32>, +E: Nat, +P: Nat, +B: Nat, +X: List<&2, Bool>, +V: List<&2, Bool>, +hX: {S.blen(X) == B : Nat}, +hB: {Nat.is_lt(B, 65n) == True{} : Bool}, +hV: {S.app(X, byt(rs, E, P)) == V : List<&2, Bool>}, +h: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}) -> {Nat.is_lt(8n+P, 1n+E) == True{} : Bool}:
  +eL = Equal.trans(Nat, S.blen(V), S.blen(S.app(X, byt(rs, E, P))), Nat.add(B, Rd.e8(Nat.sub(E, P))), Equal.cong(List<&2, Bool>, Nat, y => S.blen(y), V, S.app(X, byt(rs, E, P)), Equal.sym(List<&2, Bool>, S.app(X, byt(rs, E, P)), V, hV)), Equal.trans(Nat, S.blen(S.app(X, byt(rs, E, P))), Nat.add(S.blen(X), S.blen(byt(rs, E, P))), Nat.add(B, Rd.e8(Nat.sub(E, P))), RB.app.len(X, byt(rs, E, P)), Equal.trans(Nat, Nat.add(S.blen(X), S.blen(byt(rs, E, P))), Nat.add(B, S.blen(byt(rs, E, P))), Nat.add(B, Rd.e8(Nat.sub(E, P))), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(byt(rs, E, P))), S.blen(X), B, hX), Equal.cong(Nat, Nat, y => Nat.add(B, y), S.blen(byt(rs, E, P)), Rd.e8(Nat.sub(E, P)), seg.len(Nat.sub(E, P), rs, P)))))
  +y = Rd.e8(Nat.sub(E, P))
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(B, y), 128n), Nat.is_lt(S.blen(V), 128n), False{}, Equal.cong(Nat, Bool, q => Nat.is_lt(q, 128n), Nat.add(B, y), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.add(B, y), eL)), h)
  sub.ge(E, P, e8.ge(Nat.sub(E, P), ge.part(Nat.is_lt(y, 64n), B, y, hB, h2, {==})))

# Taking bits
# -----------

def PX.up(+b: Bool, +bs: List<&2, Bool>, +x: Bool, +xs: List<&2, Bool>, +Y: List<&2, Bool>, +V: List<&2, Bool>, +hh: {x == b : Bool}, r: Sigma<&2, &2, List<&2, Bool>, X2 => Sigma<&2, &2, {xs == S.app(bs, X2) : List<&2, Bool>}, _ => {S.app(X2, Y) == V : List<&2, Bool>}>>) -> Sigma<&2, &2, List<&2, Bool>, X2 => Sigma<&2, &2, {Con{x, xs} == S.app(Con{b, bs}, X2) : List<&2, Bool>}, _ => {S.app(X2, Y) == V : List<&2, Bool>}>>:
  match r:
    case (+X2, +q):
      match q:
        case (+e1, +e2):
          (X2, (Equal.trans(List<&2, Bool>, Con{x, xs}, Con{b, xs}, Con{b, S.app(bs, X2)}, Equal.cong(Bool, List<&2, Bool>, y => Con{y, xs}, x, b, hh), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => Con{b, y}, xs, S.app(bs, X2), e1)), e2))

# X starts with a when X ++ Y is a ++ V and X is no shorter
def PX(+a: List<&2, Bool>, +X: List<&2, Bool>, +Y: List<&2, Bool>, +V: List<&2, Bool>, +hl: {Nat.is_lt(S.blen(X), S.blen(a)) == False{} : Bool}, +h: {S.app(X, Y) == S.app(a, V) : List<&2, Bool>}) -> Sigma<&2, &2, List<&2, Bool>, X2 => Sigma<&2, &2, {X == S.app(a, X2) : List<&2, Bool>}, _ => {S.app(X2, Y) == V : List<&2, Bool>}>>:
  match a X:
    case Nil{} Nil{}:
      ([], ({==}, h))
    case Nil{} Con{+x, +xs}:
      (Con{x, xs}, ({==}, h))
    case Con{+b, +bs} Nil{}:
      Arr.C1.Bool.clash.tf(Sigma<&2, &2, List<&2, Bool>, X2 => Sigma<&2, &2, {[] == S.app(Con{b, bs}, X2) : List<&2, Bool>}, _ => {S.app(X2, Y) == V : List<&2, Bool>}>>, hl)
    case Con{+b, +bs} Con{+x, +xs}:
      PX.up(b, bs, x, xs, Y, V, Equal.cong(List<&2, Bool>, Bool, y => RB.hd(y), S.app(Con{x, xs}, Y), S.app(Con{b, bs}, V), h), PX(bs, xs, Y, V, hl, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => RB.tl(y), S.app(Con{x, xs}, Y), S.app(Con{b, bs}, V), h)))

# what is left of A ++ the bytes from P0 when l bits are gone: A2 ++ those
# from P2, and the count
def CR(+rs: List<&2, U32>, +E: Nat, +V: List<&2, Bool>, +Dd: Nat, +S0: Nat, +l: Nat, +A2: List<&2, Bool>, +j2: Nat, +P2: Nat) -> Data:
  Sigma<&2, &2, {S.app(A2, byt(rs, E, P2)) == V : List<&2, Bool>}, _ => Sigma<&2, &2, {Nat.add(j2, P2) == Dd : Nat}, _ => Sigma<&2, &2, {Nat.add(l, Nat.add(S.blen(A2), Rd.e8(j2))) == S0 : Nat}, _ => {Nat.is_lt(S.blen(A2), 32n) == True{} : Bool}>>>

def CS(+rs: List<&2, U32>, +E: Nat, +V: List<&2, Bool>, +Dd: Nat, +S0: Nat, +l: Nat) -> Data:
  Sigma<&2, &2, List<&2, Bool>, A2 => Sigma<&2, &2, Nat, j2 => Sigma<&2, &2, Nat, P2 => CR(rs, E, V, Dd, S0, l, A2, j2, P2)>>>

def CS.up(+rs: List<&2, U32>, +E: Nat, +V: List<&2, Bool>, +Dd: Nat, +S0: Nat, +l: Nat, c: CS(rs, E, V, Dd, S0, l)) -> CS(rs, E, V, Dd, 1n+S0, 1n+l):
  match c:
    case (+A2, +c2):
      match c2:
        case (+j2, +c3):
          match c3:
            case (+P2, +c4):
              match c4:
                case (+h1, +r4):
                  match r4:
                    case (+h2, +r3):
                      match r3:
                        case (+h3, +h4):
                          (A2, (j2, (P2, (h1, (h2, (Equal.cong(Nat, Nat, y => 1n+y, Nat.add(l, Nat.add(S.blen(A2), Rd.e8(j2))), S0, h3), h4))))))

def CONS(+rs: List<&2, U32>, +E: Nat, +a: List<&2, Bool>, +A: List<&2, Bool>, +j: Nat, +P0: Nat, +V: List<&2, Bool>, +Dd: Nat, +hd: {Nat.add(j, P0) == Dd : Nat}, +hE: {Nat.is_lt(Dd, 1n+E) == True{} : Bool}, +h: {S.app(A, byt(rs, E, P0)) == S.app(a, V) : List<&2, Bool>}, +hl: {Nat.is_lt(Nat.add(S.blen(A), Rd.e8(j)), S.blen(a)) == False{} : Bool}, +h32: {Nat.is_lt(S.blen(A), 32n) == True{} : Bool}) -> CS(rs, E, V, Dd, Nat.add(S.blen(A), Rd.e8(j)), S.blen(a)):
  match a:
    case Nil{}:
      (A, (j, (P0, (h, (hd, ({==}, h32))))))
    case Con{+b, +bs}:
      match A:
        case Con{+x, +xs}:
          CS.up(rs, E, V, Dd, Nat.add(S.blen(xs), Rd.e8(j)), S.blen(bs), CONS(rs, E, bs, xs, j, P0, V, Dd, hd, hE, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => RB.tl(y), S.app(Con{x, xs}, byt(rs, E, P0)), S.app(Con{b, bs}, V), h), hl, Pk.lt.pred(S.blen(xs), 32n, h32)))
        case Nil{}:
          match j:
            case 0n:
              Arr.C1.Bool.clash.tf(CS(rs, E, V, Dd, 0n, 1n+S.blen(bs)), hl)
            case 1n+(+i):
              +v = Pk.Sp(rs, P0)
              +x7 = S.bitsn(7n, U32.shrn(v, 1n))
              +hP = Nt.lt.k(i, P0, E, Nt.le.rwb(1n+Nat.add(i, P0), E, E, {==}, Equal.trans(Bool, Nat.is_lt(1n+Nat.add(i, P0), 1n+E), Nat.is_lt(Dd, 1n+E), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+E), 1n+Nat.add(i, P0), Dd, hd), hE)))
              +h2 = Equal.trans(List<&2, Bool>, S.app(x7, byt(rs, E, 1n+P0)), RB.tl(byt(rs, E, P0)), S.app(bs, V), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => RB.tl(y), S.app(S.bitsn(8n, v), byt(rs, E, 1n+P0)), byt(rs, E, P0), Equal.sym(List<&2, Bool>, byt(rs, E, P0), S.app(S.bitsn(8n, v), byt(rs, E, 1n+P0)), byt.s(rs, E, P0, hP))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => RB.tl(y), byt(rs, E, P0), S.app(Con{b, bs}, V), h))
              CS.up(rs, E, V, Dd, 7n+Rd.e8(i), S.blen(bs), CONS(rs, E, bs, x7, i, 1n+P0, V, Dd, Equal.trans(Nat, Nat.add(i, 1n+P0), 1n+Nat.add(i, P0), Dd, Arr.C4.Nat.add_succ(i, P0), hd), hE, h2, hl, {==}))

# The steps
# ---------

def aas(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, y => 1n+y, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), aas(p, b, c))

# b is a - T when T + b is a
def sub.of(+T: Nat, +b: Nat, +a: Nat, +h: {Nat.add(T, b) == a : Nat}) -> {b == Nat.sub(a, T) : Nat}:
  Equal.trans(Nat, b, Nat.sub(Nat.add(T, b), T), Nat.sub(a, T), Equal.sym(Nat, Nat.sub(Nat.add(T, b), T), b, Fb.sub.add(T, b)), Equal.cong(Nat, Nat, y => Nat.sub(y, T), Nat.add(T, b), a, h))

def TK.b(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +t: U32, +T: Nat, +m: Nat, +ht: {U32.to_nat(t) == T : Nat}, +e: {Nat.add(T, m) == 31n : Nat}, +a: List<&2, Bool>, +V: List<&2, Bool>, +ha: {S.blen(a) == T : Nat}, +I: Nat, +B: Nat, +z: Nat, +P0: Nat, +j: Nat, +X: List<&2, Bool>, +A: List<&2, Bool>, +hI: {U32.to_nat(ip) == I : Nat}, +hB: {U32.to_nat(bc) == B : Nat}, +hz: {Nat.add(B, z) == 64n : Nat}, +hX: {S.blen(X) == B : Nat}, +h64: {Fb.B64(lo, hi) == S.app(X, S.zeros(z)) : List<&2, Bool>}, +hV: {S.app(X, byt(rs, E, Ob.dd(I))) == S.app(a, V) : List<&2, Bool>}, +hA: {S.app(A, byt(rs, E, P0)) == S.app(a, V) : List<&2, Bool>}, +hj: {Nat.add(j, P0) == Ob.dd(I) : Nat}, +hl: {Nat.add(S.blen(A), Rd.e8(j)) == B : Nat}, +h32: {Nat.is_lt(S.blen(A), 32n) == True{} : Bool}, +hTB: {Nat.is_lt(B, T) == False{} : Bool}, +X2: List<&2, Bool>, +eX: {X == S.app(a, X2) : List<&2, Bool>}, +eV: {S.app(X2, byt(rs, E, Ob.dd(I))) == V : List<&2, Bool>}, +A2: List<&2, Bool>, +j2: Nat, +P2: Nat, +k1: {S.app(A2, byt(rs, E, P2)) == V : List<&2, Bool>}, +k2: {Nat.add(j2, P2) == Ob.dd(I) : Nat}, +k3: {Nat.add(S.blen(a), Nat.add(S.blen(A2), Rd.e8(j2))) == Nat.add(S.blen(A), Rd.e8(j)) : Nat}, +k4: {Nat.is_lt(S.blen(A2), 32n) == True{} : Bool}) -> WF(rs, E, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), (bc - t : U32), V):
  +q1 = Equal.trans(Nat, U32.to_nat((bc - t : U32)), Nat.sub(U32.to_nat(bc), U32.to_nat(t)), Nat.sub(B, T), Arr.BP.U.sub(bc, t, Equal.trans(Bool, Nat.is_lt(U32.to_nat(bc), U32.to_nat(t)), Nat.is_lt(B, U32.to_nat(t)), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, U32.to_nat(t)), U32.to_nat(bc), B, hB), Equal.trans(Bool, Nat.is_lt(B, U32.to_nat(t)), Nat.is_lt(B, T), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(B, y), U32.to_nat(t), T, ht), hTB))), Equal.trans(Nat, Nat.sub(U32.to_nat(bc), U32.to_nat(t)), Nat.sub(B, U32.to_nat(t)), Nat.sub(B, T), Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(t)), U32.to_nat(bc), B, hB), Equal.cong(Nat, Nat, y => Nat.sub(B, y), U32.to_nat(t), T, ht)))
  +dB = DM.add_sub(T, B, hTB)
  +q2 = Equal.trans(Nat, Nat.add(Nat.sub(B, T), Nat.add(z, T)), Nat.add(Nat.add(Nat.sub(B, T), z), T), 64n, Equal.sym(Nat, Nat.add(Nat.add(Nat.sub(B, T), z), T), Nat.add(Nat.sub(B, T), Nat.add(z, T)), aas(Nat.sub(B, T), z, T)), Equal.trans(Nat, Nat.add(Nat.add(Nat.sub(B, T), z), T), Nat.add(T, Nat.add(Nat.sub(B, T), z)), 64n, Nt.add.comm(Nat.add(Nat.sub(B, T), z), T), Equal.trans(Nat, Nat.add(T, Nat.add(Nat.sub(B, T), z)), Nat.add(Nat.add(T, Nat.sub(B, T)), z), 64n, Equal.sym(Nat, Nat.add(Nat.add(T, Nat.sub(B, T)), z), Nat.add(T, Nat.add(Nat.sub(B, T), z)), aas(T, Nat.sub(B, T), z)), Equal.trans(Nat, Nat.add(Nat.add(T, Nat.sub(B, T)), z), Nat.add(B, z), 64n, Equal.cong(Nat, Nat, y => Nat.add(y, z), Nat.add(T, Nat.sub(B, T)), B, dB), hz))))
  +lX = Equal.trans(Nat, Nat.add(T, S.blen(X2)), Nat.add(S.blen(a), S.blen(X2)), B, Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(X2)), T, S.blen(a), Equal.sym(Nat, S.blen(a), T, ha)), Equal.trans(Nat, Nat.add(S.blen(a), S.blen(X2)), S.blen(S.app(a, X2)), B, Equal.sym(Nat, S.blen(S.app(a, X2)), Nat.add(S.blen(a), S.blen(X2)), RB.app.len(a, X2)), Equal.trans(Nat, S.blen(S.app(a, X2)), S.blen(X), B, Equal.cong(List<&2, Bool>, Nat, y => S.blen(y), S.app(a, X2), X, Equal.sym(List<&2, Bool>, X, S.app(a, X2), eX)), hX)))
  +q3 = sub.of(T, S.blen(X2), B, lX)
  +h6 = Equal.trans(List<&2, Bool>, Fb.B64(lo, hi), S.app(X, S.zeros(z)), S.app(S.app(a, X2), S.zeros(z)), h64, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(z)), X, S.app(a, X2), eX))
  +q4 = Equal.trans(List<&2, Bool>, Fb.B64(F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t))), Fb.B64(F.fun(lo, hi, t), U32.shrn(hi, T)), S.app(X2, S.zeros(Nat.add(z, T))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(F.fun(lo, hi, t), U32.shrn(hi, y)), U32.to_nat(t), T, ht), Fb.TAKE(lo, hi, t, T, m, ht, e, a, X2, z, ha, h6))
  +lA = Equal.trans(Nat, Nat.add(T, Nat.add(S.blen(A2), Rd.e8(j2))), Nat.add(S.blen(a), Nat.add(S.blen(A2), Rd.e8(j2))), B, Equal.cong(Nat, Nat, y => Nat.add(y, Nat.add(S.blen(A2), Rd.e8(j2))), T, S.blen(a), Equal.sym(Nat, S.blen(a), T, ha)), Equal.trans(Nat, Nat.add(S.blen(a), Nat.add(S.blen(A2), Rd.e8(j2))), Nat.add(S.blen(A), Rd.e8(j)), B, k3, hl))
  (Wn{I, Nat.sub(B, T), Nat.add(z, T), P2, j2, X2, A2}, (hI, (q1, (q2, (q3, (q4, (eV, (k1, (k2, (sub.of(T, Nat.add(S.blen(A2), Rd.e8(j2)), B, lA), k4))))))))))

def TK.a(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +t: U32, +T: Nat, +m: Nat, +ht: {U32.to_nat(t) == T : Nat}, +e: {Nat.add(T, m) == 31n : Nat}, +a: List<&2, Bool>, +V: List<&2, Bool>, +ha: {S.blen(a) == T : Nat}, +I: Nat, +B: Nat, +z: Nat, +P0: Nat, +j: Nat, +X: List<&2, Bool>, +A: List<&2, Bool>, +hI: {U32.to_nat(ip) == I : Nat}, +hB: {U32.to_nat(bc) == B : Nat}, +hz: {Nat.add(B, z) == 64n : Nat}, +hX: {S.blen(X) == B : Nat}, +h64: {Fb.B64(lo, hi) == S.app(X, S.zeros(z)) : List<&2, Bool>}, +hV: {S.app(X, byt(rs, E, Ob.dd(I))) == S.app(a, V) : List<&2, Bool>}, +hA: {S.app(A, byt(rs, E, P0)) == S.app(a, V) : List<&2, Bool>}, +hj: {Nat.add(j, P0) == Ob.dd(I) : Nat}, +hl: {Nat.add(S.blen(A), Rd.e8(j)) == B : Nat}, +h32: {Nat.is_lt(S.blen(A), 32n) == True{} : Bool}, +hTB: {Nat.is_lt(B, T) == False{} : Bool}, px: Sigma<&2, &2, List<&2, Bool>, X2 => Sigma<&2, &2, {X == S.app(a, X2) : List<&2, Bool>}, _ => {S.app(X2, byt(rs, E, Ob.dd(I))) == V : List<&2, Bool>}>>, cs: CS(rs, E, V, Ob.dd(I), Nat.add(S.blen(A), Rd.e8(j)), S.blen(a))) -> WF(rs, E, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), (bc - t : U32), V):
  match px:
    case (+X2, +px2):
      match px2:
        case (+eX, +eV):
          match cs:
            case (+A2, +cs2):
              match cs2:
                case (+j2, +cs3):
                  match cs3:
                    case (+P2, +cs4):
                      match cs4:
                        case (+k1, +r4):
                          match r4:
                            case (+k2, +r3):
                              match r3:
                                case (+k3, +k4):
                                  TK.b(rs, E, ip, lo, hi, bc, t, T, m, ht, e, a, V, ha, I, B, z, P0, j, X, A, hI, hB, hz, hX, h64, hV, hA, hj, hl, h32, hTB, X2, eX, eV, A2, j2, P2, k1, k2, k3, k4)

# Exported: t <= 31 bits a taken off the view of a ++ V
def TK(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +t: U32, +T: Nat, +m: Nat, +ht: {U32.to_nat(t) == T : Nat}, +e: {Nat.add(T, m) == 31n : Nat}, +a: List<&2, Bool>, +V: List<&2, Bool>, +ha: {S.blen(a) == T : Nat}, +hT: {Nat.is_lt(U32.to_nat(bc), T) == False{} : Bool}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}, h: WF(rs, E, ip, lo, hi, bc, S.app(a, V))) -> WF(rs, E, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), (bc - t : U32), V):
  match h:
    case (+w, +p):
      match w:
        case Wn{+I, +B, +z, +P0, +j, +X, +A}:
          match p:
            case (+hI, +r10):
              match r10:
                case (+hB, +r9):
                  match r9:
                    case (+hz, +r8):
                      match r8:
                        case (+hX, +r7):
                          match r7:
                            case (+h64, +r6):
                              match r6:
                                case (+hV, +r5):
                                  match r5:
                                    case (+hA, +r4):
                                      match r4:
                                        case (+hj, +r3):
                                          match r3:
                                            case (+hl, +h32):
                                              +hTB = Equal.trans(Bool, Nat.is_lt(B, T), Nat.is_lt(U32.to_nat(bc), T), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, T), B, U32.to_nat(bc), Equal.sym(Nat, U32.to_nat(bc), B, hB)), hT)
                                              +hR2 = Equal.trans(Bool, Nat.is_lt(S.blen(S.app(a, V)), 128n), Nat.is_lt(Nat.add(S.blen(a), S.blen(V)), 128n), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 128n), S.blen(S.app(a, V)), Nat.add(S.blen(a), S.blen(V)), RB.app.len(a, V)), Lk.ge.addl(S.blen(a), S.blen(V), 128n, hR))
                                              +rm = ROOM(rs, E, Ob.dd(I), B, X, S.app(a, V), hX, Nt.le.rwb(B, Nat.add(B, z), 64n, hz, Nt.le.addr(B, z)), hV, hR2)
                                              +eqA = Equal.trans(List<&2, Bool>, S.app(A, byt(rs, E, P0)), S.app(a, V), S.app(a, V), hA, {==})
                                              TK.a(rs, E, ip, lo, hi, bc, t, T, m, ht, e, a, V, ha, I, B, z, P0, j, X, A, hI, hB, hz, hX, h64, hV, hA, hj, hl, h32, hTB, PX(a, X, byt(rs, E, Ob.dd(I)), V, Equal.trans(Bool, Nat.is_lt(S.blen(X), S.blen(a)), Nat.is_lt(S.blen(X), T), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(S.blen(X), y), S.blen(a), T, ha), Equal.trans(Bool, Nat.is_lt(S.blen(X), T), Nat.is_lt(B, T), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, T), S.blen(X), B, hX), hTB)), hV), CONS(rs, E, a, A, j, P0, V, Ob.dd(I), hj, Nt.lt.k(8n, Ob.dd(I), 1n+E, rm), hA, Equal.trans(Bool, Nat.is_lt(Nat.add(S.blen(A), Rd.e8(j)), S.blen(a)), Nat.is_lt(Nat.add(S.blen(A), Rd.e8(j)), T), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(S.blen(A), Rd.e8(j)), y), S.blen(a), T, ha), Equal.trans(Bool, Nat.is_lt(Nat.add(S.blen(A), Rd.e8(j)), T), Nat.is_lt(B, T), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, T), Nat.add(S.blen(A), Rd.e8(j)), B, hl), hTB)), h32))

# the low T bits of the buffer, when T <= 32 of the view's are there
def LK.a(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +a: List<&2, Bool>, +V: List<&2, Bool>, +R: Nat, +e: {Nat.add(S.blen(a), R) == 32n : Nat}, +I: Nat, +B: Nat, +z: Nat, +P0: Nat, +j: Nat, +X: List<&2, Bool>, +A: List<&2, Bool>, +h64: {Fb.B64(lo, hi) == S.app(X, S.zeros(z)) : List<&2, Bool>}, px: Sigma<&2, &2, List<&2, Bool>, X2 => Sigma<&2, &2, {X == S.app(a, X2) : List<&2, Bool>}, _ => {S.app(X2, byt(rs, E, Ob.dd(I))) == V : List<&2, Bool>}>>) -> {S.bitsn(S.blen(a), lo) == a : List<&2, Bool>}:
  match px:
    case (+X2, +q):
      match q:
        case (+eX, +eV):
          Fb.LOW(lo, hi, S.blen(a), R, e, a, S.app(X2, S.zeros(z)), {==}, Equal.trans(List<&2, Bool>, Fb.B64(lo, hi), S.app(X, S.zeros(z)), S.app(a, S.app(X2, S.zeros(z))), h64, Equal.trans(List<&2, Bool>, S.app(X, S.zeros(z)), S.app(S.app(a, X2), S.zeros(z)), S.app(a, S.app(X2, S.zeros(z))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(z)), X, S.app(a, X2), eX), RB.app.assoc(a, X2, S.zeros(z)))))

# Exported: the buffer's low bits are the view's first, 32 at most
def LK(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +a: List<&2, Bool>, +V: List<&2, Bool>, +R: Nat, +e: {Nat.add(S.blen(a), R) == 32n : Nat}, +hT: {Nat.is_lt(U32.to_nat(bc), S.blen(a)) == False{} : Bool}, h: WF(rs, E, ip, lo, hi, bc, S.app(a, V))) -> {S.bitsn(S.blen(a), lo) == a : List<&2, Bool>}:
  match h:
    case (+w, +p):
      match w:
        case Wn{+I, +B, +z, +P0, +j, +X, +A}:
          match p:
            case (+hI, +r10):
              match r10:
                case (+hB, +r9):
                  match r9:
                    case (+hz, +r8):
                      match r8:
                        case (+hX, +r7):
                          match r7:
                            case (+h64, +r6):
                              match r6:
                                case (+hV, +r5):
                                  match r5:
                                    case (+hA, +r4):
                                      match r4:
                                        case (+hj, +r3):
                                          match r3:
                                            case (+hl, +h32):
                                              LK.a(rs, E, ip, lo, hi, bc, a, V, R, e, I, B, z, P0, j, X, A, h64, PX(a, X, byt(rs, E, Ob.dd(I)), V, Equal.trans(Bool, Nat.is_lt(S.blen(X), S.blen(a)), Nat.is_lt(U32.to_nat(bc), S.blen(a)), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, S.blen(a)), S.blen(X), U32.to_nat(bc), Equal.trans(Nat, S.blen(X), B, U32.to_nat(bc), hX, Equal.sym(Nat, U32.to_nat(bc), B, hB))), hT), hV))

# A predicate of the Nats below n, checked by evaluation: AK n is K of each
def is.lt.go(c: Bool, +p: Nat, +B: Nat, +h: {Nat.is_lt(B, 1n+p) == True{} : Bool}, +e: {Nat.is_lt(B, p) == c : Bool}, +f: {c == False{} : Bool}) -> {p == B : Nat}:
  Equal.sym(Nat, B, p, Nt.antisym(B, p, Equal.trans(Bool, Nat.is_lt(B, p), c, False{}, e, f), Nt.le.flip(B, p, h)))

# the bytes fl_out gives back, and the bits it keeps
def kO(+c: U32) -> U32:
  D.pick(U32.is_lt(c, 32), 0, ((c - 24) >> 3n : U32))

def rO(+c: U32) -> U32:
  (c - (kO(c) << 3n) : U32)

# fewer than 32 bits are kept, the others go back in bytes, and none do
# unless 24 are kept
def KO.p(+B: Nat) -> Bool:
  Bool.and(Nat.is_lt(U32.to_nat(rO(U32.from_nat(B))), 32n), Bool.and(Nat.is_eq(Nat.add(U32.to_nat(rO(U32.from_nat(B))), Rd.e8(U32.to_nat(kO(U32.from_nat(B))))), B), Bool.or(Nat.is_eq(U32.to_nat(kO(U32.from_nat(B))), 0n), Nat.is_lt(23n, U32.to_nat(rO(U32.from_nat(B)))))))

def KO.a(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(KO.p(p), KO.a(p))

def KO.g(+n: Nat, +B: Nat, c: Bool, +e: {Nat.is_lt(B, Nt.prd(n)) == c : Bool}, +h: {KO.a(n) == True{} : Bool}, +hB: {Nat.is_lt(B, n) == True{} : Bool}) -> {KO.p(B) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({KO.p(B) == True{} : Bool}, B, hB)
    case 1n+(+p):
      match c:
        case True{}:
          KO.g(p, B, Nat.is_lt(B, Nt.prd(p)), {==}, Arr.BP.and.r(KO.p(p), KO.a(p), h), e)
        case False{}:
          +q = is.lt.go(False{}, p, B, hB, e, {==})
          Equal.trans(Bool, KO.p(B), KO.p(p), True{}, Equal.cong(Nat, Bool, y => KO.p(y), B, p, Equal.sym(Nat, p, B, q)), Arr.BP.and.l(KO.p(p), KO.a(p), h))

def KO(+B: Nat, +hB: {Nat.is_lt(B, 65n) == True{} : Bool}) -> {KO.p(B) == True{} : Bool}:
  KO.g(65n, B, Nat.is_lt(B, Nt.prd(65n)), {==}, {==}, hB)

# 32 more bits
def C32.p(+B: Nat) -> Bool:
  Nat.is_eq(U32.to_nat((U32.from_nat(B) + 32 : U32)), Nat.add(B, 32n))

def C32.a(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(C32.p(p), C32.a(p))

def C32.g(+n: Nat, +B: Nat, c: Bool, +e: {Nat.is_lt(B, Nt.prd(n)) == c : Bool}, +h: {C32.a(n) == True{} : Bool}, +hB: {Nat.is_lt(B, n) == True{} : Bool}) -> {C32.p(B) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({C32.p(B) == True{} : Bool}, B, hB)
    case 1n+(+p):
      match c:
        case True{}:
          C32.g(p, B, Nat.is_lt(B, Nt.prd(p)), {==}, Arr.BP.and.r(C32.p(p), C32.a(p), h), e)
        case False{}:
          +q = is.lt.go(False{}, p, B, hB, e, {==})
          Equal.trans(Bool, C32.p(B), C32.p(p), True{}, Equal.cong(Nat, Bool, y => C32.p(y), B, p, Equal.sym(Nat, p, B, q)), Arr.BP.and.l(C32.p(p), C32.a(p), h))

def C32(+B: Nat, +hB: {Nat.is_lt(B, 33n) == True{} : Bool}) -> {C32.p(B) == True{} : Bool}:
  C32.g(33n, B, Nat.is_lt(B, Nt.prd(33n)), {==}, {==}, hB)

# equal bit lists
def beq(+a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

def RBeq(+a: List<&2, Bool>, +b: List<&2, Bool>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{+y, +ys}:
      False{}
    case Con{+x, +xs} Nil{}:
      False{}
    case Con{+x, +xs} Con{+y, +ys}:
      Bool.and(beq(x, y), RBeq(xs, ys))

def beq.ok(+a: Bool, +b: Bool, +h: {beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{} True{}:
      Nt.clash.ft({False{} == True{} : Bool}, h)
    case False{} False{}:
      {==}

def RBeq.ok(+a: List<&2, Bool>, +b: List<&2, Bool>, +h: {RBeq(a, b) == True{} : Bool}) -> {a == b : List<&2, Bool>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      Nt.clash.ft({[] == Con{y, ys} : List<&2, Bool>}, h)
    case Con{+x, +xs} Nil{}:
      Nt.clash.ft({Con{x, xs} == [] : List<&2, Bool>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      Equal.trans(List<&2, Bool>, Con{x, xs}, Con{y, xs}, Con{y, ys}, Equal.cong(Bool, List<&2, Bool>, q => Con{q, xs}, x, y, beq.ok(x, y, Arr.BP.and.l(beq(x, y), RBeq(xs, ys), h))), Equal.cong(List<&2, Bool>, List<&2, Bool>, q => Con{y, q}, xs, ys, RBeq.ok(xs, ys, Arr.BP.and.r(beq(x, y), RBeq(xs, ys), h))))

# the mask of B bits
def MK.p(+B: Nat) -> Bool:
  RBeq(S.bitsn(32n, Rd.mask(B)), S.app(RB.ones(B), S.zeros(Nat.sub(32n, B))))

def MK.a(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(MK.p(p), MK.a(p))

def MK.g(+n: Nat, +B: Nat, c: Bool, +e: {Nat.is_lt(B, Nt.prd(n)) == c : Bool}, +h: {MK.a(n) == True{} : Bool}, +hB: {Nat.is_lt(B, n) == True{} : Bool}) -> {MK.p(B) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({MK.p(B) == True{} : Bool}, B, hB)
    case 1n+(+p):
      match c:
        case True{}:
          MK.g(p, B, Nat.is_lt(B, Nt.prd(p)), {==}, Arr.BP.and.r(MK.p(p), MK.a(p), h), e)
        case False{}:
          +q = is.lt.go(False{}, p, B, hB, e, {==})
          Equal.trans(Bool, MK.p(B), MK.p(p), True{}, Equal.cong(Nat, Bool, y => MK.p(y), B, p, Equal.sym(Nat, p, B, q)), Arr.BP.and.l(MK.p(p), MK.a(p), h))

def MK(+B: Nat, +hB: {Nat.is_lt(B, 33n) == True{} : Bool}) -> {MK.p(B) == True{} : Bool}:
  MK.g(33n, B, Nat.is_lt(B, Nt.prd(33n)), {==}, {==}, hB)

# a word's bits from byte 0 on more
def IB0.p(+B: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(((U32.from_nat(B) + 32) - 0 : U32)), Nat.add(B, 32n))

def IB0.a(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(IB0.p(p), IB0.a(p))

def IB0.g(+n: Nat, +B: Nat, c: Bool, +e: {Nat.is_lt(B, Nt.prd(n)) == c : Bool}, +h: {IB0.a(n) == True{} : Bool}, +hB: {Nat.is_lt(B, n) == True{} : Bool}) -> {IB0.p(B) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({IB0.p(B) == True{} : Bool}, B, hB)
    case 1n+(+p):
      match c:
        case True{}:
          IB0.g(p, B, Nat.is_lt(B, Nt.prd(p)), {==}, Arr.BP.and.r(IB0.p(p), IB0.a(p), h), e)
        case False{}:
          +q = is.lt.go(False{}, p, B, hB, e, {==})
          Equal.trans(Bool, IB0.p(B), IB0.p(p), True{}, Equal.cong(Nat, Bool, y => IB0.p(y), B, p, Equal.sym(Nat, p, B, q)), Arr.BP.and.l(IB0.p(p), IB0.a(p), h))

def IB0(+B: Nat, +hB: {Nat.is_lt(B, 32n) == True{} : Bool}) -> {IB0.p(B) == True{} : Bool}:
  IB0.g(32n, B, Nat.is_lt(B, Nt.prd(32n)), {==}, {==}, hB)

# a word's bits from byte 1 on more
def IB1.p(+B: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(((U32.from_nat(B) + 32) - 8 : U32)), Nat.add(B, 24n))

def IB1.a(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(IB1.p(p), IB1.a(p))

def IB1.g(+n: Nat, +B: Nat, c: Bool, +e: {Nat.is_lt(B, Nt.prd(n)) == c : Bool}, +h: {IB1.a(n) == True{} : Bool}, +hB: {Nat.is_lt(B, n) == True{} : Bool}) -> {IB1.p(B) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({IB1.p(B) == True{} : Bool}, B, hB)
    case 1n+(+p):
      match c:
        case True{}:
          IB1.g(p, B, Nat.is_lt(B, Nt.prd(p)), {==}, Arr.BP.and.r(IB1.p(p), IB1.a(p), h), e)
        case False{}:
          +q = is.lt.go(False{}, p, B, hB, e, {==})
          Equal.trans(Bool, IB1.p(B), IB1.p(p), True{}, Equal.cong(Nat, Bool, y => IB1.p(y), B, p, Equal.sym(Nat, p, B, q)), Arr.BP.and.l(IB1.p(p), IB1.a(p), h))

def IB1(+B: Nat, +hB: {Nat.is_lt(B, 32n) == True{} : Bool}) -> {IB1.p(B) == True{} : Bool}:
  IB1.g(32n, B, Nat.is_lt(B, Nt.prd(32n)), {==}, {==}, hB)

# a word's bits from byte 2 on more
def IB2.p(+B: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(((U32.from_nat(B) + 32) - 16 : U32)), Nat.add(B, 16n))

def IB2.a(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(IB2.p(p), IB2.a(p))

def IB2.g(+n: Nat, +B: Nat, c: Bool, +e: {Nat.is_lt(B, Nt.prd(n)) == c : Bool}, +h: {IB2.a(n) == True{} : Bool}, +hB: {Nat.is_lt(B, n) == True{} : Bool}) -> {IB2.p(B) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({IB2.p(B) == True{} : Bool}, B, hB)
    case 1n+(+p):
      match c:
        case True{}:
          IB2.g(p, B, Nat.is_lt(B, Nt.prd(p)), {==}, Arr.BP.and.r(IB2.p(p), IB2.a(p), h), e)
        case False{}:
          +q = is.lt.go(False{}, p, B, hB, e, {==})
          Equal.trans(Bool, IB2.p(B), IB2.p(p), True{}, Equal.cong(Nat, Bool, y => IB2.p(y), B, p, Equal.sym(Nat, p, B, q)), Arr.BP.and.l(IB2.p(p), IB2.a(p), h))

def IB2(+B: Nat, +hB: {Nat.is_lt(B, 32n) == True{} : Bool}) -> {IB2.p(B) == True{} : Bool}:
  IB2.g(32n, B, Nat.is_lt(B, Nt.prd(32n)), {==}, {==}, hB)

# a word's bits from byte 3 on more
def IB3.p(+B: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(((U32.from_nat(B) + 32) - 24 : U32)), Nat.add(B, 8n))

def IB3.a(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(IB3.p(p), IB3.a(p))

def IB3.g(+n: Nat, +B: Nat, c: Bool, +e: {Nat.is_lt(B, Nt.prd(n)) == c : Bool}, +h: {IB3.a(n) == True{} : Bool}, +hB: {Nat.is_lt(B, n) == True{} : Bool}) -> {IB3.p(B) == True{} : Bool}:
  match n:
    case 0n:
      Nt.nolt0({IB3.p(B) == True{} : Bool}, B, hB)
    case 1n+(+p):
      match c:
        case True{}:
          IB3.g(p, B, Nat.is_lt(B, Nt.prd(p)), {==}, Arr.BP.and.r(IB3.p(p), IB3.a(p), h), e)
        case False{}:
          +q = is.lt.go(False{}, p, B, hB, e, {==})
          Equal.trans(Bool, IB3.p(B), IB3.p(p), True{}, Equal.cong(Nat, Bool, y => IB3.p(y), B, p, Equal.sym(Nat, p, B, q)), Arr.BP.and.l(IB3.p(p), IB3.a(p), h))

def IB3(+B: Nat, +hB: {Nat.is_lt(B, 32n) == True{} : Bool}) -> {IB3.p(B) == True{} : Bool}:
  IB3.g(32n, B, Nat.is_lt(B, Nt.prd(32n)), {==}, {==}, hB)

# Words in the input's room
# -------------------------

# word I is in the window when 8 bytes from its first are
def WR.b(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +I: Nat, +h: {Nat.is_lt(8n+Ob.dd(I), 1n+E) == True{} : Bool}) -> {Nat.is_lt(Ob.dd(I), Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.le2(Ob.dd(I), E, Lk.Bd(d), Nt.lt.k(7n, Ob.dd(I), E, h), Nt.lt.le1(E, Lk.Bd(d), hEd))

def WR.q(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +I: Nat, +h: {Nat.is_lt(8n+Ob.dd(I), 1n+E) == True{} : Bool}) -> {Nat.is_lt(I, Arr.AR.P2(d)) == True{} : Bool}:
  Nt.lt.rw(I, Pk.q4(Ob.dd(I)), Arr.AR.P2(d), Equal.sym(Nat, Pk.q4(Ob.dd(I)), I, Pk.q4.c0(I)), Pk.q4.lt(Ob.dd(I), Arr.AR.P2(d), WR.b(d, h2, rs, hl, E, hEd, I, h)))

# 4 ip, as a shift
def dbl.lt2(+x: Nat, +P: Nat, +h: {Nat.is_lt(x, P) == True{} : Bool}) -> {Nat.is_lt(Nat.double(x), Nat.double(P)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(x), Nat.double(P)), Nat.is_lt(x, P), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Nat.double(x), Nat.double(P)), Nat.cmp(x, P), Nt.dbl.cmp(x, P)), h)

def HB(+p: Nat, +x: Nat, +q: Nat, +h1: {Nat.is_lt(x, Arr.AR.P2(q)) == True{} : Bool}, +h2: {Nat.is_lt(q, p) == True{} : Bool}) -> {Nat.is_lt(x, Arr.AR.H(1n+p)) == True{} : Bool}:
  Arr.BP.lt.trans(x, Arr.AR.P2(q), Arr.AR.P2(p), h1, Arr.AR.p2.lt(q, p, h2))

def SH2(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +ip: U32, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +h: {Nat.is_lt(8n+Ob.dd(I), 1n+E) == True{} : Bool}) -> {U32.to_nat(U32.shln(ip, 2n)) == Ob.dd(I) : Nat}:
  +h1 = WR.q(d, h2, rs, hl, E, hEd, I, h)
  +a1 = HB(31n, I, d, h1, Pk.lt.pred(d, 31n, h2))
  +e1 = Equal.trans(Nat, U32.to_nat(U32.shl(ip)), Nat.double(U32.to_nat(ip)), Nat.double(I), Arr.AR.u32.shl(ip, Nt.lt.rw(U32.to_nat(ip), I, Arr.AR.H(32n), hI, a1)), Equal.cong(Nat, Nat, y => Nat.double(y), U32.to_nat(ip), I, hI))
  +a2 = HB(31n, Nat.double(I), 1n+d, Nt.dbl.p2(d, Nat.double(I), dbl.lt2(I, Arr.AR.P2(d), h1)), h2)
  Equal.trans(Nat, U32.to_nat(U32.shl(U32.shl(ip))), Nat.double(U32.to_nat(U32.shl(ip))), Ob.dd(I), Arr.AR.u32.shl(U32.shl(ip), Nt.lt.rw(U32.to_nat(U32.shl(ip)), Nat.double(I), Arr.AR.H(32n), e1, a2)), Equal.cong(Nat, Nat, y => Nat.double(y), U32.to_nat(U32.shl(ip)), Nat.double(I), e1))

def ad3(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, c), b) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, c), b), aas(a, b, c), Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(a, Nat.add(c, b)), Nat.add(Nat.add(a, c), b), Equal.cong(Nat, Nat, y => Nat.add(a, y), Nat.add(b, c), Nat.add(c, b), Nt.add.comm(b, c)), Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), aas(a, c, b))))

def LEI(+I: Nat, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +h: {Nat.is_lt(8n+Ob.dd(I), 1n+E) == True{} : Bool}) -> {Nat.is_lt(1n+I, 2n+Ob.dd(I)) == True{} : Bool}:
  Nt.le.trans(I, Nat.double(I), Ob.dd(I), Nt.LE2(I), Nt.LE2(Nat.double(I)))

# a fact of from_nat(B), for x with to_nat x = B
def C32.u(+x: U32, +B: Nat, +hx: {U32.to_nat(x) == B : Nat}, +hB: {Nat.is_lt(B, 32n) == True{} : Bool}) -> {U32.to_nat((x + 32 : U32)) == Nat.add(B, 32n) : Nat}:
  Equal.trans(Nat, U32.to_nat((x + 32 : U32)), U32.to_nat((U32.from_nat(B) + 32 : U32)), Nat.add(B, 32n), Equal.cong(U32, Nat, y => U32.to_nat((y + 32 : U32)), x, U32.from_nat(B), Equal.sym(U32, U32.from_nat(B), x, Nt.hfl(x, B, hx))), Pk.eq.true(U32.to_nat((U32.from_nat(B) + 32 : U32)), Nat.add(B, 32n), C32(B, Nt.lt.succ(B, 32n, hB))))

# Exported: a word put in when fewer than 32 bits wait: the same view
def RF(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +V: List<&2, Bool>, +h32b: {Nat.is_lt(U32.to_nat(bc), 32n) == True{} : Bool}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}, h: WF(rs, E, ip, lo, hi, bc, V)) -> Sigma<&2, &2, {Nat.is_lt(U32.to_nat(ip), Arr.AR.P2(d)) == True{} : Bool}, _ => WF(rs, E, (ip + 1 : U32), U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(ip)), U32.to_nat(bc))), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(ip))), U32.to_nat((31 - bc : U32))), (bc + 32 : U32), V)>:
  match h:
    case (+w, +p):
      match w:
        case Wn{+I, +B, +z, +P0, +j, +X, +A}:
          match p:
            case (+hI, +r10):
              match r10:
                case (+hB, +r9):
                  match r9:
                    case (+hz, +r8):
                      match r8:
                        case (+hX, +r7):
                          match r7:
                            case (+h64, +r6):
                              match r6:
                                case (+hV, +r5):
                                  match r5:
                                    case (+hA, +r4):
                                      match r4:
                                        case (+hj, +r3):
                                          match r3:
                                            case (+hl0, +h32):
                                              +hB32 = Nt.lt.rw(B, U32.to_nat(bc), 32n, Equal.sym(Nat, U32.to_nat(bc), B, hB), h32b)
                                              +e = Rd.add.sub(B, 31n, hB32)
                                              +rm = ROOM(rs, E, Ob.dd(I), B, X, V, hX, Nt.le.rwb(B, Nat.add(B, z), 64n, hz, Nt.le.addr(B, z)), hV, hR)
                                              +hq = WR.q(d, h2, rs, hl, E, hEd, I, rm)
                                              +ez = Equal.trans(Nat, z, Nat.sub(64n, B), Nat.add(1n+Nat.sub(31n, B), 32n), sub.of(B, z, 64n, hz), Equal.sym(Nat, Nat.add(1n+Nat.sub(31n, B), 32n), Nat.sub(64n, B), sub.of(B, Nat.add(1n+Nat.sub(31n, B), 32n), 64n, Equal.trans(Nat, Nat.add(B, Nat.add(1n+Nat.sub(31n, B), 32n)), Nat.add(Nat.add(B, 1n+Nat.sub(31n, B)), 32n), 64n, Equal.sym(Nat, Nat.add(Nat.add(B, 1n+Nat.sub(31n, B)), 32n), Nat.add(B, Nat.add(1n+Nat.sub(31n, B), 32n)), aas(B, 1n+Nat.sub(31n, B), 32n)), Equal.cong(Nat, Nat, y => Nat.add(y, 32n), Nat.add(B, 1n+Nat.sub(31n, B)), 32n, Fb.e32(B, Nat.sub(31n, B), e))))))
                                              +h6 = Equal.trans(List<&2, Bool>, Fb.B64(lo, hi), S.app(X, S.zeros(z)), S.app(X, S.zeros(Nat.add(1n+Nat.sub(31n, B), 32n))), h64, Equal.cong(Nat, List<&2, Bool>, y => S.app(X, S.zeros(y)), z, Nat.add(1n+Nat.sub(31n, B), 32n), ez))
                                              +rf = Fb.RFL(lo, hi, Arr.AR.A.at(d, Pk.packr(d, rs), I), B, Nat.sub(31n, B), e, X, hX, h6)
                                              +c1 = Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(bc))), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), y)), U32.to_nat((31 - bc : U32)))), U32.to_nat(ip), I, hI)
                                              +c2 = Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), I), y)), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), I)), U32.to_nat((31 - bc : U32)))), U32.to_nat(bc), B, hB)
                                              +c3 = Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), I), B)), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), I)), y)), U32.to_nat((31 - bc : U32)), Nat.sub(31n, B), Fb.s31(bc, B, Nat.sub(31n, B), hB, e))
                                              +q4 = Equal.trans(List<&2, Bool>, Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(ip)), U32.to_nat(bc))), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(ip))), U32.to_nat((31 - bc : U32)))), Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), I), U32.to_nat(bc))), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), I)), U32.to_nat((31 - bc : U32)))), S.app(S.app(X, S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I))), S.zeros(1n+Nat.sub(31n, B))), c1, Equal.trans(List<&2, Bool>, Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), I), U32.to_nat(bc))), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), I)), U32.to_nat((31 - bc : U32)))), Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), I), B)), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), I)), U32.to_nat((31 - bc : U32)))), S.app(S.app(X, S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I))), S.zeros(1n+Nat.sub(31n, B))), c2, Equal.trans(List<&2, Bool>, Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), I), B)), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), I)), U32.to_nat((31 - bc : U32)))), Fb.B64(U32.or(lo, U32.shln(Arr.AR.A.at(d, Pk.packr(d, rs), I), B)), U32.shrn(U32.shr(Arr.AR.A.at(d, Pk.packr(d, rs), I)), Nat.sub(31n, B))), S.app(S.app(X, S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I))), S.zeros(1n+Nat.sub(31n, B))), c3, rf)))
                                              +q1 = Equal.trans(Nat, U32.to_nat((ip + 1 : U32)), 1n+I, 1n+I, Lk.succ.ok(d, h2, ip, I, hI, Nt.lelt(1n+I, 1n+Ob.dd(I), Lk.Bd(d), LEI(I, d, h2, rs, hl, E, hEd, rm), Nt.lt.le2(1n+Ob.dd(I), E, Lk.Bd(d), Nt.lt.k(6n, 1n+Ob.dd(I), E, rm), Nt.lt.le1(E, Lk.Bd(d), hEd)))), {==})
                                              +q2 = C32.u(bc, B, hB, hB32)
                                              +q3 = Equal.trans(Nat, S.blen(S.app(X, S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)))), Nat.add(S.blen(X), S.blen(S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)))), Nat.add(B, 32n), RB.app.len(X, S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I))), Equal.trans(Nat, Nat.add(S.blen(X), S.blen(S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)))), Nat.add(B, S.blen(S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)))), Nat.add(B, 32n), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)))), S.blen(X), B, hX), Equal.cong(Nat, Nat, y => Nat.add(B, y), S.blen(S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I))), 32n, RB.bits.len(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)))))
                                              +ew = WB0(d, rs, I, hq, hl)
                                              +q6 = Equal.trans(List<&2, Bool>, S.app(S.app(X, S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I))), byt(rs, E, Ob.dd(1n+I))), S.app(X, S.app(S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)), byt(rs, E, Ob.dd(1n+I)))), V, RB.app.assoc(X, S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)), byt(rs, E, Ob.dd(1n+I))), Equal.trans(List<&2, Bool>, S.app(X, S.app(S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)), byt(rs, E, Ob.dd(1n+I)))), S.app(X, S.app(S.bbits(Rd.seg(4n, rs, Ob.dd(I))), byt(rs, E, Ob.dd(1n+I)))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(X, S.app(y, byt(rs, E, Ob.dd(1n+I)))), S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)), S.bbits(Rd.seg(4n, rs, Ob.dd(I))), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(4n, rs, Ob.dd(I))), S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I)), ew)), Equal.trans(List<&2, Bool>, S.app(X, S.app(S.bbits(Rd.seg(4n, rs, Ob.dd(I))), byt(rs, E, Ob.dd(1n+I)))), S.app(X, byt(rs, E, Ob.dd(I))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(X, y), S.app(S.bbits(Rd.seg(4n, rs, Ob.dd(I))), byt(rs, E, Ob.dd(1n+I))), byt(rs, E, Ob.dd(I)), Equal.sym(List<&2, Bool>, byt(rs, E, Ob.dd(I)), S.app(S.bbits(Rd.seg(4n, rs, Ob.dd(I))), byt(rs, E, Ob.dd(1n+I))), byt.k(4n, rs, E, Ob.dd(I), Nt.lt.k(4n, 4n+Ob.dd(I), 1n+E, rm)))), hV)))
                                              +q8 = Equal.cong(Nat, Nat, y => 4n+y, Nat.add(j, P0), Ob.dd(I), hj)
                                              +q9 = Equal.trans(Nat, Nat.add(S.blen(A), Rd.e8(4n+j)), Nat.add(S.blen(A), Nat.add(Rd.e8(j), 32n)), Nat.add(B, 32n), Equal.cong(Nat, Nat, y => Nat.add(S.blen(A), y), Nat.add(32n, Rd.e8(j)), Nat.add(Rd.e8(j), 32n), Nt.add.comm(32n, Rd.e8(j))), Equal.trans(Nat, Nat.add(S.blen(A), Nat.add(Rd.e8(j), 32n)), Nat.add(Nat.add(S.blen(A), Rd.e8(j)), 32n), Nat.add(B, 32n), Equal.sym(Nat, Nat.add(Nat.add(S.blen(A), Rd.e8(j)), 32n), Nat.add(S.blen(A), Nat.add(Rd.e8(j), 32n)), aas(S.blen(A), Rd.e8(j), 32n)), Equal.cong(Nat, Nat, y => Nat.add(y, 32n), Nat.add(S.blen(A), Rd.e8(j)), B, hl0)))
                                              +qz = Equal.trans(Nat, Nat.add(Nat.add(B, 32n), 1n+Nat.sub(31n, B)), Nat.add(Nat.add(B, 1n+Nat.sub(31n, B)), 32n), 64n, ad3(B, 32n, 1n+Nat.sub(31n, B)), Equal.cong(Nat, Nat, y => Nat.add(y, 32n), Nat.add(B, 1n+Nat.sub(31n, B)), 32n, Fb.e32(B, Nat.sub(31n, B), e)))
                                              (Nt.lt.rw(U32.to_nat(ip), I, Arr.AR.P2(d), hI, hq), (Wn{1n+I, Nat.add(B, 32n), 1n+Nat.sub(31n, B), P0, 4n+j, S.app(X, S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), I))), A}, (q1, (q2, (qz, (q3, (q4, (q6, (hA, (q8, (q9, h32)))))))))))

def IN0(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +V: List<&2, Bool>, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hzb: {U32.shrn(buf, C) == 0 : U32}, +hC32: {Nat.is_lt(C, 32n) == True{} : Bool}, +hV: {S.app(S.bitsn(C, buf), byt(rs, E, P)) == V : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}, +Q: Nat, +eP: {P == Ob.dd(Q) : Nat}, +hQ: {U32.to_nat(U32.shrn(bp, 2n)) == Q : Nat}, +hs: {U32.shln(U32.and(bp, 3), 3n) == 0 : U32}) -> Sigma<&2, &2, {Nat.is_lt(U32.to_nat(U32.shrn(bp, 2n)), Arr.AR.P2(d)) == True{} : Bool}, _ => WF(rs, E, (U32.shrn(bp, 2n) + 1 : U32), U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32))), ((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32), V)>:
  +rm = Equal.trans(Bool, Nat.is_lt(8n+Ob.dd(Q), 1n+E), Nat.is_lt(8n+P, 1n+E), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(8n+y, 1n+E), Ob.dd(Q), P, Equal.sym(Nat, P, Ob.dd(Q), eP)), ROOM(rs, E, P, C, S.bitsn(C, buf), V, RB.bits.len(C, buf), Nt.lt.le2(C, 32n, 65n, hC32, {==}), hV, hR))
  +rq = Nt.lt.k(0n, 8n+Ob.dd(Q), 1n+E, rm)
  +hq = WR.q(d, h2, rs, hl, E, hEd, Q, rq)
  +e = Rd.add.sub(C, 31n, hC32)
  +e1 = Fb.e32(C, Nat.sub(31n, C), e)
  +h0 = Equal.trans(List<&2, Bool>, Fb.B64(buf, 0), S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, 0)), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.bitsn(32n, 0)), S.bitsn(32n, buf), S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), Equal.trans(List<&2, Bool>, S.bitsn(32n, buf), S.bitsn(Nat.add(C, 1n+Nat.sub(31n, C)), buf), S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), Equal.cong(Nat, List<&2, Bool>, y => S.bitsn(y, buf), 32n, Nat.add(C, 1n+Nat.sub(31n, C)), Equal.sym(Nat, Nat.add(C, 1n+Nat.sub(31n, C)), 32n, e1)), RB.hi(C, 1n+Nat.sub(31n, C), buf, hzb))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, 0)), S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.zeros(32n)), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), y), S.bitsn(32n, 0), S.zeros(32n), RB.bits0(32n)), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.zeros(32n)), S.app(S.bitsn(C, buf), S.app(S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n))), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), RB.app.assoc(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.app(S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n)), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n)), RB.zeros.add(1n+Nat.sub(31n, C), 32n)))))
  +rf = Fb.RFL(buf, 0, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), C, Nat.sub(31n, C), e, S.bitsn(C, buf), RB.bits.len(C, buf), h0)
  +ev = Fb.bits.shr(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n, 32n, {==})
  +q4 = Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), U32.to_nat(U32.shrn(bp, 2n)), Q, hQ), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C)))), Equal.cong(U32, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(y)), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(y))), U32.to_nat((31 - cnt : U32)))), U32.shln(U32.and(bp, 3), 3n), 0, hs), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), y)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), U32.to_nat((31 - cnt : U32)))), U32.to_nat(cnt), C, hC), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), y)), U32.to_nat((31 - cnt : U32)), Nat.sub(31n, C), Fb.s31(cnt, C, Nat.sub(31n, C), hC, e)), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C)))), rf, Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.app(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.zeros(0n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), y), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.app(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.zeros(0n)), ev), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.app(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.zeros(0n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(0n)), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(1n+Nat.sub(31n, C))), S.app(S.bitsn(C, buf), S.app(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.zeros(0n))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(0n)), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(0n)), S.app(S.bitsn(C, buf), S.app(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.zeros(0n))), RB.app.assoc(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.zeros(0n)))), Equal.trans(List<&2, Bool>, S.app(S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(0n)), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.app(S.zeros(0n), S.zeros(1n+Nat.sub(31n, C)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C)))), RB.app.assoc(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.zeros(0n), S.zeros(1n+Nat.sub(31n, C))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), y), S.app(S.zeros(0n), S.zeros(1n+Nat.sub(31n, C))), S.zeros(Nat.add(0n, 1n+Nat.sub(31n, C))), RB.zeros.add(0n, 1n+Nat.sub(31n, C)))))))))))
  +q1 = Lk.succ.ok(d, h2, U32.shrn(bp, 2n), Q, hQ, Nt.lelt(1n+Q, 1n+Ob.dd(Q), Lk.Bd(d), LEI(Q, d, h2, rs, hl, E, hEd, rq), Nt.lt.le2(1n+Ob.dd(Q), E, Lk.Bd(d), Nt.lt.k(6n, 1n+Ob.dd(Q), E, rq), Nt.lt.le1(E, Lk.Bd(d), hEd))))
  +q2 = Equal.trans(Nat, U32.to_nat(((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32)), U32.to_nat(((cnt + 32) - 0 : U32)), Nat.add(C, 32n), Equal.cong(U32, Nat, y => U32.to_nat(((cnt + 32) - y : U32)), U32.shln(U32.and(bp, 3), 3n), 0, hs), Equal.trans(Nat, U32.to_nat(((cnt + 32) - 0 : U32)), U32.to_nat(((U32.from_nat(C) + 32) - 0 : U32)), Nat.add(C, 32n), Equal.cong(U32, Nat, y => U32.to_nat(((y + 32) - 0 : U32)), cnt, U32.from_nat(C), Equal.sym(U32, U32.from_nat(C), cnt, Nt.hfl(cnt, C, hC))), Pk.eq.true(U32.to_nat(((U32.from_nat(C) + 32) - 0 : U32)), Nat.add(C, 32n), IB0(C, hC32))))
  +qz = Equal.trans(Nat, Nat.add(Nat.add(C, 32n), Nat.add(0n, 1n+Nat.sub(31n, C))), Nat.add(C, Nat.add(32n, 1n+Nat.sub(31n, C))), 64n, aas(C, 32n, Nat.add(0n, 1n+Nat.sub(31n, C))), Equal.trans(Nat, Nat.add(C, Nat.add(32n, 1n+Nat.sub(31n, C))), Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), 64n, Equal.cong(Nat, Nat, y => Nat.add(C, y), Nat.add(32n, 1n+Nat.sub(31n, C)), Nat.add(1n+Nat.sub(31n, C), 32n), Nt.add.comm(32n, 1n+Nat.sub(31n, C))), Equal.trans(Nat, Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), Nat.add(Nat.add(C, 1n+Nat.sub(31n, C)), 32n), 64n, Equal.sym(Nat, Nat.add(Nat.add(C, 1n+Nat.sub(31n, C)), 32n), Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), aas(C, 1n+Nat.sub(31n, C), 32n)), Equal.cong(Nat, Nat, y => Nat.add(y, 32n), Nat.add(C, 1n+Nat.sub(31n, C)), 32n, e1))))
  +q3 = Equal.trans(Nat, S.blen(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)))), Nat.add(S.blen(S.bitsn(C, buf)), S.blen(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)))), Nat.add(C, 32n), RB.app.len(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), Equal.trans(Nat, Nat.add(S.blen(S.bitsn(C, buf)), S.blen(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)))), Nat.add(C, S.blen(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)))), Nat.add(C, 32n), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)))), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf)), Equal.cong(Nat, Nat, y => Nat.add(C, y), S.blen(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), 32n, RB.bits.len(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)))))
  +ew = WB0(d, rs, Q, hq, hl)
  +hA = Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), byt(rs, E, Ob.dd(Q))), S.app(S.bitsn(C, buf), byt(rs, E, P)), V, Equal.cong(Nat, List<&2, Bool>, y => S.app(S.bitsn(C, buf), byt(rs, E, y)), Ob.dd(Q), P, Equal.sym(Nat, P, Ob.dd(Q), eP)), hV)
  +q6 = Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), byt(rs, E, Ob.dd(1n+Q))), S.app(S.bitsn(C, buf), S.app(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), byt(rs, E, Ob.dd(1n+Q)))), V, RB.app.assoc(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), byt(rs, E, Ob.dd(1n+Q))), Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.app(S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), byt(rs, E, Ob.dd(1n+Q)))), S.app(S.bitsn(C, buf), S.app(S.bbits(Rd.seg(4n, rs, Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q)))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), S.app(y, byt(rs, E, Ob.dd(1n+Q)))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), S.bbits(Rd.seg(4n, rs, Ob.dd(Q))), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(4n, rs, Ob.dd(Q))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n)), ew)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.app(S.bbits(Rd.seg(4n, rs, Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q)))), S.app(S.bitsn(C, buf), byt(rs, E, Ob.dd(Q))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.app(S.bbits(Rd.seg(4n, rs, Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q))), byt(rs, E, Ob.dd(Q)), Equal.sym(List<&2, Bool>, byt(rs, E, Ob.dd(Q)), S.app(S.bbits(Rd.seg(4n, rs, Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q))), byt.k(4n, rs, E, Ob.dd(Q), Nt.lt.k(4n, 4n+Ob.dd(Q), 1n+E, rm)))), hA)))
  +q9 = Equal.cong(Nat, Nat, y => Nat.add(y, 32n), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf))
  +q10 = Nt.lt.rw(S.blen(S.bitsn(C, buf)), C, 32n, RB.bits.len(C, buf), hC32)
  (Nt.lt.rw(U32.to_nat(U32.shrn(bp, 2n)), Q, Arr.AR.P2(d), hQ, hq), (Wn{1n+Q, Nat.add(C, 32n), Nat.add(0n, 1n+Nat.sub(31n, C)), Ob.dd(Q), 4n, S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 0n))), S.bitsn(C, buf)}, (q1, (q2, (qz, (q3, (q4, (q6, (hA, ({==}, (q9, q10)))))))))))

def IN1(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +V: List<&2, Bool>, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hzb: {U32.shrn(buf, C) == 0 : U32}, +hC32: {Nat.is_lt(C, 32n) == True{} : Bool}, +hV: {S.app(S.bitsn(C, buf), byt(rs, E, P)) == V : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}, +Q: Nat, +eP: {P == 1n+Ob.dd(Q) : Nat}, +hQ: {U32.to_nat(U32.shrn(bp, 2n)) == Q : Nat}, +hs: {U32.shln(U32.and(bp, 3), 3n) == 8 : U32}) -> Sigma<&2, &2, {Nat.is_lt(U32.to_nat(U32.shrn(bp, 2n)), Arr.AR.P2(d)) == True{} : Bool}, _ => WF(rs, E, (U32.shrn(bp, 2n) + 1 : U32), U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32))), ((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32), V)>:
  +rm = Equal.trans(Bool, Nat.is_lt(8n+1n+Ob.dd(Q), 1n+E), Nat.is_lt(8n+P, 1n+E), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(8n+y, 1n+E), 1n+Ob.dd(Q), P, Equal.sym(Nat, P, 1n+Ob.dd(Q), eP)), ROOM(rs, E, P, C, S.bitsn(C, buf), V, RB.bits.len(C, buf), Nt.lt.le2(C, 32n, 65n, hC32, {==}), hV, hR))
  +rq = Nt.lt.k(1n, 8n+Ob.dd(Q), 1n+E, rm)
  +hq = WR.q(d, h2, rs, hl, E, hEd, Q, rq)
  +e = Rd.add.sub(C, 31n, hC32)
  +e1 = Fb.e32(C, Nat.sub(31n, C), e)
  +h0 = Equal.trans(List<&2, Bool>, Fb.B64(buf, 0), S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, 0)), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.bitsn(32n, 0)), S.bitsn(32n, buf), S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), Equal.trans(List<&2, Bool>, S.bitsn(32n, buf), S.bitsn(Nat.add(C, 1n+Nat.sub(31n, C)), buf), S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), Equal.cong(Nat, List<&2, Bool>, y => S.bitsn(y, buf), 32n, Nat.add(C, 1n+Nat.sub(31n, C)), Equal.sym(Nat, Nat.add(C, 1n+Nat.sub(31n, C)), 32n, e1)), RB.hi(C, 1n+Nat.sub(31n, C), buf, hzb))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, 0)), S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.zeros(32n)), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), y), S.bitsn(32n, 0), S.zeros(32n), RB.bits0(32n)), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.zeros(32n)), S.app(S.bitsn(C, buf), S.app(S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n))), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), RB.app.assoc(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.app(S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n)), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n)), RB.zeros.add(1n+Nat.sub(31n, C), 32n)))))
  +rf = Fb.RFL(buf, 0, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), C, Nat.sub(31n, C), e, S.bitsn(C, buf), RB.bits.len(C, buf), h0)
  +ev = Fb.bits.shr(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n, 24n, {==})
  +q4 = Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), U32.to_nat(U32.shrn(bp, 2n)), Q, hQ), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C)))), Equal.cong(U32, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(y)), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(y))), U32.to_nat((31 - cnt : U32)))), U32.shln(U32.and(bp, 3), 3n), 8, hs), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), y)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), U32.to_nat((31 - cnt : U32)))), U32.to_nat(cnt), C, hC), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), y)), U32.to_nat((31 - cnt : U32)), Nat.sub(31n, C), Fb.s31(cnt, C, Nat.sub(31n, C), hC, e)), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C)))), rf, Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.app(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.zeros(8n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), y), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.app(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.zeros(8n)), ev), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.app(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.zeros(8n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(8n)), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(1n+Nat.sub(31n, C))), S.app(S.bitsn(C, buf), S.app(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.zeros(8n))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(8n)), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(8n)), S.app(S.bitsn(C, buf), S.app(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.zeros(8n))), RB.app.assoc(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.zeros(8n)))), Equal.trans(List<&2, Bool>, S.app(S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(8n)), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.app(S.zeros(8n), S.zeros(1n+Nat.sub(31n, C)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C)))), RB.app.assoc(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.zeros(8n), S.zeros(1n+Nat.sub(31n, C))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), y), S.app(S.zeros(8n), S.zeros(1n+Nat.sub(31n, C))), S.zeros(Nat.add(8n, 1n+Nat.sub(31n, C))), RB.zeros.add(8n, 1n+Nat.sub(31n, C)))))))))))
  +q1 = Lk.succ.ok(d, h2, U32.shrn(bp, 2n), Q, hQ, Nt.lelt(1n+Q, 1n+Ob.dd(Q), Lk.Bd(d), LEI(Q, d, h2, rs, hl, E, hEd, rq), Nt.lt.le2(1n+Ob.dd(Q), E, Lk.Bd(d), Nt.lt.k(6n, 1n+Ob.dd(Q), E, rq), Nt.lt.le1(E, Lk.Bd(d), hEd))))
  +q2 = Equal.trans(Nat, U32.to_nat(((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32)), U32.to_nat(((cnt + 32) - 8 : U32)), Nat.add(C, 24n), Equal.cong(U32, Nat, y => U32.to_nat(((cnt + 32) - y : U32)), U32.shln(U32.and(bp, 3), 3n), 8, hs), Equal.trans(Nat, U32.to_nat(((cnt + 32) - 8 : U32)), U32.to_nat(((U32.from_nat(C) + 32) - 8 : U32)), Nat.add(C, 24n), Equal.cong(U32, Nat, y => U32.to_nat(((y + 32) - 8 : U32)), cnt, U32.from_nat(C), Equal.sym(U32, U32.from_nat(C), cnt, Nt.hfl(cnt, C, hC))), Pk.eq.true(U32.to_nat(((U32.from_nat(C) + 32) - 8 : U32)), Nat.add(C, 24n), IB1(C, hC32))))
  +qz = Equal.trans(Nat, Nat.add(Nat.add(C, 24n), Nat.add(8n, 1n+Nat.sub(31n, C))), Nat.add(C, Nat.add(32n, 1n+Nat.sub(31n, C))), 64n, aas(C, 24n, Nat.add(8n, 1n+Nat.sub(31n, C))), Equal.trans(Nat, Nat.add(C, Nat.add(32n, 1n+Nat.sub(31n, C))), Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), 64n, Equal.cong(Nat, Nat, y => Nat.add(C, y), Nat.add(32n, 1n+Nat.sub(31n, C)), Nat.add(1n+Nat.sub(31n, C), 32n), Nt.add.comm(32n, 1n+Nat.sub(31n, C))), Equal.trans(Nat, Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), Nat.add(Nat.add(C, 1n+Nat.sub(31n, C)), 32n), 64n, Equal.sym(Nat, Nat.add(Nat.add(C, 1n+Nat.sub(31n, C)), 32n), Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), aas(C, 1n+Nat.sub(31n, C), 32n)), Equal.cong(Nat, Nat, y => Nat.add(y, 32n), Nat.add(C, 1n+Nat.sub(31n, C)), 32n, e1))))
  +q3 = Equal.trans(Nat, S.blen(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)))), Nat.add(S.blen(S.bitsn(C, buf)), S.blen(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)))), Nat.add(C, 24n), RB.app.len(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), Equal.trans(Nat, Nat.add(S.blen(S.bitsn(C, buf)), S.blen(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)))), Nat.add(C, S.blen(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)))), Nat.add(C, 24n), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)))), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf)), Equal.cong(Nat, Nat, y => Nat.add(C, y), S.blen(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), 24n, RB.bits.len(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)))))
  +ew = WB1(d, rs, Q, hq, hl)
  +hA = Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), byt(rs, E, 1n+Ob.dd(Q))), S.app(S.bitsn(C, buf), byt(rs, E, P)), V, Equal.cong(Nat, List<&2, Bool>, y => S.app(S.bitsn(C, buf), byt(rs, E, y)), 1n+Ob.dd(Q), P, Equal.sym(Nat, P, 1n+Ob.dd(Q), eP)), hV)
  +q6 = Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), byt(rs, E, Ob.dd(1n+Q))), S.app(S.bitsn(C, buf), S.app(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), byt(rs, E, Ob.dd(1n+Q)))), V, RB.app.assoc(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), byt(rs, E, Ob.dd(1n+Q))), Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.app(S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), byt(rs, E, Ob.dd(1n+Q)))), S.app(S.bitsn(C, buf), S.app(S.bbits(Rd.seg(3n, rs, 1n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q)))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), S.app(y, byt(rs, E, Ob.dd(1n+Q)))), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), S.bbits(Rd.seg(3n, rs, 1n+Ob.dd(Q))), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(3n, rs, 1n+Ob.dd(Q))), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n)), ew)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.app(S.bbits(Rd.seg(3n, rs, 1n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q)))), S.app(S.bitsn(C, buf), byt(rs, E, 1n+Ob.dd(Q))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.app(S.bbits(Rd.seg(3n, rs, 1n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q))), byt(rs, E, 1n+Ob.dd(Q)), Equal.sym(List<&2, Bool>, byt(rs, E, 1n+Ob.dd(Q)), S.app(S.bbits(Rd.seg(3n, rs, 1n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q))), byt.k(3n, rs, E, 1n+Ob.dd(Q), Nt.lt.k(5n, 4n+Ob.dd(Q), 1n+E, rm)))), hA)))
  +q9 = Equal.cong(Nat, Nat, y => Nat.add(y, 24n), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf))
  +q10 = Nt.lt.rw(S.blen(S.bitsn(C, buf)), C, 32n, RB.bits.len(C, buf), hC32)
  (Nt.lt.rw(U32.to_nat(U32.shrn(bp, 2n)), Q, Arr.AR.P2(d), hQ, hq), (Wn{1n+Q, Nat.add(C, 24n), Nat.add(8n, 1n+Nat.sub(31n, C)), 1n+Ob.dd(Q), 3n, S.app(S.bitsn(C, buf), S.bitsn(24n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 8n))), S.bitsn(C, buf)}, (q1, (q2, (qz, (q3, (q4, (q6, (hA, ({==}, (q9, q10)))))))))))

def IN2(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +V: List<&2, Bool>, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hzb: {U32.shrn(buf, C) == 0 : U32}, +hC32: {Nat.is_lt(C, 32n) == True{} : Bool}, +hV: {S.app(S.bitsn(C, buf), byt(rs, E, P)) == V : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}, +Q: Nat, +eP: {P == 2n+Ob.dd(Q) : Nat}, +hQ: {U32.to_nat(U32.shrn(bp, 2n)) == Q : Nat}, +hs: {U32.shln(U32.and(bp, 3), 3n) == 16 : U32}) -> Sigma<&2, &2, {Nat.is_lt(U32.to_nat(U32.shrn(bp, 2n)), Arr.AR.P2(d)) == True{} : Bool}, _ => WF(rs, E, (U32.shrn(bp, 2n) + 1 : U32), U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32))), ((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32), V)>:
  +rm = Equal.trans(Bool, Nat.is_lt(8n+2n+Ob.dd(Q), 1n+E), Nat.is_lt(8n+P, 1n+E), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(8n+y, 1n+E), 2n+Ob.dd(Q), P, Equal.sym(Nat, P, 2n+Ob.dd(Q), eP)), ROOM(rs, E, P, C, S.bitsn(C, buf), V, RB.bits.len(C, buf), Nt.lt.le2(C, 32n, 65n, hC32, {==}), hV, hR))
  +rq = Nt.lt.k(2n, 8n+Ob.dd(Q), 1n+E, rm)
  +hq = WR.q(d, h2, rs, hl, E, hEd, Q, rq)
  +e = Rd.add.sub(C, 31n, hC32)
  +e1 = Fb.e32(C, Nat.sub(31n, C), e)
  +h0 = Equal.trans(List<&2, Bool>, Fb.B64(buf, 0), S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, 0)), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.bitsn(32n, 0)), S.bitsn(32n, buf), S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), Equal.trans(List<&2, Bool>, S.bitsn(32n, buf), S.bitsn(Nat.add(C, 1n+Nat.sub(31n, C)), buf), S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), Equal.cong(Nat, List<&2, Bool>, y => S.bitsn(y, buf), 32n, Nat.add(C, 1n+Nat.sub(31n, C)), Equal.sym(Nat, Nat.add(C, 1n+Nat.sub(31n, C)), 32n, e1)), RB.hi(C, 1n+Nat.sub(31n, C), buf, hzb))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, 0)), S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.zeros(32n)), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), y), S.bitsn(32n, 0), S.zeros(32n), RB.bits0(32n)), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.zeros(32n)), S.app(S.bitsn(C, buf), S.app(S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n))), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), RB.app.assoc(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.app(S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n)), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n)), RB.zeros.add(1n+Nat.sub(31n, C), 32n)))))
  +rf = Fb.RFL(buf, 0, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), C, Nat.sub(31n, C), e, S.bitsn(C, buf), RB.bits.len(C, buf), h0)
  +ev = Fb.bits.shr(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n, 16n, {==})
  +q4 = Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), U32.to_nat(U32.shrn(bp, 2n)), Q, hQ), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C)))), Equal.cong(U32, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(y)), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(y))), U32.to_nat((31 - cnt : U32)))), U32.shln(U32.and(bp, 3), 3n), 16, hs), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), y)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), U32.to_nat((31 - cnt : U32)))), U32.to_nat(cnt), C, hC), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), y)), U32.to_nat((31 - cnt : U32)), Nat.sub(31n, C), Fb.s31(cnt, C, Nat.sub(31n, C), hC, e)), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C)))), rf, Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.app(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.zeros(16n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), y), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.app(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.zeros(16n)), ev), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.app(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.zeros(16n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(16n)), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(1n+Nat.sub(31n, C))), S.app(S.bitsn(C, buf), S.app(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.zeros(16n))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(16n)), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(16n)), S.app(S.bitsn(C, buf), S.app(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.zeros(16n))), RB.app.assoc(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.zeros(16n)))), Equal.trans(List<&2, Bool>, S.app(S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(16n)), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.app(S.zeros(16n), S.zeros(1n+Nat.sub(31n, C)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C)))), RB.app.assoc(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.zeros(16n), S.zeros(1n+Nat.sub(31n, C))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), y), S.app(S.zeros(16n), S.zeros(1n+Nat.sub(31n, C))), S.zeros(Nat.add(16n, 1n+Nat.sub(31n, C))), RB.zeros.add(16n, 1n+Nat.sub(31n, C)))))))))))
  +q1 = Lk.succ.ok(d, h2, U32.shrn(bp, 2n), Q, hQ, Nt.lelt(1n+Q, 1n+Ob.dd(Q), Lk.Bd(d), LEI(Q, d, h2, rs, hl, E, hEd, rq), Nt.lt.le2(1n+Ob.dd(Q), E, Lk.Bd(d), Nt.lt.k(6n, 1n+Ob.dd(Q), E, rq), Nt.lt.le1(E, Lk.Bd(d), hEd))))
  +q2 = Equal.trans(Nat, U32.to_nat(((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32)), U32.to_nat(((cnt + 32) - 16 : U32)), Nat.add(C, 16n), Equal.cong(U32, Nat, y => U32.to_nat(((cnt + 32) - y : U32)), U32.shln(U32.and(bp, 3), 3n), 16, hs), Equal.trans(Nat, U32.to_nat(((cnt + 32) - 16 : U32)), U32.to_nat(((U32.from_nat(C) + 32) - 16 : U32)), Nat.add(C, 16n), Equal.cong(U32, Nat, y => U32.to_nat(((y + 32) - 16 : U32)), cnt, U32.from_nat(C), Equal.sym(U32, U32.from_nat(C), cnt, Nt.hfl(cnt, C, hC))), Pk.eq.true(U32.to_nat(((U32.from_nat(C) + 32) - 16 : U32)), Nat.add(C, 16n), IB2(C, hC32))))
  +qz = Equal.trans(Nat, Nat.add(Nat.add(C, 16n), Nat.add(16n, 1n+Nat.sub(31n, C))), Nat.add(C, Nat.add(32n, 1n+Nat.sub(31n, C))), 64n, aas(C, 16n, Nat.add(16n, 1n+Nat.sub(31n, C))), Equal.trans(Nat, Nat.add(C, Nat.add(32n, 1n+Nat.sub(31n, C))), Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), 64n, Equal.cong(Nat, Nat, y => Nat.add(C, y), Nat.add(32n, 1n+Nat.sub(31n, C)), Nat.add(1n+Nat.sub(31n, C), 32n), Nt.add.comm(32n, 1n+Nat.sub(31n, C))), Equal.trans(Nat, Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), Nat.add(Nat.add(C, 1n+Nat.sub(31n, C)), 32n), 64n, Equal.sym(Nat, Nat.add(Nat.add(C, 1n+Nat.sub(31n, C)), 32n), Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), aas(C, 1n+Nat.sub(31n, C), 32n)), Equal.cong(Nat, Nat, y => Nat.add(y, 32n), Nat.add(C, 1n+Nat.sub(31n, C)), 32n, e1))))
  +q3 = Equal.trans(Nat, S.blen(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)))), Nat.add(S.blen(S.bitsn(C, buf)), S.blen(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)))), Nat.add(C, 16n), RB.app.len(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), Equal.trans(Nat, Nat.add(S.blen(S.bitsn(C, buf)), S.blen(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)))), Nat.add(C, S.blen(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)))), Nat.add(C, 16n), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)))), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf)), Equal.cong(Nat, Nat, y => Nat.add(C, y), S.blen(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), 16n, RB.bits.len(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)))))
  +ew = WB2(d, rs, Q, hq, hl)
  +hA = Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), byt(rs, E, 2n+Ob.dd(Q))), S.app(S.bitsn(C, buf), byt(rs, E, P)), V, Equal.cong(Nat, List<&2, Bool>, y => S.app(S.bitsn(C, buf), byt(rs, E, y)), 2n+Ob.dd(Q), P, Equal.sym(Nat, P, 2n+Ob.dd(Q), eP)), hV)
  +q6 = Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), byt(rs, E, Ob.dd(1n+Q))), S.app(S.bitsn(C, buf), S.app(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), byt(rs, E, Ob.dd(1n+Q)))), V, RB.app.assoc(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), byt(rs, E, Ob.dd(1n+Q))), Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.app(S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), byt(rs, E, Ob.dd(1n+Q)))), S.app(S.bitsn(C, buf), S.app(S.bbits(Rd.seg(2n, rs, 2n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q)))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), S.app(y, byt(rs, E, Ob.dd(1n+Q)))), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), S.bbits(Rd.seg(2n, rs, 2n+Ob.dd(Q))), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(2n, rs, 2n+Ob.dd(Q))), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n)), ew)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.app(S.bbits(Rd.seg(2n, rs, 2n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q)))), S.app(S.bitsn(C, buf), byt(rs, E, 2n+Ob.dd(Q))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.app(S.bbits(Rd.seg(2n, rs, 2n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q))), byt(rs, E, 2n+Ob.dd(Q)), Equal.sym(List<&2, Bool>, byt(rs, E, 2n+Ob.dd(Q)), S.app(S.bbits(Rd.seg(2n, rs, 2n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q))), byt.k(2n, rs, E, 2n+Ob.dd(Q), Nt.lt.k(6n, 4n+Ob.dd(Q), 1n+E, rm)))), hA)))
  +q9 = Equal.cong(Nat, Nat, y => Nat.add(y, 16n), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf))
  +q10 = Nt.lt.rw(S.blen(S.bitsn(C, buf)), C, 32n, RB.bits.len(C, buf), hC32)
  (Nt.lt.rw(U32.to_nat(U32.shrn(bp, 2n)), Q, Arr.AR.P2(d), hQ, hq), (Wn{1n+Q, Nat.add(C, 16n), Nat.add(16n, 1n+Nat.sub(31n, C)), 2n+Ob.dd(Q), 2n, S.app(S.bitsn(C, buf), S.bitsn(16n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 16n))), S.bitsn(C, buf)}, (q1, (q2, (qz, (q3, (q4, (q6, (hA, ({==}, (q9, q10)))))))))))

def IN3(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +V: List<&2, Bool>, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hzb: {U32.shrn(buf, C) == 0 : U32}, +hC32: {Nat.is_lt(C, 32n) == True{} : Bool}, +hV: {S.app(S.bitsn(C, buf), byt(rs, E, P)) == V : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}, +Q: Nat, +eP: {P == 3n+Ob.dd(Q) : Nat}, +hQ: {U32.to_nat(U32.shrn(bp, 2n)) == Q : Nat}, +hs: {U32.shln(U32.and(bp, 3), 3n) == 24 : U32}) -> Sigma<&2, &2, {Nat.is_lt(U32.to_nat(U32.shrn(bp, 2n)), Arr.AR.P2(d)) == True{} : Bool}, _ => WF(rs, E, (U32.shrn(bp, 2n) + 1 : U32), U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32))), ((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32), V)>:
  +rm = Equal.trans(Bool, Nat.is_lt(8n+3n+Ob.dd(Q), 1n+E), Nat.is_lt(8n+P, 1n+E), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(8n+y, 1n+E), 3n+Ob.dd(Q), P, Equal.sym(Nat, P, 3n+Ob.dd(Q), eP)), ROOM(rs, E, P, C, S.bitsn(C, buf), V, RB.bits.len(C, buf), Nt.lt.le2(C, 32n, 65n, hC32, {==}), hV, hR))
  +rq = Nt.lt.k(3n, 8n+Ob.dd(Q), 1n+E, rm)
  +hq = WR.q(d, h2, rs, hl, E, hEd, Q, rq)
  +e = Rd.add.sub(C, 31n, hC32)
  +e1 = Fb.e32(C, Nat.sub(31n, C), e)
  +h0 = Equal.trans(List<&2, Bool>, Fb.B64(buf, 0), S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, 0)), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.bitsn(32n, 0)), S.bitsn(32n, buf), S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), Equal.trans(List<&2, Bool>, S.bitsn(32n, buf), S.bitsn(Nat.add(C, 1n+Nat.sub(31n, C)), buf), S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), Equal.cong(Nat, List<&2, Bool>, y => S.bitsn(y, buf), 32n, Nat.add(C, 1n+Nat.sub(31n, C)), Equal.sym(Nat, Nat.add(C, 1n+Nat.sub(31n, C)), 32n, e1)), RB.hi(C, 1n+Nat.sub(31n, C), buf, hzb))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, 0)), S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.zeros(32n)), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), y), S.bitsn(32n, 0), S.zeros(32n), RB.bits0(32n)), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C))), S.zeros(32n)), S.app(S.bitsn(C, buf), S.app(S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n))), S.app(S.bitsn(C, buf), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n))), RB.app.assoc(S.bitsn(C, buf), S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.app(S.zeros(1n+Nat.sub(31n, C)), S.zeros(32n)), S.zeros(Nat.add(1n+Nat.sub(31n, C), 32n)), RB.zeros.add(1n+Nat.sub(31n, C), 32n)))))
  +rf = Fb.RFL(buf, 0, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), C, Nat.sub(31n, C), e, S.bitsn(C, buf), RB.bits.len(C, buf), h0)
  +ev = Fb.bits.shr(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n, 8n, {==})
  +q4 = Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), y), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), U32.to_nat(U32.shrn(bp, 2n)), Q, hQ), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C)))), Equal.cong(U32, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(y)), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), U32.to_nat(y))), U32.to_nat((31 - cnt : U32)))), U32.shln(U32.and(bp, 3), 3n), 24, hs), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), U32.to_nat((31 - cnt : U32)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), y)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), U32.to_nat((31 - cnt : U32)))), U32.to_nat(cnt), C, hC), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), U32.to_nat((31 - cnt : U32)))), Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C)))), Equal.cong(Nat, List<&2, Bool>, y => Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), y)), U32.to_nat((31 - cnt : U32)), Nat.sub(31n, C), Fb.s31(cnt, C, Nat.sub(31n, C), hC, e)), Equal.trans(List<&2, Bool>, Fb.B64(U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n), C)), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C)))), rf, Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), S.zeros(24n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), y), S.zeros(1n+Nat.sub(31n, C))), S.bitsn(32n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), S.zeros(24n)), ev), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), S.zeros(24n))), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(24n)), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(1n+Nat.sub(31n, C))), S.app(S.bitsn(C, buf), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), S.zeros(24n))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(24n)), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(24n)), S.app(S.bitsn(C, buf), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), S.zeros(24n))), RB.app.assoc(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), S.zeros(24n)))), Equal.trans(List<&2, Bool>, S.app(S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(24n)), S.zeros(1n+Nat.sub(31n, C))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.app(S.zeros(24n), S.zeros(1n+Nat.sub(31n, C)))), S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C)))), RB.app.assoc(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.zeros(24n), S.zeros(1n+Nat.sub(31n, C))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), y), S.app(S.zeros(24n), S.zeros(1n+Nat.sub(31n, C))), S.zeros(Nat.add(24n, 1n+Nat.sub(31n, C))), RB.zeros.add(24n, 1n+Nat.sub(31n, C)))))))))))
  +q1 = Lk.succ.ok(d, h2, U32.shrn(bp, 2n), Q, hQ, Nt.lelt(1n+Q, 1n+Ob.dd(Q), Lk.Bd(d), LEI(Q, d, h2, rs, hl, E, hEd, rq), Nt.lt.le2(1n+Ob.dd(Q), E, Lk.Bd(d), Nt.lt.k(6n, 1n+Ob.dd(Q), E, rq), Nt.lt.le1(E, Lk.Bd(d), hEd))))
  +q2 = Equal.trans(Nat, U32.to_nat(((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32)), U32.to_nat(((cnt + 32) - 24 : U32)), Nat.add(C, 8n), Equal.cong(U32, Nat, y => U32.to_nat(((cnt + 32) - y : U32)), U32.shln(U32.and(bp, 3), 3n), 24, hs), Equal.trans(Nat, U32.to_nat(((cnt + 32) - 24 : U32)), U32.to_nat(((U32.from_nat(C) + 32) - 24 : U32)), Nat.add(C, 8n), Equal.cong(U32, Nat, y => U32.to_nat(((y + 32) - 24 : U32)), cnt, U32.from_nat(C), Equal.sym(U32, U32.from_nat(C), cnt, Nt.hfl(cnt, C, hC))), Pk.eq.true(U32.to_nat(((U32.from_nat(C) + 32) - 24 : U32)), Nat.add(C, 8n), IB3(C, hC32))))
  +qz = Equal.trans(Nat, Nat.add(Nat.add(C, 8n), Nat.add(24n, 1n+Nat.sub(31n, C))), Nat.add(C, Nat.add(32n, 1n+Nat.sub(31n, C))), 64n, aas(C, 8n, Nat.add(24n, 1n+Nat.sub(31n, C))), Equal.trans(Nat, Nat.add(C, Nat.add(32n, 1n+Nat.sub(31n, C))), Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), 64n, Equal.cong(Nat, Nat, y => Nat.add(C, y), Nat.add(32n, 1n+Nat.sub(31n, C)), Nat.add(1n+Nat.sub(31n, C), 32n), Nt.add.comm(32n, 1n+Nat.sub(31n, C))), Equal.trans(Nat, Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), Nat.add(Nat.add(C, 1n+Nat.sub(31n, C)), 32n), 64n, Equal.sym(Nat, Nat.add(Nat.add(C, 1n+Nat.sub(31n, C)), 32n), Nat.add(C, Nat.add(1n+Nat.sub(31n, C), 32n)), aas(C, 1n+Nat.sub(31n, C), 32n)), Equal.cong(Nat, Nat, y => Nat.add(y, 32n), Nat.add(C, 1n+Nat.sub(31n, C)), 32n, e1))))
  +q3 = Equal.trans(Nat, S.blen(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)))), Nat.add(S.blen(S.bitsn(C, buf)), S.blen(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)))), Nat.add(C, 8n), RB.app.len(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), Equal.trans(Nat, Nat.add(S.blen(S.bitsn(C, buf)), S.blen(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)))), Nat.add(C, S.blen(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)))), Nat.add(C, 8n), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)))), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf)), Equal.cong(Nat, Nat, y => Nat.add(C, y), S.blen(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), 8n, RB.bits.len(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)))))
  +ew = WB3(d, rs, Q, hq, hl)
  +hA = Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), byt(rs, E, 3n+Ob.dd(Q))), S.app(S.bitsn(C, buf), byt(rs, E, P)), V, Equal.cong(Nat, List<&2, Bool>, y => S.app(S.bitsn(C, buf), byt(rs, E, y)), 3n+Ob.dd(Q), P, Equal.sym(Nat, P, 3n+Ob.dd(Q), eP)), hV)
  +q6 = Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), byt(rs, E, Ob.dd(1n+Q))), S.app(S.bitsn(C, buf), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), byt(rs, E, Ob.dd(1n+Q)))), V, RB.app.assoc(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), byt(rs, E, Ob.dd(1n+Q))), Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.app(S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), byt(rs, E, Ob.dd(1n+Q)))), S.app(S.bitsn(C, buf), S.app(S.bbits(Rd.seg(1n, rs, 3n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q)))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), S.app(y, byt(rs, E, Ob.dd(1n+Q)))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), S.bbits(Rd.seg(1n, rs, 3n+Ob.dd(Q))), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(1n, rs, 3n+Ob.dd(Q))), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n)), ew)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.app(S.bbits(Rd.seg(1n, rs, 3n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q)))), S.app(S.bitsn(C, buf), byt(rs, E, 3n+Ob.dd(Q))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.app(S.bbits(Rd.seg(1n, rs, 3n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q))), byt(rs, E, 3n+Ob.dd(Q)), Equal.sym(List<&2, Bool>, byt(rs, E, 3n+Ob.dd(Q)), S.app(S.bbits(Rd.seg(1n, rs, 3n+Ob.dd(Q))), byt(rs, E, Ob.dd(1n+Q))), byt.k(1n, rs, E, 3n+Ob.dd(Q), Nt.lt.k(7n, 4n+Ob.dd(Q), 1n+E, rm)))), hA)))
  +q9 = Equal.cong(Nat, Nat, y => Nat.add(y, 8n), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf))
  +q10 = Nt.lt.rw(S.blen(S.bitsn(C, buf)), C, 32n, RB.bits.len(C, buf), hC32)
  (Nt.lt.rw(U32.to_nat(U32.shrn(bp, 2n)), Q, Arr.AR.P2(d), hQ, hq), (Wn{1n+Q, Nat.add(C, 8n), Nat.add(24n, 1n+Nat.sub(31n, C)), 3n+Ob.dd(Q), 1n, S.app(S.bitsn(C, buf), S.bitsn(8n, U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), Q), 24n))), S.bitsn(C, buf)}, (q1, (q2, (qz, (q3, (q4, (q6, (hA, ({==}, (q9, q10)))))))))))

def IN.c(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +V: List<&2, Bool>, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hzb: {U32.shrn(buf, C) == 0 : U32}, +hC32: {Nat.is_lt(C, 32n) == True{} : Bool}, +hV: {S.app(S.bitsn(C, buf), byt(rs, E, P)) == V : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}, +Q: Nat, +c: Nat, +hc: {Nat.is_lt(c, 4n) == True{} : Bool}, +eP: {P == Nat.add(c, Ob.dd(Q)) : Nat}, +hQ: {U32.to_nat(U32.shrn(bp, 2n)) == Q : Nat}, +hs: {U32.shln(U32.and(bp, 3), 3n) == U32.shln(Pk.c4(c), 3n) : U32}) -> Sigma<&2, &2, {Nat.is_lt(U32.to_nat(U32.shrn(bp, 2n)), Arr.AR.P2(d)) == True{} : Bool}, _ => WF(rs, E, (U32.shrn(bp, 2n) + 1 : U32), U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32))), ((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32), V)>:
  match c:
    case 0n:
      IN0(d, h2, rs, hl, E, hEd, bp, buf, cnt, P, C, V, hP, hC, hzb, hC32, hV, hR, Q, eP, hQ, hs)
    case 1n:
      IN1(d, h2, rs, hl, E, hEd, bp, buf, cnt, P, C, V, hP, hC, hzb, hC32, hV, hR, Q, eP, hQ, hs)
    case 2n:
      IN2(d, h2, rs, hl, E, hEd, bp, buf, cnt, P, C, V, hP, hC, hzb, hC32, hV, hR, Q, eP, hQ, hs)
    case 3n:
      IN3(d, h2, rs, hl, E, hEd, bp, buf, cnt, P, C, V, hP, hC, hzb, hC32, hV, hR, Q, eP, hQ, hs)
    case 4n+(+k):
      Pk.lt4.no(Sigma<&2, &2, {Nat.is_lt(U32.to_nat(U32.shrn(bp, 2n)), Arr.AR.P2(d)) == True{} : Bool}, _ => WF(rs, E, (U32.shrn(bp, 2n) + 1 : U32), U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32))), ((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32), V)>, k, hc)

# Exported: the loop's reader from a plain one with fewer than 32 bits:
# the rest of the input word its byte is in comes in
def IN(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +V: List<&2, Bool>, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hzb: {U32.shrn(buf, C) == 0 : U32}, +hC32: {Nat.is_lt(C, 32n) == True{} : Bool}, +hV: {S.app(S.bitsn(C, buf), byt(rs, E, P)) == V : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}) -> Sigma<&2, &2, {Nat.is_lt(U32.to_nat(U32.shrn(bp, 2n)), Arr.AR.P2(d)) == True{} : Bool}, _ => WF(rs, E, (U32.shrn(bp, 2n) + 1 : U32), U32.or(buf, U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n))), U32.to_nat(cnt))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.shrn(bp, 2n))), U32.to_nat(U32.shln(U32.and(bp, 3), 3n)))), U32.to_nat((31 - cnt : U32))), ((cnt + 32) - U32.shln(U32.and(bp, 3), 3n) : U32), V)>:
  IN.c(d, h2, rs, hl, E, hEd, bp, buf, cnt, P, C, V, hP, hC, hzb, hC32, hV, hR, Pk.q4(P), Pk.r4(P), Pk.r4.lt(P), Ob.dec4(P), Equal.trans(Nat, U32.to_nat(U32.shrn(bp, 2n)), Pk.q4(U32.to_nat(bp)), Pk.q4(P), Pk.idx.q(bp), Equal.cong(Nat, Nat, y => Pk.q4(y), U32.to_nat(bp), P, hP)), Equal.cong(U32, U32, y => U32.shln(y, 3n), U32.and(bp, 3), Pk.c4(Pk.r4(P)), Equal.trans(U32, U32.and(bp, 3), Pk.c4(Pk.r4(U32.to_nat(bp))), Pk.c4(Pk.r4(P)), Pk.idx.r(bp), Equal.cong(Nat, U32, y => Pk.c4(Pk.r4(y)), U32.to_nat(bp), P, hP))))

# Back to a plain reader
# ----------------------

def e8.mono(+j: Nat, +K: Nat, +h: {Nat.is_lt(j, K) == True{} : Bool}) -> {Nat.is_lt(8n+Rd.e8(j), 1n+Rd.e8(K)) == True{} : Bool}:
  match j K:
    case 0n 0n:
      Nt.clash.ft({Nat.is_lt(8n, 1n) == True{} : Bool}, h)
    case 1n+(+a) 0n:
      Nt.clash.ft({Nat.is_lt(16n+Rd.e8(a), 1n) == True{} : Bool}, h)
    case 0n 1n+(+k):
      {==}
    case 1n+(+a) 1n+(+k):
      e8.mono(a, k, h)

def e8.add(a: Nat, +b: Nat) -> {Rd.e8(Nat.add(a, b)) == Nat.add(Rd.e8(a), Rd.e8(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, y => 8n+y, Rd.e8(Nat.add(p, b)), Nat.add(Rd.e8(p), Rd.e8(b)), e8.add(p, b))

def ORK(+K: Nat, +R: Nat, +j: Nat, +h: {Nat.is_lt(j, K) == True{} : Bool}, +f: {Bool.or(Nat.is_eq(K, 0n), Nat.is_lt(23n, R)) == True{} : Bool}) -> {Nat.is_lt(23n, R) == True{} : Bool}:
  match K:
    case 0n:
      Nt.nolt0({Nat.is_lt(23n, R) == True{} : Bool}, j, h)
    case 1n+(+k):
      f

# the bytes given back are among those that came from the input
def KLE(c: Bool, +a: Nat, +j: Nat, +K: Nat, +R: Nat, +B: Nat, +ha: {Nat.is_lt(a, 32n) == True{} : Bool}, +hB: {Nat.add(a, Rd.e8(j)) == B : Nat}, +f2: {Nat.add(R, Rd.e8(K)) == B : Nat}, +f3: {Bool.or(Nat.is_eq(K, 0n), Nat.is_lt(23n, R)) == True{} : Bool}, +e: {Nat.is_lt(j, K) == c : Bool}) -> {Nat.is_lt(j, K) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      +h1 = Nt.lt.add2(a, 32n, Rd.e8(j), Rd.e8(j), ha, Nt.le.refl(Rd.e8(j)))
      +h2 = Nt.add.le(24n, 8n+Rd.e8(j), R, Rd.e8(K), ORK(K, R, j, e, f3), e8.mono(j, K, e))
      +h3 = Nt.lt.le2(Nat.add(a, Rd.e8(j)), Nat.add(32n, Rd.e8(j)), Nat.add(R, Rd.e8(K)), h1, h2)
      +h4 = Equal.trans(Bool, Nat.is_lt(B, B), Nat.is_lt(Nat.add(a, Rd.e8(j)), B), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, B), B, Nat.add(a, Rd.e8(j)), Equal.sym(Nat, Nat.add(a, Rd.e8(j)), B, hB)), Equal.trans(Bool, Nat.is_lt(Nat.add(a, Rd.e8(j)), B), Nat.is_lt(Nat.add(a, Rd.e8(j)), Nat.add(R, Rd.e8(K))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(a, Rd.e8(j)), y), B, Nat.add(R, Rd.e8(K)), Equal.sym(Nat, Nat.add(R, Rd.e8(K)), B, f2)), h3))
      Arr.C1.Bool.clash.tf({Nat.is_lt(j, K) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(B, B), False{}, Equal.sym(Bool, Nat.is_lt(B, B), True{}, h4), Pk.lt.irrefl(B)))

# R low bits of v, as a word
def MKB(+v: U32, +R: Nat, +Q: Nat, +e: {Nat.add(R, Q) == 32n : Nat}) -> {S.bitsn(32n, U32.and(v, Rd.mask(R))) == S.app(S.bitsn(R, v), S.zeros(Q)) : List<&2, Bool>}:
  +hR = Nt.lt.le2(R, 33n, 33n, Nt.le.rwb(R, Nat.add(R, Q), 32n, e, Nt.le.addr(R, Q)), {==})
  +eQ = sub.of(R, Q, 32n, e)
  +mk = Equal.trans(List<&2, Bool>, S.bitsn(32n, Rd.mask(R)), S.app(RB.ones(R), S.zeros(Nat.sub(32n, R))), S.app(RB.ones(R), S.zeros(Q)), RBeq.ok(S.bitsn(32n, Rd.mask(R)), S.app(RB.ones(R), S.zeros(Nat.sub(32n, R))), MK(R, hR)), Equal.cong(Nat, List<&2, Bool>, y => S.app(RB.ones(R), S.zeros(y)), Nat.sub(32n, R), Q, Equal.sym(Nat, Q, Nat.sub(32n, R), eQ)))
  +lv = RB.bits.len(R, v)
  +lh = RB.bits.len(Q, U32.shrn(v, R))
  Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(v, Rd.mask(R))), RB.zand(S.bitsn(32n, v), S.bitsn(32n, Rd.mask(R))), S.app(S.bitsn(R, v), S.zeros(Q)), RB.bits.and(32n, v, Rd.mask(R)), Equal.trans(List<&2, Bool>, RB.zand(S.bitsn(32n, v), S.bitsn(32n, Rd.mask(R))), RB.zand(S.bitsn(32n, v), S.app(RB.ones(R), S.zeros(Q))), S.app(S.bitsn(R, v), S.zeros(Q)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => RB.zand(S.bitsn(32n, v), y), S.bitsn(32n, Rd.mask(R)), S.app(RB.ones(R), S.zeros(Q)), mk), Equal.trans(List<&2, Bool>, RB.zand(S.bitsn(32n, v), S.app(RB.ones(R), S.zeros(Q))), RB.zand(S.app(S.bitsn(R, v), S.bitsn(Q, U32.shrn(v, R))), S.app(RB.ones(R), S.zeros(Q))), S.app(S.bitsn(R, v), S.zeros(Q)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => RB.zand(y, S.app(RB.ones(R), S.zeros(Q))), S.bitsn(32n, v), S.app(S.bitsn(R, v), S.bitsn(Q, U32.shrn(v, R))), Fb.sp32(v, R, Q, e)), Equal.trans(List<&2, Bool>, RB.zand(S.app(S.bitsn(R, v), S.bitsn(Q, U32.shrn(v, R))), S.app(RB.ones(R), S.zeros(Q))), RB.zand(S.app(S.bitsn(R, v), S.bitsn(Q, U32.shrn(v, R))), S.app(RB.ones(S.blen(S.bitsn(R, v))), S.zeros(Q))), S.app(S.bitsn(R, v), S.zeros(Q)), Equal.cong(Nat, List<&2, Bool>, y => RB.zand(S.app(S.bitsn(R, v), S.bitsn(Q, U32.shrn(v, R))), S.app(RB.ones(y), S.zeros(Q))), R, S.blen(S.bitsn(R, v)), Equal.sym(Nat, S.blen(S.bitsn(R, v)), R, lv)), Equal.trans(List<&2, Bool>, RB.zand(S.app(S.bitsn(R, v), S.bitsn(Q, U32.shrn(v, R))), S.app(RB.ones(S.blen(S.bitsn(R, v))), S.zeros(Q))), S.app(S.bitsn(R, v), RB.zand(S.bitsn(Q, U32.shrn(v, R)), S.zeros(Q))), S.app(S.bitsn(R, v), S.zeros(Q)), RB.zand.ones(S.bitsn(R, v), S.bitsn(Q, U32.shrn(v, R)), S.zeros(Q)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(R, v), RB.zand(S.bitsn(Q, U32.shrn(v, R)), S.zeros(Q))), S.app(S.bitsn(R, v), RB.zand(S.bitsn(Q, U32.shrn(v, R)), S.zeros(S.blen(S.bitsn(Q, U32.shrn(v, R)))))), S.app(S.bitsn(R, v), S.zeros(Q)), Equal.cong(Nat, List<&2, Bool>, y => S.app(S.bitsn(R, v), RB.zand(S.bitsn(Q, U32.shrn(v, R)), S.zeros(y))), Q, S.blen(S.bitsn(Q, U32.shrn(v, R))), Equal.sym(Nat, S.blen(S.bitsn(Q, U32.shrn(v, R))), Q, lh)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(R, v), RB.zand(S.bitsn(Q, U32.shrn(v, R)), S.zeros(S.blen(S.bitsn(Q, U32.shrn(v, R)))))), S.app(S.bitsn(R, v), S.zeros(S.blen(S.bitsn(Q, U32.shrn(v, R))))), S.app(S.bitsn(R, v), S.zeros(Q)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(R, v), y), RB.zand(S.bitsn(Q, U32.shrn(v, R)), S.zeros(S.blen(S.bitsn(Q, U32.shrn(v, R))))), S.zeros(S.blen(S.bitsn(Q, U32.shrn(v, R)))), RB.zand.zeros(S.bitsn(Q, U32.shrn(v, R)))), Equal.cong(Nat, List<&2, Bool>, y => S.app(S.bitsn(R, v), S.zeros(y)), S.blen(S.bitsn(Q, U32.shrn(v, R))), Q, lh))))))))

def MKL(+v: U32, +R: Nat, +Q: Nat, +e: {Nat.add(R, Q) == 32n : Nat}) -> {S.bitsn(R, U32.and(v, Rd.mask(R))) == S.bitsn(R, v) : List<&2, Bool>}:
  RB.cancel.l(S.bitsn(R, U32.and(v, Rd.mask(R))), S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R)), S.bitsn(R, v), S.zeros(Q), Equal.trans(Nat, S.blen(S.bitsn(R, U32.and(v, Rd.mask(R)))), R, S.blen(S.bitsn(R, v)), RB.bits.len(R, U32.and(v, Rd.mask(R))), Equal.sym(Nat, S.blen(S.bitsn(R, v)), R, RB.bits.len(R, v))), Equal.trans(List<&2, Bool>, S.app(S.bitsn(R, U32.and(v, Rd.mask(R))), S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R))), S.bitsn(32n, U32.and(v, Rd.mask(R))), S.app(S.bitsn(R, v), S.zeros(Q)), Equal.sym(List<&2, Bool>, S.bitsn(32n, U32.and(v, Rd.mask(R))), S.app(S.bitsn(R, U32.and(v, Rd.mask(R))), S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R))), Fb.sp32(U32.and(v, Rd.mask(R)), R, Q, e)), MKB(v, R, Q, e)))

def MKZ(+v: U32, +R: Nat, +Q: Nat, +e: {Nat.add(R, Q) == 32n : Nat}) -> {U32.shrn(U32.and(v, Rd.mask(R)), R) == 0 : U32}:
  +hh = RB.cancel.r(S.bitsn(R, U32.and(v, Rd.mask(R))), S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R)), S.bitsn(R, v), S.zeros(Q), Equal.trans(Nat, S.blen(S.bitsn(R, U32.and(v, Rd.mask(R)))), R, S.blen(S.bitsn(R, v)), RB.bits.len(R, U32.and(v, Rd.mask(R))), Equal.sym(Nat, S.blen(S.bitsn(R, v)), R, RB.bits.len(R, v))), Equal.trans(List<&2, Bool>, S.app(S.bitsn(R, U32.and(v, Rd.mask(R))), S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R))), S.bitsn(32n, U32.and(v, Rd.mask(R))), S.app(S.bitsn(R, v), S.zeros(Q)), Equal.sym(List<&2, Bool>, S.bitsn(32n, U32.and(v, Rd.mask(R))), S.app(S.bitsn(R, U32.and(v, Rd.mask(R))), S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R))), Fb.sp32(U32.and(v, Rd.mask(R)), R, Q, e)), MKB(v, R, Q, e)))
  +e2 = Equal.trans(Nat, Nat.add(Q, R), Nat.add(R, Q), 32n, Nt.add.comm(Q, R), e)
  RB.inj32(U32.shrn(U32.and(v, Rd.mask(R)), R), 0, Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.shrn(U32.and(v, Rd.mask(R)), R)), S.app(S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R)), S.zeros(R)), S.bitsn(32n, 0), Fb.bits.shr(U32.and(v, Rd.mask(R)), R, Q, e2), Equal.trans(List<&2, Bool>, S.app(S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R)), S.zeros(R)), S.app(S.zeros(Q), S.zeros(R)), S.bitsn(32n, 0), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(R)), S.bitsn(Q, U32.shrn(U32.and(v, Rd.mask(R)), R)), S.zeros(Q), hh), Equal.trans(List<&2, Bool>, S.app(S.zeros(Q), S.zeros(R)), S.zeros(Nat.add(Q, R)), S.bitsn(32n, 0), RB.zeros.add(Q, R), Equal.trans(List<&2, Bool>, S.zeros(Nat.add(Q, R)), S.zeros(32n), S.bitsn(32n, 0), Equal.cong(Nat, List<&2, Bool>, y => S.zeros(y), Nat.add(Q, R), 32n, e2), Equal.sym(List<&2, Bool>, S.bitsn(32n, 0), S.zeros(32n), RB.bits0(32n)))))))

def OUT.b(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +V: List<&2, Bool>, +I: Nat, +B: Nat, +z: Nat, +P0: Nat, +j: Nat, +X: List<&2, Bool>, +A: List<&2, Bool>, +hI: {U32.to_nat(ip) == I : Nat}, +hB: {U32.to_nat(bc) == B : Nat}, +hz: {Nat.add(B, z) == 64n : Nat}, +hX: {S.blen(X) == B : Nat}, +h64: {Fb.B64(lo, hi) == S.app(X, S.zeros(z)) : List<&2, Bool>}, +hV: {S.app(X, byt(rs, E, Ob.dd(I))) == V : List<&2, Bool>}, +hA: {S.app(A, byt(rs, E, P0)) == V : List<&2, Bool>}, +hj: {Nat.add(j, P0) == Ob.dd(I) : Nat}, +hl0: {Nat.add(S.blen(A), Rd.e8(j)) == B : Nat}, +h32: {Nat.is_lt(S.blen(A), 32n) == True{} : Bool}, +rm: {Nat.is_lt(8n+Ob.dd(I), 1n+E) == True{} : Bool}, +R: Nat, +K: Nat, +i: Nat, +eR: {U32.to_nat(rO(bc)) == R : Nat}, +eK: {U32.to_nat(kO(bc)) == K : Nat}, +f1: {Nat.is_lt(R, 32n) == True{} : Bool}, +f2: {Nat.add(R, Rd.e8(K)) == B : Nat}, +ei: {Nat.add(K, i) == j : Nat}) -> Sigma<&2, &2, Nat, P => Sigma<&2, &2, {U32.to_nat((U32.shln(ip, 2n) - kO(bc) : U32)) == P : Nat}, _ => Sigma<&2, &2, {U32.shrn(U32.and(lo, Rd.mask(U32.to_nat(rO(bc)))), U32.to_nat(rO(bc))) == 0 : U32}, _ => Sigma<&2, &2, {Nat.is_lt(U32.to_nat(rO(bc)), 32n) == True{} : Bool}, _ => {S.app(S.bitsn(U32.to_nat(rO(bc)), U32.and(lo, Rd.mask(U32.to_nat(rO(bc))))), byt(rs, E, P)) == V : List<&2, Bool>}>>>>:
  +eP = Equal.trans(Nat, Nat.add(K, Nat.add(i, P0)), Nat.add(Nat.add(K, i), P0), Ob.dd(I), Equal.sym(Nat, Nat.add(Nat.add(K, i), P0), Nat.add(K, Nat.add(i, P0)), aas(K, i, P0)), Equal.trans(Nat, Nat.add(Nat.add(K, i), P0), Nat.add(j, P0), Ob.dd(I), Equal.cong(Nat, Nat, y => Nat.add(y, P0), Nat.add(K, i), j, ei), hj))
  +s2 = SH2(d, h2, rs, hl, E, hEd, ip, I, hI, rm)
  +leK = Nt.le.nlt(K, Ob.dd(I), Nt.le.rwb(K, Nat.add(K, Nat.add(i, P0)), Ob.dd(I), eP, Nt.le.addr(K, Nat.add(i, P0))))
  +sh = U32.shln(ip, 2n)
  +ub = Arr.BP.U.sub(sh, kO(bc), Equal.trans(Bool, Nat.is_lt(U32.to_nat(sh), U32.to_nat(kO(bc))), Nat.is_lt(Ob.dd(I), U32.to_nat(kO(bc))), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, U32.to_nat(kO(bc))), U32.to_nat(sh), Ob.dd(I), s2), Equal.trans(Bool, Nat.is_lt(Ob.dd(I), U32.to_nat(kO(bc))), Nat.is_lt(Ob.dd(I), K), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Ob.dd(I), y), U32.to_nat(kO(bc)), K, eK), leK)))
  +q1 = Equal.trans(Nat, U32.to_nat((sh - kO(bc) : U32)), Nat.sub(U32.to_nat(sh), U32.to_nat(kO(bc))), Nat.add(i, P0), ub, Equal.trans(Nat, Nat.sub(U32.to_nat(sh), U32.to_nat(kO(bc))), Nat.sub(Ob.dd(I), U32.to_nat(kO(bc))), Nat.add(i, P0), Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(kO(bc))), U32.to_nat(sh), Ob.dd(I), s2), Equal.trans(Nat, Nat.sub(Ob.dd(I), U32.to_nat(kO(bc))), Nat.sub(Ob.dd(I), K), Nat.add(i, P0), Equal.cong(Nat, Nat, y => Nat.sub(Ob.dd(I), y), U32.to_nat(kO(bc)), K, eK), Equal.sym(Nat, Nat.add(i, P0), Nat.sub(Ob.dd(I), K), sub.of(K, Nat.add(i, P0), Ob.dd(I), eP)))))
  +e8ij = Equal.trans(Nat, Rd.e8(j), Rd.e8(Nat.add(K, i)), Nat.add(Rd.e8(K), Rd.e8(i)), Equal.cong(Nat, Nat, y => Rd.e8(y), j, Nat.add(K, i), Equal.sym(Nat, Nat.add(K, i), j, ei)), e8.add(K, i))
  +x1 = Equal.trans(Nat, Nat.add(Rd.e8(K), Nat.add(S.blen(A), Rd.e8(i))), Nat.add(Nat.add(Rd.e8(K), S.blen(A)), Rd.e8(i)), B, Equal.sym(Nat, Nat.add(Nat.add(Rd.e8(K), S.blen(A)), Rd.e8(i)), Nat.add(Rd.e8(K), Nat.add(S.blen(A), Rd.e8(i))), aas(Rd.e8(K), S.blen(A), Rd.e8(i))), Equal.trans(Nat, Nat.add(Nat.add(Rd.e8(K), S.blen(A)), Rd.e8(i)), Nat.add(Nat.add(S.blen(A), Rd.e8(K)), Rd.e8(i)), B, Equal.cong(Nat, Nat, y => Nat.add(y, Rd.e8(i)), Nat.add(Rd.e8(K), S.blen(A)), Nat.add(S.blen(A), Rd.e8(K)), Nt.add.comm(Rd.e8(K), S.blen(A))), Equal.trans(Nat, Nat.add(Nat.add(S.blen(A), Rd.e8(K)), Rd.e8(i)), Nat.add(S.blen(A), Nat.add(Rd.e8(K), Rd.e8(i))), B, aas(S.blen(A), Rd.e8(K), Rd.e8(i)), Equal.trans(Nat, Nat.add(S.blen(A), Nat.add(Rd.e8(K), Rd.e8(i))), Nat.add(S.blen(A), Rd.e8(j)), B, Equal.cong(Nat, Nat, y => Nat.add(S.blen(A), y), Nat.add(Rd.e8(K), Rd.e8(i)), Rd.e8(j), Equal.sym(Nat, Rd.e8(j), Nat.add(Rd.e8(K), Rd.e8(i)), e8ij)), hl0))))
  +x2 = Equal.trans(Nat, Nat.add(Rd.e8(K), R), Nat.add(R, Rd.e8(K)), B, Nt.add.comm(Rd.e8(K), R), f2)
  +la = Equal.trans(Nat, S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0)))), Nat.add(S.blen(A), S.blen(S.bbits(Rd.seg(i, rs, P0)))), R, RB.app.len(A, S.bbits(Rd.seg(i, rs, P0))), Equal.trans(Nat, Nat.add(S.blen(A), S.blen(S.bbits(Rd.seg(i, rs, P0)))), Nat.add(S.blen(A), Rd.e8(i)), R, Equal.cong(Nat, Nat, y => Nat.add(S.blen(A), y), S.blen(S.bbits(Rd.seg(i, rs, P0))), Rd.e8(i), seg.len(i, rs, P0)), Equal.trans(Nat, Nat.add(S.blen(A), Rd.e8(i)), Nat.sub(B, Rd.e8(K)), R, sub.of(Rd.e8(K), Nat.add(S.blen(A), Rd.e8(i)), B, x1), Equal.sym(Nat, R, Nat.sub(B, Rd.e8(K)), sub.of(Rd.e8(K), R, B, x2)))))
  +leP = Nt.le.trans(Nat.add(i, P0), Ob.dd(I), E, Nt.le.rwb(Nat.add(i, P0), Nat.add(K, Nat.add(i, P0)), Ob.dd(I), eP, Nt.le.addl(K, Nat.add(i, P0))), Nt.lt.k(8n, Ob.dd(I), 1n+E, rm))
  +eV = Equal.trans(List<&2, Bool>, S.app(S.app(A, S.bbits(Rd.seg(i, rs, P0))), byt(rs, E, Nat.add(i, P0))), S.app(A, S.app(S.bbits(Rd.seg(i, rs, P0)), byt(rs, E, Nat.add(i, P0)))), V, RB.app.assoc(A, S.bbits(Rd.seg(i, rs, P0)), byt(rs, E, Nat.add(i, P0))), Equal.trans(List<&2, Bool>, S.app(A, S.app(S.bbits(Rd.seg(i, rs, P0)), byt(rs, E, Nat.add(i, P0)))), S.app(A, byt(rs, E, P0)), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(A, y), S.app(S.bbits(Rd.seg(i, rs, P0)), byt(rs, E, Nat.add(i, P0))), byt(rs, E, P0), Equal.sym(List<&2, Bool>, byt(rs, E, P0), S.app(S.bbits(Rd.seg(i, rs, P0)), byt(rs, E, Nat.add(i, P0))), byt.k(i, rs, E, P0, leP))), hA))
  +e32 = Rd.add.sub(R, 32n, Nt.lt.succ(R, 32n, f1))
  +e32a = Equal.trans(Nat, Nat.add(S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0)))), Nat.sub(32n, R)), Nat.add(R, Nat.sub(32n, R)), 32n, Equal.cong(Nat, Nat, y => Nat.add(y, Nat.sub(32n, R)), S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0)))), R, la), e32)
  +hXa = Equal.trans(Bool, Nat.is_lt(S.blen(X), S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0))))), Nat.is_lt(B, S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0))))), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0))))), S.blen(X), B, hX), Equal.trans(Bool, Nat.is_lt(B, S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0))))), Nat.is_lt(B, R), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(B, y), S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0)))), R, la), Nt.le.nlt(R, B, Nt.le.rwb(R, Nat.add(R, Rd.e8(K)), B, f2, Nt.le.addr(R, Rd.e8(K))))))
  +lk0 = LK.a(rs, E, ip, lo, hi, bc, S.app(A, S.bbits(Rd.seg(i, rs, P0))), byt(rs, E, Nat.add(i, P0)), Nat.sub(32n, R), e32a, I, B, z, P0, j, X, A, h64, PX(S.app(A, S.bbits(Rd.seg(i, rs, P0))), X, byt(rs, E, Ob.dd(I)), byt(rs, E, Nat.add(i, P0)), hXa, Equal.trans(List<&2, Bool>, S.app(X, byt(rs, E, Ob.dd(I))), V, S.app(S.app(A, S.bbits(Rd.seg(i, rs, P0))), byt(rs, E, Nat.add(i, P0))), hV, Equal.sym(List<&2, Bool>, S.app(S.app(A, S.bbits(Rd.seg(i, rs, P0))), byt(rs, E, Nat.add(i, P0))), V, eV))))
  +lk = Equal.trans(List<&2, Bool>, S.bitsn(R, lo), S.bitsn(S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0)))), lo), S.app(A, S.bbits(Rd.seg(i, rs, P0))), Equal.cong(Nat, List<&2, Bool>, y => S.bitsn(y, lo), R, S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0)))), Equal.sym(Nat, S.blen(S.app(A, S.bbits(Rd.seg(i, rs, P0)))), R, la)), lk0)
  +qz = Equal.trans(U32, U32.shrn(U32.and(lo, Rd.mask(U32.to_nat(rO(bc)))), U32.to_nat(rO(bc))), U32.shrn(U32.and(lo, Rd.mask(R)), R), 0, Equal.cong(Nat, U32, y => U32.shrn(U32.and(lo, Rd.mask(y)), y), U32.to_nat(rO(bc)), R, eR), MKZ(lo, R, Nat.sub(32n, R), e32))
  +qv = Equal.trans(List<&2, Bool>, S.app(S.bitsn(U32.to_nat(rO(bc)), U32.and(lo, Rd.mask(U32.to_nat(rO(bc))))), byt(rs, E, Nat.add(i, P0))), S.app(S.bitsn(R, U32.and(lo, Rd.mask(R))), byt(rs, E, Nat.add(i, P0))), V, Equal.cong(Nat, List<&2, Bool>, y => S.app(S.bitsn(y, U32.and(lo, Rd.mask(y))), byt(rs, E, Nat.add(i, P0))), U32.to_nat(rO(bc)), R, eR), Equal.trans(List<&2, Bool>, S.app(S.bitsn(R, U32.and(lo, Rd.mask(R))), byt(rs, E, Nat.add(i, P0))), S.app(S.bitsn(R, lo), byt(rs, E, Nat.add(i, P0))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, byt(rs, E, Nat.add(i, P0))), S.bitsn(R, U32.and(lo, Rd.mask(R))), S.bitsn(R, lo), MKL(lo, R, Nat.sub(32n, R), e32)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(R, lo), byt(rs, E, Nat.add(i, P0))), S.app(S.app(A, S.bbits(Rd.seg(i, rs, P0))), byt(rs, E, Nat.add(i, P0))), V, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, byt(rs, E, Nat.add(i, P0))), S.bitsn(R, lo), S.app(A, S.bbits(Rd.seg(i, rs, P0))), lk), eV)))
  (Nat.add(i, P0), (q1, (qz, (Nt.lt.rw(U32.to_nat(rO(bc)), R, 32n, eR, f1), qv))))

# Exported: the plain reader fl_out makes views what the loop's did
def OUT(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}, h: WF(rs, E, ip, lo, hi, bc, V)) -> Sigma<&2, &2, Nat, P => Sigma<&2, &2, {U32.to_nat((U32.shln(ip, 2n) - kO(bc) : U32)) == P : Nat}, _ => Sigma<&2, &2, {U32.shrn(U32.and(lo, Rd.mask(U32.to_nat(rO(bc)))), U32.to_nat(rO(bc))) == 0 : U32}, _ => Sigma<&2, &2, {Nat.is_lt(U32.to_nat(rO(bc)), 32n) == True{} : Bool}, _ => {S.app(S.bitsn(U32.to_nat(rO(bc)), U32.and(lo, Rd.mask(U32.to_nat(rO(bc))))), byt(rs, E, P)) == V : List<&2, Bool>}>>>>:
  match h:
    case (+w, +p):
      match w:
        case Wn{+I, +B, +z, +P0, +j, +X, +A}:
          match p:
            case (+hI, +r10):
              match r10:
                case (+hB, +r9):
                  match r9:
                    case (+hz, +r8):
                      match r8:
                        case (+hX, +r7):
                          match r7:
                            case (+h64, +r6):
                              match r6:
                                case (+hV, +r5):
                                  match r5:
                                    case (+hA, +r4):
                                      match r4:
                                        case (+hj, +r3):
                                          match r3:
                                            case (+hl0, +h32):
                                              +leB = Nt.le.rwb(B, Nat.add(B, z), 64n, hz, Nt.le.addr(B, z))
                                              +rm = ROOM(rs, E, Ob.dd(I), B, X, V, hX, leB, hV, hR)
                                              +pr = Equal.trans(Bool, Bool.and(Nat.is_lt(U32.to_nat(rO(bc)), 32n), Bool.and(Nat.is_eq(Nat.add(U32.to_nat(rO(bc)), Rd.e8(U32.to_nat(kO(bc)))), B), Bool.or(Nat.is_eq(U32.to_nat(kO(bc)), 0n), Nat.is_lt(23n, U32.to_nat(rO(bc)))))), Bool.and(Nat.is_lt(U32.to_nat(rO(U32.from_nat(B))), 32n), Bool.and(Nat.is_eq(Nat.add(U32.to_nat(rO(U32.from_nat(B))), Rd.e8(U32.to_nat(kO(U32.from_nat(B))))), B), Bool.or(Nat.is_eq(U32.to_nat(kO(U32.from_nat(B))), 0n), Nat.is_lt(23n, U32.to_nat(rO(U32.from_nat(B))))))), True{}, Equal.cong(U32, Bool, y => Bool.and(Nat.is_lt(U32.to_nat(rO(y)), 32n), Bool.and(Nat.is_eq(Nat.add(U32.to_nat(rO(y)), Rd.e8(U32.to_nat(kO(y)))), B), Bool.or(Nat.is_eq(U32.to_nat(kO(y)), 0n), Nat.is_lt(23n, U32.to_nat(rO(y)))))), bc, U32.from_nat(B), Equal.sym(U32, U32.from_nat(B), bc, Nt.hfl(bc, B, hB))), KO(B, leB))
                                              +p2 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(rO(bc)), 32n), Bool.and(Nat.is_eq(Nat.add(U32.to_nat(rO(bc)), Rd.e8(U32.to_nat(kO(bc)))), B), Bool.or(Nat.is_eq(U32.to_nat(kO(bc)), 0n), Nat.is_lt(23n, U32.to_nat(rO(bc))))), pr)
                                              +f2 = Pk.eq.true(Nat.add(U32.to_nat(rO(bc)), Rd.e8(U32.to_nat(kO(bc)))), B, Arr.BP.and.l(Nat.is_eq(Nat.add(U32.to_nat(rO(bc)), Rd.e8(U32.to_nat(kO(bc)))), B), Bool.or(Nat.is_eq(U32.to_nat(kO(bc)), 0n), Nat.is_lt(23n, U32.to_nat(rO(bc)))), p2))
                                              +kl = KLE(Nat.is_lt(j, U32.to_nat(kO(bc))), S.blen(A), j, U32.to_nat(kO(bc)), U32.to_nat(rO(bc)), B, h32, hl0, f2, Arr.BP.and.r(Nat.is_eq(Nat.add(U32.to_nat(rO(bc)), Rd.e8(U32.to_nat(kO(bc)))), B), Bool.or(Nat.is_eq(U32.to_nat(kO(bc)), 0n), Nat.is_lt(23n, U32.to_nat(rO(bc)))), p2), {==})
                                              OUT.b(d, h2, rs, hl, E, hEd, ip, lo, hi, bc, V, I, B, z, P0, j, X, A, hI, hB, hz, hX, h64, hV, hA, hj, hl0, h32, rm, U32.to_nat(rO(bc)), U32.to_nat(kO(bc)), Nat.sub(j, U32.to_nat(kO(bc))), {==}, {==}, Arr.BP.and.l(Nat.is_lt(U32.to_nat(rO(bc)), 32n), Bool.and(Nat.is_eq(Nat.add(U32.to_nat(rO(bc)), Rd.e8(U32.to_nat(kO(bc)))), B), Bool.or(Nat.is_eq(U32.to_nat(kO(bc)), 0n), Nat.is_lt(23n, U32.to_nat(rO(bc))))), pr), f2, DM.add_sub(U32.to_nat(kO(bc)), j, kl))

