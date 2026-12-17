# Step 5 of PROOF-PLAN.md's "Streaming", the drive's step: dstep over a
# live snapshot is dw_after over W.run's result (DS0); by wstep's RUNW
# that result is a snapshot again, stopped at the stream's end (DSE), with
# the output window full (DSF: the window shown, its first drop_for bytes
# dropped) or with the input short (dw_fill).
import Base
import ./hblock.bend as Hb
import ./wout.bend as Wo
import ./wget.bend as Wg
import ./wstep.bend as Ws
import ./outcopy.bend as Oc
import ./outbuf.bend as Ob
import ./hb1.bend as Hb1
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../deflate.bend as D
import ../window.bend as W
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Exported: a drive step runs the decoder on its window
def DS0(+lim: U32, +d: Nat, +R: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +inb: U64.U64, +eof: Bool, +zs: List<&2, U32>, +zn: U64.U64, +cin: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>)
    -> {Wd.dstep(lim, Ws.wz(d, R, n, e, os, pos, s, Ws.KL{}), inb, eof, zs, zn, cin, ss, base, acc) == Wd.dw_after(W.run(Wd.wfuel(n, lim), Ws.wz(d, R, n, e, os, pos, s, Ws.KL{}), lim, eof, 0), inb, eof, zs, zn, cin, ss, base, acc) : Wd.Ds}:
  {==}

# Exported: at the stream's end the drive ends, the output window shown
def DSE(+d: Nat, +R: List<&2, U32>, +n: U32, +e: Nat, +hd: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +ps: List<&2, List<&2, Bool>>,
    +inb: U64.U64, +eof: Bool, +zs: List<&2, U32>, +zn: U64.U64, +cin: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(e)) == True{} : Bool})
    -> {Wd.dw_after(Ws.wz(d, R, n, e, os, pos, Ws.SE{r, o, ps}, Ws.KL{}), inb, eof, zs, zn, cin, ss, base, acc) == Wd.DEnd{Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}, U64.le(Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), zn), Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32))} : Wd.Ds}:
  Equal.trans(Wd.Ds, Wd.dw_end(Wd.get_bytes(U32.to_nat(pos), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), []}, 0), Hb.BR(d, R, n, r), inb, zn, base, acc), Wd.dw_end(Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), Wg.MM(os)}, Hb.BR(d, R, n, r), inb, zn, base, acc),
    Wd.DEnd{Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}, U64.le(Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), zn), Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32))},
    Equal.cong(Wd.Gb, Wd.Ds, g => Wd.dw_end(g, Hb.BR(d, R, n, r), inb, zn, base, acc), Wd.get_bytes(U32.to_nat(pos), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), []}, 0), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), Wg.MM(os)}, Wg.GB(e, hd, h2, os, pos, hp, hl)),
    Equal.cong(List<&2, U32>, Wd.Ds, l => Wd.DEnd{Con{Wd.Wv{base, l}, acc}, U64.le(Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), zn), Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32))}, List.reverse(&2, U32, Wg.MM(os)), Lk.rev_onto(Wg.MM(os), []), Wg.REV(Wg.MM(os), [])))

# a word with its low 2 bits cleared keeps them clear
def M3(+x: U32) -> {U32.and(U32.and(x, 4294967292), 4294967292) == U32.and(x, 4294967292) : U32}:
  +Dw = U32.and(x, 4294967292)
  +a = U32.to_nat(U32.shrn(x, 2n))
  +e1 = Oc.andm3(x)
  +e3 = Equal.trans(Nat, U32.to_nat(U32.shrn(Dw, 2n)), Pk.q4(U32.to_nat(Dw)), a, Pk.idx.q(Dw),
    Equal.trans(Nat, Pk.q4(U32.to_nat(Dw)), Pk.q4(Ob.dd(a)), a, Equal.cong(Nat, Nat, y => Pk.q4(y), U32.to_nat(Dw), Ob.dd(a), e1), Pk.q4.c0(a)))
  Nt.uinj(U32.and(Dw, 4294967292), Dw, Equal.trans(Nat, U32.to_nat(U32.and(Dw, 4294967292)), Ob.dd(U32.to_nat(U32.shrn(Dw, 2n))), U32.to_nat(Dw), Oc.andm3(Dw),
    Equal.trans(Nat, Ob.dd(U32.to_nat(U32.shrn(Dw, 2n))), Ob.dd(a), U32.to_nat(Dw), Equal.cong(Nat, Nat, y => Ob.dd(y), U32.to_nat(U32.shrn(Dw, 2n)), a, e3), Equal.sym(Nat, U32.to_nat(Dw), Ob.dd(a), e1))))

# The output window full
# ----------------------

def QLE(x: Nat) -> {Nat.is_lt(Nat.double(Nat.double(Pk.q4(x))), 1n+x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+k):
      QLE(k)

def PK1.go(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(U32.to_nat(Wd.pick(c, a, b)), 1n+U32.to_nat(b)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.lt.succ(U32.to_nat(a), U32.to_nat(b), Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), e))
    case False{}:
      Nt.le.refl(U32.to_nat(b))

def HK.go(c: Bool, +p: U32, +e: {U32.is_lt(32768, p) == c : Bool}) -> {Nat.is_lt(U32.to_nat(Wd.pick(c, (p - 32768 : U32), 0)), 1n+U32.to_nat(p)) == True{} : Bool}:
  match c:
    case True{}:
      +h = Arr.V.Lt.asym(U32.to_nat(32768), U32.to_nat(p), Equal.trans(Bool, Nat.is_lt(U32.to_nat(32768), U32.to_nat(p)), U32.is_lt(32768, p), True{}, Equal.sym(Bool, U32.is_lt(32768, p), Nat.is_lt(U32.to_nat(32768), U32.to_nat(p)), Arr.AR.u32.lt(32768, p)), e))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((p - 32768 : U32)), 1n+U32.to_nat(p)), Nat.is_lt(Nat.sub(U32.to_nat(p), U32.to_nat(32768)), 1n+U32.to_nat(p)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+U32.to_nat(p)), U32.to_nat((p - 32768 : U32)), Nat.sub(U32.to_nat(p), U32.to_nat(32768)), Arr.BP.U.sub(p, 32768, h)),
        Hb1.sub.le(U32.to_nat(p), U32.to_nat(32768)))
    case False{}:
      {==}

# drop_for's bytes before the low bits are cleared
def dx(+p: U32, +want: U32) -> U32:
  Wd.pick(U32.is_lt(want, Wd.pick(U32.is_lt(32768, p), (p - 32768 : U32), 0)), want, Wd.pick(U32.is_lt(32768, p), (p - 32768 : U32), 0))

# Exported: drop_for drops at most the window's bytes
def DLE(+p: U32, +want: U32) -> {Nat.is_lt(U32.to_nat(Wd.drop_for(p, want)), 1n+U32.to_nat(p)) == True{} : Bool}:
  +h = Wd.pick(U32.is_lt(32768, p), (p - 32768 : U32), 0)
  +x = dx(p, want)
  +e1 = Equal.trans(Nat, U32.to_nat(U32.and(x, 4294967292)), Ob.dd(U32.to_nat(U32.shrn(x, 2n))), Ob.dd(Pk.q4(U32.to_nat(x))), Oc.andm3(x),
    Equal.cong(Nat, Nat, y => Ob.dd(y), U32.to_nat(U32.shrn(x, 2n)), Pk.q4(U32.to_nat(x)), Pk.idx.q(x)))
  +a1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(x, 4294967292)), 1n+U32.to_nat(x)), Nat.is_lt(Ob.dd(Pk.q4(U32.to_nat(x))), 1n+U32.to_nat(x)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+U32.to_nat(x)), U32.to_nat(U32.and(x, 4294967292)), Ob.dd(Pk.q4(U32.to_nat(x))), e1), QLE(U32.to_nat(x)))
  +a2 = PK1.go(U32.is_lt(want, h), want, h, {==})
  +a3 = HK.go(U32.is_lt(32768, p), p, {==})
  Nt.le.trans(U32.to_nat(U32.and(x, 4294967292)), U32.to_nat(x), U32.to_nat(p), a1, Nt.le.trans(U32.to_nat(x), U32.to_nat(h), U32.to_nat(p), a2, a3))

# Exported: the output window full, the drive shows it and drops drop_for
# of its bytes (the oldest), then goes on
def DSF(+d: Nat, +R: List<&2, U32>, +n: U32, +e: Nat, +hd: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +inb: U64.U64, +eof: Bool, +zs: List<&2, U32>, +zn: U64.U64, +cin: U32, +ss: List<&2, U32>, +want: U32, +ss2: List<&2, U32>, +ea: {Wd.ask(ss) == (want, ss2) : U32 & List<&2, U32>}, +base: U64.U64, +acc: List<&2, Wd.Wv>,
    +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hl3: {Nat.is_lt(Nat.add(Pk.lenn(os), 3n), Lk.Bd(e)) == True{} : Bool})
    -> {Wd.dw_after(Ws.wz(d, R, n, e, os, pos, s, Ws.KF{}), inb, eof, zs, zn, cin, ss, base, acc) == Wd.DQ{Ws.wz(d, R, n, e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Wd.drop_for(pos, want))), os), (pos - Wd.drop_for(pos, want) : U32), s, Ws.KL{}), inb, eof, ss2, U64.add_u32(base, Wd.drop_for(pos, want)), Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}} : Wd.Ds}:
  +Dw = Wd.drop_for(pos, want)
  +x = dx(pos, want)
  +Q = U32.to_nat(U32.shrn(x, 2n))
  +hl = Nt.lelt(Pk.lenn(os), Nat.add(Pk.lenn(os), 3n), Lk.Bd(e), Nt.le.addr(Pk.lenn(os), 3n), hl3)
  +A1 : List<&2, Wd.Wv> = Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}
  +hs = Oc.andm3(x)
  +hq0 = Equal.trans(Bool, Nat.is_lt(Ob.dd(Q), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+U32.to_nat(pos)), True{},
    Equal.trans(Bool, Nat.is_lt(Ob.dd(Q), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+Pk.lenn(os)), Nat.is_lt(U32.to_nat(Dw), 1n+U32.to_nat(pos)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+Pk.lenn(os)), Ob.dd(Q), U32.to_nat(Dw), Equal.sym(Nat, U32.to_nat(Dw), Ob.dd(Q), hs)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(Dw), 1n+y), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp))),
    DLE(pos, want))
  +sh = Equal.trans(Array<U32>, W.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), Ob.dd(Q)), os))), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))),
    Wo.SHIFT(e, h2, os, pos, Dw, Q, hp, hs, Nt.le.nlt(Ob.dd(Q), Pk.lenn(os), hq0), hl3),
    Equal.cong(Nat, Array<U32>, k => Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), k), os))), Ob.dd(Q), U32.to_nat(Dw), Equal.sym(Nat, U32.to_nat(Dw), Ob.dd(Q), hs)))
  +t1 = Equal.cong(Wd.Gb, Wd.Ds, g => Wd.dw_full(g, Hb.BR(d, R, n, Ws.srd(s)), pos, W.PFull{Ws.sph(s)}, Ws.slast(s), inb, eof, ss, base, acc),
    Wd.get_bytes(U32.to_nat(pos), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), []}, 0), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), Wg.MM(os)}, Wg.GB(e, hd, h2, os, pos, hp, hl))
  +t2 = Equal.cong(U32 & List<&2, U32>, Wd.Ds, r => Wd.dw_next(W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, r, inb, eof, base, Con{Wd.Wv{base, List.reverse(&2, U32, Wg.MM(os))}, acc}), Wd.ask(ss), (want, ss2), ea)
  +t3 = Equal.cong(List<&2, U32>, Wd.Ds, l => Wd.dw_next(W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, (want, ss2), inb, eof, base, Con{Wd.Wv{base, l}, acc}), List.reverse(&2, U32, Wg.MM(os)), Lk.rev_onto(Wg.MM(os), []), Wg.REV(Wg.MM(os), []))
  +t4 = Equal.cong(U32, Wd.Ds, y => Wd.DQ{W.Wz{Hb.BR(d, R, n, Ws.srd(s)), W.shift(Arr.AR.toArr(Pk.packr(e, os)), y, pos), (pos - y : U32), Ws.sph(s), Ws.slast(s)}, inb, eof, ss2, U64.add_u32(base, Dw), A1}, U32.and(Dw, 4294967292), Dw, M3(x))
  +t5 = Equal.cong(Array<U32>, Wd.Ds, a => Wd.DQ{W.Wz{Hb.BR(d, R, n, Ws.srd(s)), a, (pos - Dw : U32), Ws.sph(s), Ws.slast(s)}, inb, eof, ss2, U64.add_u32(base, Dw), A1}, W.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))), sh)
  Equal.trans(Wd.Ds, Wd.dw_full(Wd.get_bytes(U32.to_nat(pos), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), []}, 0), Hb.BR(d, R, n, Ws.srd(s)), pos, W.PFull{Ws.sph(s)}, Ws.slast(s), inb, eof, ss, base, acc),
    Wd.dw_next(W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, Wd.ask(ss), inb, eof, base, Con{Wd.Wv{base, List.reverse(&2, U32, Wg.MM(os))}, acc}),
    Wd.DQ{W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))), (pos - Dw : U32), Ws.sph(s), Ws.slast(s)}, inb, eof, ss2, U64.add_u32(base, Dw), A1},
    t1,
    Equal.trans(Wd.Ds, Wd.dw_next(W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, Wd.ask(ss), inb, eof, base, Con{Wd.Wv{base, List.reverse(&2, U32, Wg.MM(os))}, acc}),
      Wd.dw_next(W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, (want, ss2), inb, eof, base, A1),
      Wd.DQ{W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))), (pos - Dw : U32), Ws.sph(s), Ws.slast(s)}, inb, eof, ss2, U64.add_u32(base, Dw), A1},
      Equal.trans(Wd.Ds, Wd.dw_next(W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, Wd.ask(ss), inb, eof, base, Con{Wd.Wv{base, List.reverse(&2, U32, Wg.MM(os))}, acc}),
        Wd.dw_next(W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, (want, ss2), inb, eof, base, Con{Wd.Wv{base, List.reverse(&2, U32, Wg.MM(os))}, acc}),
        Wd.dw_next(W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, (want, ss2), inb, eof, base, A1), t2, t3),
      Equal.trans(Wd.Ds, Wd.DQ{W.Wz{Hb.BR(d, R, n, Ws.srd(s)), W.shift(Arr.AR.toArr(Pk.packr(e, os)), U32.and(Dw, 4294967292), pos), (pos - U32.and(Dw, 4294967292) : U32), Ws.sph(s), Ws.slast(s)}, inb, eof, ss2, U64.add_u32(base, Dw), A1},
        Wd.DQ{W.Wz{Hb.BR(d, R, n, Ws.srd(s)), W.shift(Arr.AR.toArr(Pk.packr(e, os)), Dw, pos), (pos - Dw : U32), Ws.sph(s), Ws.slast(s)}, inb, eof, ss2, U64.add_u32(base, Dw), A1},
        Wd.DQ{W.Wz{Hb.BR(d, R, n, Ws.srd(s)), Arr.AR.toArr(Pk.packr(e, Wo.tk(Nat.sub(Pk.lenn(os), U32.to_nat(Dw)), os))), (pos - Dw : U32), Ws.sph(s), Ws.slast(s)}, inb, eof, ss2, U64.add_u32(base, Dw), A1}, t4, t5)))
