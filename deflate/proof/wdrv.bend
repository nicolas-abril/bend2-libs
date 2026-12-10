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
import ../wdrive.bend as Wd
import ../deflate.bend as D
import ../window.bend as W
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Exported: a drive step runs the decoder on its window
def DS0(+lim: U32, +d: Nat, +R: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +inb: U32, +eof: Bool, +zs: List<&2, U32>, +cin: U32, +ss: List<&2, U32>, +base: U32, +acc: List<&2, Wd.Wv>)
    -> {Wd.dstep(lim, Ws.wz(d, R, n, e, os, pos, s, Ws.KL{}), inb, eof, zs, cin, ss, base, acc) == Wd.dw_after(W.run(Wd.wfuel(n, lim), Ws.wz(d, R, n, e, os, pos, s, Ws.KL{}), lim, eof), inb, eof, zs, cin, ss, base, acc) : Wd.Ds}:
  {==}

# Exported: at the stream's end the drive ends, the output window shown
def DSE(+d: Nat, +R: List<&2, U32>, +n: U32, +e: Nat, +hd: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +ps: List<&2, List<&2, Bool>>,
    +inb: U32, +eof: Bool, +zs: List<&2, U32>, +cin: U32, +ss: List<&2, U32>, +base: U32, +acc: List<&2, Wd.Wv>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(e)) == True{} : Bool})
    -> {Wd.dw_after(Ws.wz(d, R, n, e, os, pos, Ws.SE{r, o, ps}, Ws.KL{}), inb, eof, zs, cin, ss, base, acc) == Wd.DEnd{Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}, True{}, (inb + (Hb.rpos(r) - (Hb.rcnt(r) >> 3n)) : U32)} : Wd.Ds}:
  Equal.trans(Wd.Ds, Wd.dw_end(Wd.get_bytes(U32.to_nat(pos), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), []}, 0), Hb.BR(d, R, n, r), inb, base, acc), Wd.dw_end(Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), Wg.MM(os)}, Hb.BR(d, R, n, r), inb, base, acc),
    Wd.DEnd{Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}, True{}, (inb + (Hb.rpos(r) - (Hb.rcnt(r) >> 3n)) : U32)},
    Equal.cong(Wd.Gb, Wd.Ds, g => Wd.dw_end(g, Hb.BR(d, R, n, r), inb, base, acc), Wd.get_bytes(U32.to_nat(pos), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), []}, 0), Wd.Gb{Arr.AR.toArr(Pk.packr(e, os)), Wg.MM(os)}, Wg.GB(e, hd, h2, os, pos, hp, hl)),
    Equal.cong(List<&2, U32>, Wd.Ds, l => Wd.DEnd{Con{Wd.Wv{base, l}, acc}, True{}, (inb + (Hb.rpos(r) - (Hb.rcnt(r) >> 3n)) : U32)}, List.reverse(&2, U32, Wg.MM(os)), Lk.rev_onto(Wg.MM(os), []), Wg.REV(Wg.MM(os), [])))

# a word with its low 2 bits cleared keeps them clear
def M3(+x: U32) -> {U32.and(U32.and(x, 4294967292), 4294967292) == U32.and(x, 4294967292) : U32}:
  +Dw = U32.and(x, 4294967292)
  +a = U32.to_nat(U32.shrn(x, 2n))
  +e1 = Oc.andm3(x)
  +e3 = Equal.trans(Nat, U32.to_nat(U32.shrn(Dw, 2n)), Pk.q4(U32.to_nat(Dw)), a, Pk.idx.q(Dw),
    Equal.trans(Nat, Pk.q4(U32.to_nat(Dw)), Pk.q4(Ob.dd(a)), a, Equal.cong(Nat, Nat, y => Pk.q4(y), U32.to_nat(Dw), Ob.dd(a), e1), Pk.q4.c0(a)))
  Nt.uinj(U32.and(Dw, 4294967292), Dw, Equal.trans(Nat, U32.to_nat(U32.and(Dw, 4294967292)), Ob.dd(U32.to_nat(U32.shrn(Dw, 2n))), U32.to_nat(Dw), Oc.andm3(Dw),
    Equal.trans(Nat, Ob.dd(U32.to_nat(U32.shrn(Dw, 2n))), Ob.dd(a), U32.to_nat(Dw), Equal.cong(Nat, Nat, y => Ob.dd(y), U32.to_nat(U32.shrn(Dw, 2n)), a, e3), Equal.sym(Nat, U32.to_nat(Dw), Ob.dd(a), e1))))
