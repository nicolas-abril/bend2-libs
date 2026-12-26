# A region's chunks before its last, resolved and ready to be taken over
# (PAR-PLAN.md 8): lja's JL (the jobs of the chunks, with their lanes and
# tables) gives lac's RC (the chunks the chain takes over in turn), each
# job's res1 (lres1's RES1 over lpk's PK) the record ac_list takes.
import Base
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wout.bend as Wo
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lpk.bend as Lpk
import ./lpc.bend as Pc
import ./lres.bend as Rs
import ./lres1.bend as Lr1
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lac.bend as La
import ./lput0.bend as Lp0
import ../../../deflate/proof/wstep.bend as Ws

# the jobs jl (latest first) done, in order, before rest
def jrv(+z: List<&2, U32>, +jl: List<&2, Lj.Jm>, rest: List<&1, C.Jr>) -> List<&1, C.Jr>:
  match jl:
    case Nil{}:
      rest
    case Con{+j, +t}:
      jrv(z, t, Con{C.res1(Lj.jb(z, j)), rest})

# the chunks rs are the jobs jl done, one for one
def aln(+z: List<&2, U32>, +rs: List<&2, La.Rm>, +jl: List<&2, Lj.Jm>) -> Data:
  match rs jl:
    case Nil{} Nil{}:
      {0n == 0n : Nat}
    case Nil{} Con{+j, +t}:
      Empty
    case Con{+r, +rt} Nil{}:
      Empty
    case Con{+r, +rt} Con{+j, +t}:
      Sigma<&2, &2, {La.jr(r) == C.res1(Lj.jb(z, j)) : C.Jr}, _ => aln(z, rt, t)>

# Exported: then ac_list's list is theirs
def ALG(+z: List<&2, U32>, +rs: List<&2, La.Rm>, +jl: List<&2, Lj.Jm>, -rest: List<&1, C.Jr>, +h: aln(z, rs, jl)) -> {La.jrg(rs, rest) == jrv(z, jl, rest) : List<&1, C.Jr>}:
  match rs jl:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+j, +t}:
      Empty.absurd({La.jrg([], rest) == jrv(z, Con{j, t}, rest) : List<&1, C.Jr>}, h)
    case Con{+r, +rt} Nil{}:
      Empty.absurd({La.jrg(Con{r, rt}, rest) == jrv(z, [], rest) : List<&1, C.Jr>}, h)
    case Con{+r, +rt} Con{+j, +t}:
      match h:
        case (+e, +h1):
          Equal.trans(List<&1, C.Jr>, La.jrg(rt, Con{La.jr(r), rest}), jrv(z, t, Con{La.jr(r), rest}), jrv(z, t, Con{C.res1(Lj.jb(z, j)), rest}),
            ALG(z, rt, t, Con{La.jr(r), rest}, h1),
            Equal.cong(C.Jr, List<&1, C.Jr>, x => jrv(z, t, Con{x, rest}), La.jr(r), C.res1(Lj.jb(z, j)), e))

# the jobs in order
def rvo(+jl: List<&2, Lj.Jm>, +acc: List<&2, Lj.Jm>) -> List<&2, Lj.Jm>:
  match jl:
    case Nil{}:
      acc
    case Con{+j, +t}:
      rvo(t, Con{j, acc})

# Exported: done in order, before the jobs L
def JRV(+z: List<&2, U32>, +jl: List<&2, Lj.Jm>, +L: List<&2, Lj.Jm>) -> {jrv(z, jl, Lj.jrs(z, L)) == Lj.jrs(z, rvo(jl, L)) : List<&1, C.Jr>}:
  match jl:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      JRV(z, t, Con{j, L})

# the chain after a chunk: the bit it stands at, its member's bytes
def SQN(+s: La.Sm, +y: Arr.D.BT, +pos: U32, +bp: U32, +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +D2: List<&2, U32>, +D: List<&2, U32>, +inb: U32, +eof: Bool, +vs: U32, +key: U32) -> {La.sq(La.nxm(s, La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key})) == Lj.kb(bp, inb) : U32}:
  match s:
    case La.Sm{+ta, +bp0, +n, +buf, +cnt, +to, +pos0, +D0, +tot, +from, +eof0, +em, +outs, +base}:
      {==}

def SDN(+s: La.Sm, +y: Arr.D.BT, +pos: U32, +bp: U32, +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +D2: List<&2, U32>, +D: List<&2, U32>, +inb: U32, +eof: Bool, +vs: U32, +key: U32) -> {La.sD(La.nxm(s, La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key})) == D : List<&2, U32>}:
  match s:
    case La.Sm{+ta, +bp0, +n, +buf, +cnt, +to, +pos0, +D0, +tot, +from, +eof0, +em, +outs, +base}:
      {==}

# its pieces pass after the member's bytes so far
def OK1(+s: La.Sm, +y: Arr.D.BT, +pos: U32, +bp: U32, +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +D2: List<&2, U32>, +D: List<&2, U32>, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +D1: List<&2, U32>, +hd: {La.sD(s) == D1 : List<&2, U32>},
    +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +eD: {D == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, +epk: {C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}) == C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))} : C.Pk})
    -> La.rok(La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key}, La.sD(s)):
  %Equal.sym(List<&2, U32>, La.sD(s), D1, hd) : La.rok(La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key}, _)
  (hU, (eD, epk))

# the size of a JL
def JLZ(-e0: Nat, -lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -key0: U32, -inb: U32, -eof: Bool, -vs: U32, -jl: List<&2, Lj.Jm>, -T: Arr.D.BT, -W: List<&2, U32>, -G: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>, -key: U32, j: Lj.JL<e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key>) -> Nat:
  match j:
    case Lj.L0{+e1, +e2, +e3, +e4, +e5, +e6, +e7}:
      0n
    case Lj.L1{+j1, +T1, +W1, +G1, +done1, +D1, +key1, +pv, +t, +pos, +bp, +ms, +os, +e1, +hr, +hat, +hO, +hB, +hT1, +ps, +e3, +e4, +e7}:
      1n+JLZ(e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, j1, T1, W1, G1, done1, D1, key1, pv)

# chunks rs from s0 to s, the jobs jl done; s stands at key with the
# member's bytes D; the next window W is 32 KiB; the chunks' bytes (lput0's
# BYL, windows at depth e1) go from X0 to W ++ G
type RJ<-z: List<&2, U32>, -s0: La.Sm, -e1: Nat, -X0: List<&2, U32>, -jl: List<&2, Lj.Jm>, -Q: Nat, -W: List<&2, U32>, -G: List<&2, U32>, -D: List<&2, U32>, -key: U32> is Data:
  RJ{rs: List<&2, La.Rm>, s: La.Sm, rc: La.RC<s0, rs, s>, al: aln(z, rs, jl), hq: {La.sq(s) == key : U32}, hd: {La.sD(s) == D : List<&2, U32>}, hw: {Pk.lenn(W) == Q : Nat}, by: Lp0.BYL(e1, Q, X0, rs, Lk.lapp(W, G))}

# the room of a chunk's lanes
def HL(+e0: Nat, +lim: U32, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}) -> {Nat.is_lt(3n+Pk.lenn(os), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}:
  +X = Nat.double(Arr.AR.P2(1n+e0))
  +L = U32.to_nat(lim)
  Nt.lelt(3n+Pk.lenn(os), 14n+L, X, Nt.le.trans(3n+Pk.lenn(os), 3n+L, 14n+L, hO, Nt.le.addl(11n, 3n+L)), Nt.lt.k(1n, 14n+L, X, Nt.lt.add15(L, X, hlim)))

def HU(+lim: U32, +os: List<&2, U32>, +tp: List<&2, U32>, +h1: {Nat.is_lt(Pk.lenn(tp), 1n+Pk.lenn(os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lelt(Pk.lenn(tp), U32.to_nat(lim), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Pk.lenn(tp), Pk.lenn(os), U32.to_nat(lim), h1, hO), Nt.u.val(lim))

# a chunk's window is no longer than its array
def HOB(+e0: Nat, +lim: U32, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(1n+e0)) == True{} : Bool}:
  +D = Nat.double(Arr.AR.P2(1n+e0))
  +h1 = Nt.lelt(Pk.lenn(os), 3n+Pk.lenn(os), D, Nt.le.addl(3n, Pk.lenn(os)), HL(e0, lim, os, hO, hlim))
  Nt.le.trans(Pk.lenn(os), D, Nat.double(D), Nt.lt.le1(Pk.lenn(os), D, h1), Nt.LE2(D))

# the bytes after a chunk: its window os, then the bytes before it
def TDG(+Q: Nat, +os: List<&2, U32>, +G1: List<&2, U32>) -> {Lk.lapp(Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G1)) == Lk.lapp(os, G1) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.lapp(Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G1)), Lk.lapp(Lk.lapp(Wo.tk(Q, os), Wo.dp(Q, os)), G1), Lk.lapp(os, G1),
    Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Wo.tk(Q, os), Wo.dp(Q, os)), G1), Lk.lapp(Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G1)), Lk.lapp.assoc(Wo.tk(Q, os), Wo.dp(Q, os), G1)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G1), Lk.lapp(Wo.tk(Q, os), Wo.dp(Q, os)), os, Wo.tk.dp(Q, os)))

# one chunk more: its job done
def RCJ.r(+z: List<&2, U32>, +s0: La.Sm, +e0: Nat, +lim: U32, +Q: Nat, +inb: U32, +eof: Bool, +vs: U32, +j1: List<&2, Lj.Jm>, +T1: Arr.D.BT, +W1: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +key1: U32, +t: Arr.D.BT, +pos: U32, +bp: U32, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {U32.to_nat(C.hist()) == Q : Nat},
    +hr: {Bool.and(Arr.AR.perf(1n+e0, t), Rep.rep(T1, 1n+e0, t, os)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hT1: {Tb.TW(T1, W1) == True{} : Bool}, +rs1: List<&2, La.Rm>, +s1: La.Sm, +rc1: La.RC<s0, rs1, s1>, +al1: aln(z, rs1, j1), +hq1: {La.sq(s1) == key1 : U32}, +hd1: {La.sD(s1) == D1 : List<&2, U32>},
    +G1: List<&2, U32>, +X0: List<&2, U32>, +hw1: {Pk.lenn(W1) == Q : Nat}, +by1: Lp0.BYL(1n+e0, Q, X0, rs1, Lk.lapp(W1, G1)), +sw: Ws.SFX(os, W1),
    +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +D2: List<&2, U32>, +pc: Pc.PCR<W1, ms, qs, os, tp>, +eD: {D == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, +epk: {C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}) == C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))} : C.Pk},
    -jr0: C.Jr, +hj0: {jr0 == C.res1(C.Jb{W.Wz{Lacc.ckr(bp), Arr.AR.toArr(t), pos, W.PHead{}, False{}}, ms, Arr.AR.toArr(T1), inb, eof, vs, key1}) : C.Jr}, h: Lr1.RES(1n+e0, os, qs, tp, pos, Lacc.ckr(bp), W.PHead{}, False{}, inb, eof, vs, key1, jr0)) -> RJ<z, s0, 1n+e0, X0, Con{Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1}, Q, Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G1), D, Lj.kb(bp, inb)>:
  match h:
    case (+y, +r1):
      match r1:
        case (+hy, +hj):
          RJ{Con{La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key1}, rs1}, La.nxm(s1, La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key1}), La.N1{rs1, s1, rc1, La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key1}, {==}, {==}, Equal.sym(U32, La.sq(s1), key1, hq1), OK1(s1, y, pos, bp, qs, tp, D2, D, inb, eof, vs, key1, D1, hd1, HU(lim, os, tp, Lpk.PLE(W1, ms, qs, os, tp, pc), hO), eD, epk)}, (Equal.trans(C.Jr, La.jr(La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key1}), jr0, C.res1(C.Jb{W.Wz{Lacc.ckr(bp), Arr.AR.toArr(t), pos, W.PHead{}, False{}}, ms, Arr.AR.toArr(T1), inb, eof, vs, key1}), Equal.sym(C.Jr, jr0, La.jr(La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key1}), hj), hj0), al1),
            SQN(s1, y, pos, bp, qs, tp, D2, D, inb, eof, vs, key1), SDN(s1, y, pos, bp, qs, tp, D2, D, inb, eof, vs, key1), Wo.tk.len(Q, os, hB),
            (Lk.lapp(W1, G1), (by1, (os, (W1, (G1, (Rs.OB.mk(1n+e0, h3, y, Arr.BP.and.l(Arr.AR.perf(1n+e0, y), Rs.BA(1n+e0, y, os), hy), os, HOB(e0, lim, os, hO, hlim), Arr.BP.and.r(Arr.AR.perf(1n+e0, y), Rs.BA(1n+e0, y, os), hy)), (hat, (hB, ({==}, (hw1, (sw, TDG(Q, os, G1))))))))))))}

# its pieces
def RCJ.p(+z: List<&2, U32>, +s0: La.Sm, +e0: Nat, +lim: U32, +Q: Nat, +inb: U32, +eof: Bool, +vs: U32, +j1: List<&2, Lj.Jm>, +T1: Arr.D.BT, +W1: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +key1: U32, +t: Arr.D.BT, +pos: U32, +bp: U32, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {U32.to_nat(C.hist()) == Q : Nat},
    +hr: {Bool.and(Arr.AR.perf(1n+e0, t), Rep.rep(T1, 1n+e0, t, os)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hT1: {Tb.TW(T1, W1) == True{} : Bool}, +rs1: List<&2, La.Rm>, +s1: La.Sm, +rc1: La.RC<s0, rs1, s1>, +al1: aln(z, rs1, j1), +hq1: {La.sq(s1) == key1 : U32}, +hd1: {La.sD(s1) == D1 : List<&2, U32>}, +hw1: {Pk.lenn(W1) == Q : Nat},
    +G1: List<&2, U32>, +X0: List<&2, U32>, +by1: Lp0.BYL(1n+e0, Q, X0, rs1, Lk.lapp(W1, G1)), +sw: Ws.SFX(os, W1),
    +pk: Lpk.PKR<W1, D1, ms, os, D>) -> RJ<z, s0, 1n+e0, X0, Con{Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1}, Q, Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G1), D, Lj.kb(bp, inb)>:
  match pk:
    case Lpk.PKR{+qs, +tp, +D2, +pc, +eD, +epk}:
      +hW1 = Equal.trans(Nat, U32.to_nat(C.hist()), Q, Pk.lenn(W1), hQ, Equal.sym(Nat, Pk.lenn(W1), Q, hw1))
      RCJ.r(z, s0, e0, lim, Q, inb, eof, vs, j1, T1, W1, done1, D1, key1, t, pos, bp, ms, os, done, D, h3, hlim, hQ, hr, hat, hO, hB, hT1, rs1, s1, rc1, al1, hq1, hd1, G1, X0, hw1, by1, sw, qs, tp, D2, pc, eD, epk, C.res1(C.Jb{W.Wz{Lacc.ckr(bp), Arr.AR.toArr(t), pos, W.PHead{}, False{}}, ms, Arr.AR.toArr(T1), inb, eof, vs, key1}), {==},
        Lr1.RES1(T1, Tb.gt.p(T1, 256n, W1, Pk.lenn(W1), hT1), Tb.gt.b(T1, 256n, W1, Pk.lenn(W1), hT1), W1, ms, qs, os, tp, hW1, pc, 1n+e0, h3, t, hr, HL(e0, lim, os, hO, hlim), pos, hat, Lacc.ckr(bp), W.PHead{}, False{}, inb, eof, vs, key1))

# one chunk more
def RCJ.s(+z: List<&2, U32>, +s0: La.Sm, +e0: Nat, +lim: U32, +Q: Nat, +inb: U32, +eof: Bool, +vs: U32, +j1: List<&2, Lj.Jm>, +T1: Arr.D.BT, +W1: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +key1: U32, +t: Arr.D.BT, +pos: U32, +bp: U32, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {U32.to_nat(C.hist()) == Q : Nat},
    +hr: {Bool.and(Arr.AR.perf(1n+e0, t), Rep.rep(T1, 1n+e0, t, os)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hT1: {Tb.TW(T1, W1) == True{} : Bool}, +ps: Lg1.PS<W1, done1, D1, ms, os, done, D>, +G1: List<&2, U32>, +X0: List<&2, U32>,
    ih: RJ<z, s0, 1n+e0, X0, j1, Q, W1, G1, D1, key1>) -> RJ<z, s0, 1n+e0, X0, Con{Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1}, Q, Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G1), D, Lj.kb(bp, inb)>:
  match ih:
    case RJ{+rs1, +s1, +rc1, +al1, +hq1, +hd1, +hw1, +by1}:
      RCJ.p(z, s0, e0, lim, Q, inb, eof, vs, j1, T1, W1, done1, D1, key1, t, pos, bp, ms, os, done, D, h3, hlim, hQ, hr, hat, hO, hB, hT1, rs1, s1, rc1, al1, hq1, hd1, hw1, G1, X0, by1, Lp0.PSX(W1, done1, D1, ms, os, done, D, ps), Lpk.PK(W1, done1, D1, ms, os, done, D, ps))

def RCJ.f(fu: Nat, +z: List<&2, U32>, +s0: La.Sm, +e0: Nat, +lim: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +key: U32,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +hW0: {Pk.lenn(W0) == Q : Nat}, +hk0: {key0 == La.sq(s0) : U32}, +hD0: {D0 == La.sD(s0) : List<&2, U32>},
    +j: Lj.JL<e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key>, +hf: {Nat.is_lt(JLZ(e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key, j), fu) == True{} : Bool}) -> RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), jl, Q, W, G, D, key>:
  match fu j:
    case 0n j:
      Nt.lt0.no(RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), jl, Q, W, G, D, key>, JLZ(e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key, j), hf)
    case 1n+(+u) Lj.L0{+e1, +e2, +e3, +e4, +e5, +e6, +e7}:
      %Equal.sym(List<&2, Lj.Jm>, jl, [], e1) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), _, Q, W, G, D, key>
      %Equal.sym(List<&2, U32>, W, W0, e3) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), [], Q, _, G, D, key>
      %Equal.sym(List<&2, U32>, G, G0, e4) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), [], Q, W0, _, D, key>
      %Equal.sym(List<&2, U32>, D, D0, e6) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), [], Q, W0, G0, _, key>
      %Equal.sym(U32, key, key0, e7) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), [], Q, W0, G0, D0, _>
      RJ{[], s0, La.N0{{==}, {==}}, {==}, Equal.sym(U32, key0, La.sq(s0), hk0), Equal.sym(List<&2, U32>, D0, La.sD(s0), hD0), hW0, {==}}
    case 1n+(+u) Lj.L1{+j1, +T1, +W1, +G1, +done1, +D1, +key1, +pv, +t, +pos, +bp, +ms, +os, +e1, +hr, +hat, +hO, +hB, +hT1, +ps, +e3, +e4, +e7}:
      %Equal.sym(List<&2, Lj.Jm>, jl, Con{Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1}, e1) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), _, Q, W, G, D, key>
      %Equal.sym(List<&2, U32>, W, Wo.tk(Q, os), e3) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), Con{Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1}, Q, _, G, D, key>
      %Equal.sym(List<&2, U32>, G, Lk.lapp(Wo.dp(Q, os), G1), e4) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), Con{Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1}, Q, Wo.tk(Q, os), _, D, key>
      %Equal.sym(U32, key, Lj.kb(bp, inb), e7) : RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), Con{Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1}, Q, Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G1), D, _>
      RCJ.s(z, s0, e0, lim, Q, inb, eof, vs, j1, T1, W1, done1, D1, key1, t, pos, bp, ms, os, done, D, h3, hlim, hQ, hr, hat, hO, hB, hT1, ps, G1, Lk.lapp(W0, G0),
        RCJ.f(u, z, s0, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, j1, T1, W1, G1, done1, D1, key1, h3, hlim, hQ, hW0, hk0, hD0, pv, hf))

# Exported: the chunks' jobs of a region, done, as lac's run of chunks from
# the chain s0 at the region's key
def RCJ(+z: List<&2, U32>, +s0: La.Sm, +e0: Nat, +lim: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +key: U32,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +hW0: {Pk.lenn(W0) == Q : Nat}, +hk0: {key0 == La.sq(s0) : U32}, +hD0: {D0 == La.sD(s0) : List<&2, U32>},
    +j: Lj.JL<e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key>) -> RJ<z, s0, 1n+e0, Lk.lapp(W0, G0), jl, Q, W, G, D, key>:
  +m = JLZ(e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key, j)
  RCJ.f(1n+m, z, s0, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key, h3, hlim, hQ, hW0, hk0, hD0, j, Nt.lt.self(m))
