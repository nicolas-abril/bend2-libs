# The trailers of a region (chain.bend's pk_loop): from the CRC and count of
# the member's bytes before the region, every member that ends in it passes,
# and the CRC and count after the last end are right (PK). Written by
# gen_lreg.py from lpk.in.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/b0list.bend as B0
import ../../../deflate/proof/cr2.bend as Cr2
import ../../../deflate/proof/cr5.bend as Cr5
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/tables.bend as Tb
import ../../../deflate/proof/wdi.bend as Wi
import ../../../gzip-frame/SPEC.bend as G
import ../../../gzip-frame/proof/gs5.bend as G5
import ../../../gzip-frame/proof/gsd.bend as Gd
import ../../../gzip-frame/proof/gzm.bend as Gm
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gzwi.bend as Gwi
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ../comb.bend as Cm
import ./lcomb.bend as Lco
import ./lgr.bend as Lg1
import ./lpc.bend as Pc


# reverse, by one more element
def rgo(xs: List<&2, C.Pc>, +acc: List<&2, C.Pc>, +ys: List<&2, C.Pc>) -> {List.reverse.go(&2, C.Pc, xs, List.append(&2, C.Pc, acc, ys)) == List.append(&2, C.Pc, List.reverse.go(&2, C.Pc, xs, acc), ys) : List<&2, C.Pc>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      rgo(t, Con{h, acc}, ys)

def bad1(ys: List<&2, C.Pc>, +pos: U32, +size: Bool) -> {C.pk_loop(ys, C.PBad{pos, size}) == C.PBad{pos, size} : C.Pk}:
  match ys:
    case Nil{}:
      {==}
    case Con{C.Pc{+p, +c, +n, +tc, +ts}, +t}:
      {==}

def pka(xs: List<&2, C.Pc>, +ys: List<&2, C.Pc>, st: C.Pk) -> {C.pk_loop(List.append(&2, C.Pc, xs, ys), st) == C.pk_loop(ys, C.pk_loop(xs, st)) : C.Pk}:
  match xs:
    case Nil{}:
      {==}
    case Con{C.Pc{+pos, +c, +n, +tc, +ts}, +t}:
      match st:
        case C.POk{+crc, +cnt}:
          pka(t, ys, C.pk_size(U32.is_eq((cnt + n : U32), ts), crc, c, n, tc, pos))
        case C.PBad{+p, +size}:
          Equal.sym(C.Pk, C.pk_loop(ys, C.PBad{p, size}), C.PBad{p, size}, bad1(ys, p, size))

# the pieces then one more
def pk1(+q: C.Pc, +qs: List<&2, C.Pc>, +st: C.Pk) -> {C.pk_loop(List.reverse(&2, C.Pc, Con{q, qs}), st) == C.pk_loop([q], C.pk_loop(List.reverse(&2, C.Pc, qs), st)) : C.Pk}:
  Equal.trans(C.Pk, C.pk_loop(List.reverse(&2, C.Pc, Con{q, qs}), st), C.pk_loop(List.append(&2, C.Pc, List.reverse(&2, C.Pc, qs), [q]), st), C.pk_loop([q], C.pk_loop(List.reverse(&2, C.Pc, qs), st)),
    Equal.cong(List<&2, C.Pc>, C.Pk, l => C.pk_loop(l, st), List.reverse(&2, C.Pc, Con{q, qs}), List.append(&2, C.Pc, List.reverse(&2, C.Pc, qs), [q]), rgo(qs, [], [q])), pka(List.reverse(&2, C.Pc, qs), [q], st))

# a piece tp after the member's bytes D2: its CRC and count joined to theirs
def JC(+D2: List<&2, U32>, +tp: List<&2, U32>, +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Cm.comb(Crc32.list(0, D2), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp))) == Crc32.list(0, List.append(&2, U32, D2, Lk.rev_onto(tp, []))) : U32}:
  +tf = Cr5.tn.fn(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n), {==}, hU)
  Lco.JOIN(0, D2, Lk.rev_onto(tp, []), U32.from_nat(Pk.lenn(tp)), Equal.trans(Nat, U32.to_nat(U32.from_nat(Pk.lenn(tp))), Pk.lenn(tp), List.length(&2, U32, Lk.rev_onto(tp, [])), tf,
    Equal.trans(Nat, Pk.lenn(tp), Pk.lenn(Lk.rev_onto(tp, [])), List.length(&2, U32, Lk.rev_onto(tp, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(tp, [])), Pk.lenn(tp), B0.len.r0(tp)), Equal.sym(Nat, List.length(&2, U32, Lk.rev_onto(tp, [])), Pk.lenn(Lk.rev_onto(tp, [])), H2.lenL(Lk.rev_onto(tp, []))))))

def JN(+D2: List<&2, U32>, +tp: List<&2, U32>, +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {(U32.from_nat(List.length(&2, U32, D2)) + U32.from_nat(Pk.lenn(tp)) : U32) == U32.from_nat(List.length(&2, U32, List.append(&2, U32, D2, Lk.rev_onto(tp, [])))) : U32}:
  Gd.MC.cnt(D2, tp, U32.from_nat(Pk.lenn(tp)), Cr5.tn.fn(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n), {==}, hU))

# A region's members
# ------------------

def UEQ(+a: U32, +b: U32, +e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{}, Equal.cong(U32, Bool, x => U32.is_eq(x, b), a, b, e), Nt.ueqr(b))

# a good piece
def PKS(+pos: U32, +D2: List<&2, U32>, +tp: List<&2, U32>, +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +o: List<&2, U32>, +hob: {Sp.is_bytes(o) == True{} : Bool}, +eo: {o == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>})
    -> {C.pk_loop([C.Pc{pos, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), G.crc32(o), U32.from_nat(List.length(&2, U32, o))}], C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}) == C.POk{0, 0} : C.Pk}:
  +c = Crc32.list(0, Lk.rev_onto(tp, []))
  +n = U32.from_nat(Pk.lenn(tp))
  +ts = U32.from_nat(List.length(&2, U32, o))
  +cn = U32.from_nat(List.length(&2, U32, D2))
  +en = Equal.trans(U32, (cn + n : U32), U32.from_nat(List.length(&2, U32, List.append(&2, U32, D2, Lk.rev_onto(tp, [])))), ts, JN(D2, tp, hU), Equal.cong(List<&2, U32>, U32, l => U32.from_nat(List.length(&2, U32, l)), List.append(&2, U32, D2, Lk.rev_onto(tp, [])), o, Equal.sym(List<&2, U32>, o, List.append(&2, U32, D2, Lk.rev_onto(tp, [])), eo)))
  +ec = Equal.trans(U32, Cm.comb(Crc32.list(0, D2), c, n), Crc32.list(0, List.append(&2, U32, D2, Lk.rev_onto(tp, []))), G.crc32(o), JC(D2, tp, hU), Equal.trans(U32, Crc32.list(0, List.append(&2, U32, D2, Lk.rev_onto(tp, []))), Crc32.list(0, o), G.crc32(o), Equal.cong(List<&2, U32>, U32, l => Crc32.list(0, l), List.append(&2, U32, D2, Lk.rev_onto(tp, [])), o, Equal.sym(List<&2, U32>, o, List.append(&2, U32, D2, Lk.rev_onto(tp, [])), eo)), Equal.sym(U32, G.crc32(o), Crc32.list(0, o), G5.CRE(o, hob))))
  Equal.trans(C.Pk, C.pk_size(U32.is_eq((cn + n : U32), ts), Crc32.list(0, D2), c, n, G.crc32(o), pos), C.pk_size(True{}, Crc32.list(0, D2), c, n, G.crc32(o), pos), C.POk{0, 0},
    Equal.cong(Bool, C.Pk, b => C.pk_size(b, Crc32.list(0, D2), c, n, G.crc32(o), pos), U32.is_eq((cn + n : U32), ts), True{}, UEQ((cn + n : U32), ts, en)),
    Equal.cong(Bool, C.Pk, b => C.pk_crc(b, pos), U32.is_eq(Cm.comb(Crc32.list(0, D2), c, n), G.crc32(o)), True{}, UEQ(Cm.comb(Crc32.list(0, D2), c, n), G.crc32(o), ec)))

# the pieces qs, the member's bytes D2 before the last of them ended, and
# the bytes tp after it
type PKR<-W: List<&2, U32>, -D1: List<&2, U32>, -ms: List<&2, C.Mk>, -os: List<&2, U32>, -D: List<&2, U32>> is Data:
  PKR{qs: List<&2, C.Pc>, tp: List<&2, U32>, D2: List<&2, U32>, pc: Pc.PCR<W, ms, qs, os, tp>, eD: {D == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, epk: {C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}) == C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))} : C.Pk}}

def PLA(+os: List<&2, U32>, +tp: List<&2, U32>, +X: List<&2, U32>, +e: {os == Lk.lapp(tp, X) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(tp), 1n+Pk.lenn(os)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(tp), 1n+Pk.lenn(os)), Nat.is_lt(Pk.lenn(tp), 1n+Nat.add(Pk.lenn(tp), Pk.lenn(X))), True{},
    Equal.cong(Nat, Bool, v => Nat.is_lt(Pk.lenn(tp), 1n+v), Pk.lenn(os), Nat.add(Pk.lenn(tp), Pk.lenn(X)), Equal.trans(Nat, Pk.lenn(os), Pk.lenn(Lk.lapp(tp, X)), Nat.add(Pk.lenn(tp), Pk.lenn(X)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), os, Lk.lapp(tp, X), e), Lg1.lapp.len(tp, X))), Nt.le.addr(Pk.lenn(tp), Pk.lenn(X)))

def PCE(+os: List<&2, U32>, +tp: List<&2, U32>, +X: List<&2, U32>, +Y: List<&2, U32>, +os2: List<&2, U32>, +e: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +e3: {os == Lk.lapp(tp, X) : List<&2, U32>}) -> {os2 == Lk.lapp(Lk.lapp(Y, tp), X) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, os2, Lk.lapp(Y, os), Lk.lapp(Lk.lapp(Y, tp), X), e, Equal.trans(List<&2, U32>, Lk.lapp(Y, os), Lk.lapp(Y, Lk.lapp(tp, X)), Lk.lapp(Lk.lapp(Y, tp), X), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(Y, l), os, Lk.lapp(tp, X), e3),
    Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Y, tp), X), Lk.lapp(Y, Lk.lapp(tp, X)), Lk.lapp.assoc(Y, tp, X))))

# the pieces are in the region
def PLE(+W: List<&2, U32>, -ms: List<&2, C.Mk>, -qs: List<&2, C.Pc>, +os: List<&2, U32>, +tp: List<&2, U32>, pc: Pc.PCR<W, ms, qs, os, tp>) -> {Nat.is_lt(Pk.lenn(tp), 1n+Pk.lenn(os)) == True{} : Bool}:
  match pc:
    case Pc.R0{+e1, +e2, +e3}:
      PLA(os, tp, W, e3)
    case Pc.R1{+ms1, +qs1, +os1, +tp1, +pv, +pos, +c, +s, +hat, +e1, +e2, +e3}:
      PLA(os, tp, os1, e3)

# more bytes
def PCX(+W: List<&2, U32>, -ms: List<&2, C.Mk>, -qs: List<&2, C.Pc>, +os: List<&2, U32>, +tp: List<&2, U32>, +Y: List<&2, U32>, +os2: List<&2, U32>, +e: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, pc: Pc.PCR<W, ms, qs, os, tp>) -> Pc.PCR<W, ms, qs, os2, Lk.lapp(Y, tp)>:
  match pc:
    case Pc.R0{+e1, +e2, +e3}:
      Pc.R0{e1, e2, PCE(os, tp, W, Y, os2, e, e3)}
    case Pc.R1{+ms1, +qs1, +os1, +tp1, +pv, +pos, +c, +s, +hat, +e1, +e2, +e3}:
      Pc.R1{ms1, qs1, os1, tp1, pv, pos, c, s, hat, e1, e2, PCE(os, tp, os1, Y, os2, e, e3)}

def RAY(+D2: List<&2, U32>, +tp: List<&2, U32>, +Y: List<&2, U32>, +Da: List<&2, U32>, +D: List<&2, U32>, +ea: {Da == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, +e: {D == List.append(&2, U32, Da, Lk.rev_onto(Y, [])) : List<&2, U32>}) -> {D == List.append(&2, U32, D2, Lk.rev_onto(Lk.lapp(Y, tp), [])) : List<&2, U32>}:
  +RY = Lk.rev_onto(Y, [])
  Equal.trans(List<&2, U32>, D, List.append(&2, U32, Da, RY), List.append(&2, U32, D2, Lk.rev_onto(Lk.lapp(Y, tp), [])), e, Equal.trans(List<&2, U32>, List.append(&2, U32, Da, RY), List.append(&2, U32, List.append(&2, U32, D2, Lk.rev_onto(tp, [])), RY), List.append(&2, U32, D2, Lk.rev_onto(Lk.lapp(Y, tp), [])), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, l, RY), Da, List.append(&2, U32, D2, Lk.rev_onto(tp, [])), ea),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, D2, Lk.rev_onto(tp, [])), RY), List.append(&2, U32, D2, List.append(&2, U32, Lk.rev_onto(tp, []), RY)), List.append(&2, U32, D2, Lk.rev_onto(Lk.lapp(Y, tp), [])), Gwi.APPA(D2, Lk.rev_onto(tp, []), RY), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, D2, l), List.append(&2, U32, Lk.rev_onto(tp, []), RY), Lk.rev_onto(Lk.lapp(Y, tp), []),
      Equal.sym(List<&2, U32>, Lk.rev_onto(Lk.lapp(Y, tp), []), List.append(&2, U32, Lk.rev_onto(tp, []), RY), Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.lapp(Y, tp), []), Lk.rev_onto(tp, RY), List.append(&2, U32, Lk.rev_onto(tp, []), RY), Wp.roapp(Y, tp, []),
        Equal.trans(List<&2, U32>, Lk.rev_onto(tp, RY), Lk.lapp(Lk.rev_onto(tp, []), RY), List.append(&2, U32, Lk.rev_onto(tp, []), RY), Wi.ROL(tp, [], RY), Gm.LA(Lk.rev_onto(tp, []), RY))))))))

def PK.g(+W: List<&2, U32>, +D1: List<&2, U32>, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +Da: List<&2, U32>, +D: List<&2, U32>, +Y: List<&2, U32>, +os2: List<&2, U32>, +e2: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +e4: {D == List.append(&2, U32, Da, Lk.rev_onto(Y, [])) : List<&2, U32>}, r: PKR<W, D1, ms, os, Da>) -> PKR<W, D1, ms, os2, D>:
  match r:
    case PKR{+qs, +tp, +D2, +pc, +eD, +epk}:
      PKR{qs, Lk.lapp(Y, tp), D2, PCX(W, ms, qs, os, tp, Y, os2, e2, pc), RAY(D2, tp, Y, Da, D, eD, e4), epk}

# one more end
def PK.m(+W: List<&2, U32>, +D1: List<&2, U32>, +ms1: List<&2, C.Mk>, +os: List<&2, U32>, +pos: U32, +o: List<&2, U32>, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hob: {Sp.is_bytes(o) == True{} : Bool}, r: PKR<W, D1, ms1, os, o>) -> PKR<W, D1, Con{C.Mk{pos, G.crc32(o), U32.from_nat(List.length(&2, U32, o))}, ms1}, os, []>:
  match r:
    case PKR{+qs, +tp, +D2, +pc, +eD, +epk}:
      +q : C.Pc = C.Pc{pos, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), G.crc32(o), U32.from_nat(List.length(&2, U32, o))}
      +hU = Nt.lelt(Pk.lenn(tp), Pk.lenn(os), Arr.C4.Nat.up(32n, 1n), PLE(W, ms1, qs, os, tp, pc), Equal.trans(Bool, Nat.is_lt(Pk.lenn(os), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(pos), Arr.C4.Nat.up(32n, 1n)), True{},
        Equal.cong(Nat, Bool, v => Nat.is_lt(v, Arr.C4.Nat.up(32n, 1n)), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)), Tb.xb(pos)))
      PKR{Con{q, qs}, [], [], Pc.R1{ms1, qs, os, tp, pc, pos, G.crc32(o), U32.from_nat(List.length(&2, U32, o)), hat, {==}, {==}, {==}}, {==},
        Equal.trans(C.Pk, C.pk_loop(List.reverse(&2, C.Pc, Con{q, qs}), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}), C.pk_loop([q], C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))})), C.POk{0, 0}, pk1(q, qs, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}),
          Equal.trans(C.Pk, C.pk_loop([q], C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))})), C.pk_loop([q], C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}), C.POk{0, 0}, Equal.cong(C.Pk, C.Pk, s => C.pk_loop([q], s), C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}), C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}, epk),
            PKS(pos, D2, tp, hU, o, hob, eD)))}

def PKT(-W: List<&2, U32>, -D1: List<&2, U32>, -ms: List<&2, C.Mk>, -ms2: List<&2, C.Mk>, -os: List<&2, U32>, -os2: List<&2, U32>, -D: List<&2, U32>, -D2: List<&2, U32>, +e1: {ms2 == ms : List<&2, C.Mk>}, +e2: {os2 == os : List<&2, U32>}, +e3: {D2 == D : List<&2, U32>}, r: PKR<W, D1, ms, os, D>) -> PKR<W, D1, ms2, os2, D2>:
  %Equal.sym(List<&2, C.Mk>, ms2, ms, e1) : PKR<W, D1, _, os2, D2>
  %Equal.sym(List<&2, U32>, os2, os, e2) : PKR<W, D1, ms, _, D2>
  %Equal.sym(List<&2, U32>, D2, D, e3) : PKR<W, D1, ms, os, _>
  r

def PSZ(-W: List<&2, U32>, -done1: List<&2, U32>, -D1: List<&2, U32>, -ms: List<&2, C.Mk>, -os: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>, ps: Lg1.PS<W, done1, D1, ms, os, done, D>) -> Nat:
  match ps:
    case Lg1.P0{+e1, +e2, +e3, +e4}:
      0n
    case Lg1.PG{+Y, +os1, +Da, +pv, +e2, +e4}:
      1n+PSZ(W, done1, D1, ms, os1, done, Da, pv)
    case Lg1.PM{+ms1, +pos, +donea, +o, +pv, +hat, +hob, +e1, +e3, +e4}:
      1n+PSZ(W, done1, D1, ms1, os, donea, o, pv)

def PK.f(fu: Nat, +W: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +ps: Lg1.PS<W, done1, D1, ms, os, done, D>, +hf: {Nat.is_lt(PSZ(W, done1, D1, ms, os, done, D, ps), fu) == True{} : Bool}) -> PKR<W, D1, ms, os, D>:
  match fu ps:
    case 0n ps:
      Nt.lt0.no(PKR<W, D1, ms, os, D>, PSZ(W, done1, D1, ms, os, done, D, ps), hf)
    case 1n+(+u) Lg1.P0{+e1, +e2, +e3, +e4}:
      PKT(W, D1, [], ms, W, os, D1, D, e1, e2, e4, PKR{[], [], D1, Pc.R0{{==}, {==}, {==}}, Equal.sym(List<&2, U32>, List.append(&2, U32, D1, []), D1, Cr2.app.nil(D1)), {==}})
    case 1n+(+u) Lg1.PG{+Y, +os1, +Da, +pv, +e2, +e4}:
      PK.g(W, D1, ms, os1, Da, D, Y, os, e2, e4, PK.f(u, W, done1, D1, ms, os1, done, Da, pv, hf))
    case 1n+(+u) Lg1.PM{+ms1, +pos, +donea, +o, +pv, +hat, +hob, +e1, +e3, +e4}:
      PKT(W, D1, Con{C.Mk{pos, G.crc32(o), U32.from_nat(List.length(&2, U32, o))}, ms1}, ms, os, os, [], D, e1, {==}, e4, PK.m(W, D1, ms1, os, pos, o, hat, hob, PK.f(u, W, done1, D1, ms1, os, donea, o, pv, hf)))

# Exported: every member that ends in the region passes
def PK(+W: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +ps: Lg1.PS<W, done1, D1, ms, os, done, D>) -> PKR<W, D1, ms, os, D>:
  PK.f(1n+PSZ(W, done1, D1, ms, os, done, D, ps), W, done1, D1, ms, os, done, D, ps, Nt.lt.self(PSZ(W, done1, D1, ms, os, done, D, ps)))

# A wrong trailer
# ---------------
def PKW.c(b: Bool, +pos: U32, +h: {Bool.and(True{}, b) == False{} : Bool}) -> {C.pk_crc(b, pos) == C.PBad{pos, False{}} : C.Pk}:
  match b:
    case True{}:
      Nt.clash.ft({C.pk_crc(True{}, pos) == C.PBad{pos, False{}} : C.Pk}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      {==}

def PKW.s(a: Bool, +crc: U32, +c: U32, +n: U32, +tc: U32, +pos: U32, +h: {Bool.and(a, U32.is_eq(Cm.comb(crc, c, n), tc)) == False{} : Bool}) -> {C.pk_size(a, crc, c, n, tc, pos) == C.PBad{pos, Bool.not(a)} : C.Pk}:
  match a:
    case True{}:
      PKW.c(U32.is_eq(Cm.comb(crc, c, n), tc), pos, h)
    case False{}:
      {==}

# Exported: the member's bytes D are D2 then tp, and its trailer's count s
# or CRC c is not theirs: the region is refused at pos, whatever the pieces
# qs after it are
def PKW(+pos: U32, +D2: List<&2, U32>, +tp: List<&2, U32>, +D: List<&2, U32>, +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +eD: {D == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, +c: U32, +s: U32, +qs: List<&2, C.Pc>, +h: {Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s), U32.is_eq(Crc32.list(0, D), c)) == False{} : Bool})
    -> {C.pk_loop(Con{C.Pc{pos, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), c, s}, qs}, C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}) == C.PBad{pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s))} : C.Pk}:
  +K = U32.from_nat(Pk.lenn(tp))
  +C2 = Crc32.list(0, D2)
  +CT = Crc32.list(0, Lk.rev_onto(tp, []))
  +NJ = (U32.from_nat(List.length(&2, U32, D2)) + K : U32)
  +en = Equal.trans(U32, U32.from_nat(List.length(&2, U32, D)), U32.from_nat(List.length(&2, U32, List.append(&2, U32, D2, Lk.rev_onto(tp, [])))), NJ, Equal.cong(List<&2, U32>, U32, l => U32.from_nat(List.length(&2, U32, l)), D, List.append(&2, U32, D2, Lk.rev_onto(tp, [])), eD), Equal.sym(U32, NJ, U32.from_nat(List.length(&2, U32, List.append(&2, U32, D2, Lk.rev_onto(tp, [])))), JN(D2, tp, hU)))
  +ec = Equal.trans(U32, Crc32.list(0, D), Crc32.list(0, List.append(&2, U32, D2, Lk.rev_onto(tp, []))), Cm.comb(C2, CT, K), Equal.cong(List<&2, U32>, U32, l => Crc32.list(0, l), D, List.append(&2, U32, D2, Lk.rev_onto(tp, [])), eD), Equal.sym(U32, Cm.comb(C2, CT, K), Crc32.list(0, List.append(&2, U32, D2, Lk.rev_onto(tp, []))), JC(D2, tp, hU)))
  +h1 = Equal.trans(Bool, Bool.and(U32.is_eq(NJ, s), U32.is_eq(Cm.comb(C2, CT, K), c)), Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s), U32.is_eq(Cm.comb(C2, CT, K), c)), False{}, Equal.cong(U32, Bool, v => Bool.and(U32.is_eq(v, s), U32.is_eq(Cm.comb(C2, CT, K), c)), NJ, U32.from_nat(List.length(&2, U32, D)), Equal.sym(U32, U32.from_nat(List.length(&2, U32, D)), NJ, en)),
    Equal.trans(Bool, Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s), U32.is_eq(Cm.comb(C2, CT, K), c)), Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s), U32.is_eq(Crc32.list(0, D), c)), False{}, Equal.cong(U32, Bool, v => Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s), U32.is_eq(v, c)), Cm.comb(C2, CT, K), Crc32.list(0, D), Equal.sym(U32, Crc32.list(0, D), Cm.comb(C2, CT, K), ec)), h))
  +P1 = C.pk_size(U32.is_eq(NJ, s), C2, CT, K, c, pos)
  +B1 : C.Pk = C.PBad{pos, Bool.not(U32.is_eq(NJ, s))}
  +B2 : C.Pk = C.PBad{pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s))}
  Equal.trans(C.Pk, C.pk_loop(qs, P1), C.pk_loop(qs, B1), B2, Equal.cong(C.Pk, C.Pk, p => C.pk_loop(qs, p), P1, B1, PKW.s(U32.is_eq(NJ, s), C2, CT, K, c, pos, h1)),
    Equal.trans(C.Pk, C.pk_loop(qs, B1), B1, B2, bad1(qs, pos, Bool.not(U32.is_eq(NJ, s))), Equal.cong(U32, C.Pk, v => C.PBad{pos, Bool.not(U32.is_eq(v, s))}, NJ, U32.from_nat(List.length(&2, U32, D)), Equal.sym(U32, U32.from_nat(List.length(&2, U32, D)), NJ, en))))
