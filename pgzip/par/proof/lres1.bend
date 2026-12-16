# A region resolved (chain.bend's res1): its lanes become its bytes
# (lres.bend's RESOLVE), and the CRC of each piece its members' ends cut it
# into is the piece's, as lpc.bend's PCR names them. What the array holds
# past the region's end is never read (lcrc.bend).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../crc32/crc32.bend as Crc32
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/wend.bend as We
import ../chain.bend as C
import ../resw.bend as Rw
import ./lrep.bend as R
import ./lres.bend as Rs
import ./lcrc.bend as Cr
import ./lpc.bend as Pc

# Lists
# -----

# a list turned twice
def RR(tp: List<&2, U32>, +a: List<&2, U32>, +B: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(tp, a), B) == Lk.rev_onto(a, Lk.lapp(tp, B)) : List<&2, U32>}:
  match tp:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      RR(r, Con{b, a}, B)

def LL(x: List<&2, U32>, +y: List<&2, U32>) -> {Pk.lenn(Lk.lapp(x, y)) == Nat.add(Pk.lenn(x), Pk.lenn(y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(Lk.lapp(r, y)), Nat.add(Pk.lenn(r), Pk.lenn(y)), LL(r, y))

# One piece
# ---------

# from's and pos's difference is the piece's count
def CNT(+tp: List<&2, U32>, +B: List<&2, U32>, +from: U32, +pos: U32, +hf: {U32.to_nat(from) == Pk.lenn(B) : Nat}, +hp: {U32.to_nat(pos) == Pk.lenn(Lk.lapp(tp, B)) : Nat}) -> {U32.to_nat((pos - from : U32)) == Pk.lenn(tp) : Nat}:
  +hn : {Nat.is_lt(U32.to_nat(pos), U32.to_nat(from)) == False{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(Lk.lapp(tp, B)), hp) : {Nat.is_lt(_, U32.to_nat(from)) == False{} : Bool};
     %Equal.sym(Nat, U32.to_nat(from), Pk.lenn(B), hf) : {Nat.is_lt(Pk.lenn(Lk.lapp(tp, B)), _) == False{} : Bool};
     Nt.le.flip(Pk.lenn(B), Pk.lenn(Lk.lapp(tp, B)), Cr.le.app(tp, B)))
  Equal.trans(Nat, U32.to_nat((pos - from : U32)), Nat.sub(U32.to_nat(pos), U32.to_nat(from)), Pk.lenn(tp), Arr.BP.U.sub(pos, from, hn),
    Equal.trans(Nat, Nat.sub(U32.to_nat(pos), U32.to_nat(from)), Nat.sub(Nat.add(Pk.lenn(tp), Pk.lenn(B)), U32.to_nat(from)), Pk.lenn(tp),
      Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(from)), U32.to_nat(pos), Nat.add(Pk.lenn(tp), Pk.lenn(B)), Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(Lk.lapp(tp, B)), Nat.add(Pk.lenn(tp), Pk.lenn(B)), hp, LL(tp, B))),
      Equal.trans(Nat, Nat.sub(Nat.add(Pk.lenn(tp), Pk.lenn(B)), U32.to_nat(from)), Nat.sub(Nat.add(Pk.lenn(tp), Pk.lenn(B)), Pk.lenn(B)), Pk.lenn(tp),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Pk.lenn(tp), Pk.lenn(B)), z), U32.to_nat(from), Pk.lenn(B), hf), We.SUBADD(Pk.lenn(B), Pk.lenn(tp)))))

# its CRC: os, the region's bytes up to the piece's end, under the rest, top
def PIECE(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +top: List<&2, U32>, +tp: List<&2, U32>, +B: List<&2, U32>, +os: List<&2, U32>, +eo: {os == Lk.lapp(tp, B) : List<&2, U32>}, +OS: List<&2, U32>, +eO: {OS == Lk.lapp(top, os) : List<&2, U32>}, +hb: {Rs.BA(e, y, OS) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(OS), Lk.Bd(e)) == True{} : Bool}, +from: U32, +pos: U32, +hf: {U32.to_nat(from) == Pk.lenn(B) : Nat}, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat})
    -> {Crc32.fast(Arr.AR.toArr(y), from, (pos - from : U32), 0) == (Arr.AR.toArr(y), Crc32.list(0, Lk.rev_onto(tp, []))) : Array<U32> & U32}:
  +xs = Lk.rev_onto(tp, [])
  +e1 = Equal.trans(List<&2, U32>, OS, Lk.lapp(top, os), Lk.lapp(top, Lk.rev_onto(xs, B)), eO,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.lapp(top, z), os, Lk.rev_onto(xs, B), Equal.trans(List<&2, U32>, os, Lk.lapp(tp, B), Lk.rev_onto(xs, B), eo, Equal.sym(List<&2, U32>, Lk.rev_onto(xs, B), Lk.lapp(tp, B), RR(tp, [], B)))))
  +hp1 = Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(os), Pk.lenn(Lk.lapp(tp, B)), hp, Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), os, Lk.lapp(tp, B), eo))
  Cr.CRC(e, h2, y, hy, top, xs, B, (%e1 : {Rs.BA(e, y, _) == True{} : Bool}; hb), (%e1 : {Nat.is_lt(Pk.lenn(_), Lk.Bd(e)) == True{} : Bool}; hO), from, hf, (pos - from : U32),
    Equal.trans(Nat, U32.to_nat((pos - from : U32)), Pk.lenn(tp), Pk.lenn(xs), CNT(tp, B, from, pos, hf, hp1), Equal.sym(Nat, Pk.lenn(xs), Pk.lenn(tp), Lk.ro.len0(tp))), 0)

# its count as the program has it
def CNU(+tp: List<&2, U32>, +d: U32, +h: {U32.to_nat(d) == Pk.lenn(tp) : Nat}) -> {d == U32.from_nat(Pk.lenn(tp)) : U32}:
  Equal.trans(U32, d, U32.from_nat(U32.to_nat(d)), U32.from_nat(Pk.lenn(tp)), Equal.sym(U32, U32.from_nat(U32.to_nat(d)), d, Nt.fn.tn(d)), Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(d), Pk.lenn(tp), h))

# All pieces
# ----------

# where the last piece starts: the last end, or the window's, h (32768,
# which the proofs never unfold)
def lastp(ms: List<&2, C.Mk>, +h: U32) -> U32:
  match ms:
    case Nil{}:
      h
    case Con{C.Mk{+pos, c, s}, t}:
      pos

# the bytes before the last piece
def BAS(+os: List<&2, U32>, +tp: List<&2, U32>, +p: U32) -> Data:
  Sigma<&2, &2, List<&2, U32>, B => Sigma<&2, &2, {os == Lk.lapp(tp, B) : List<&2, U32>}, _ => {U32.to_nat(p) == Pk.lenn(B) : Nat}>>

def BASE(+W: List<&2, U32>, +ms: List<&2, C.Mk>, -qs: List<&2, C.Pc>, +os: List<&2, U32>, +tp: List<&2, U32>, +h: U32, +hW: {U32.to_nat(h) == Pk.lenn(W) : Nat}, pc: Pc.PCR<W, ms, qs, os, tp>) -> BAS(os, tp, lastp(ms, h)):
  match pc:
    case Pc.R0{+e1, +e2, +e3}:
      (W, (e3, (%Equal.sym(List<&2, C.Mk>, ms, [], e1) : {U32.to_nat(lastp(_, h)) == Pk.lenn(W) : Nat}; hW)))
    case Pc.R1{+ms1, +qs1, +os1, +tp1, +pv, +pos, +c, +s, +hat, +e1, +e2, +e3}:
      (os1, (e3, (%Equal.sym(List<&2, C.Mk>, ms, Con{C.Mk{pos, c, s}, ms1}, e1) : {U32.to_nat(lastp(_, h)) == Pk.lenn(os1) : Nat}; hat)))

# the last piece's CRC, from BASE
def LASTP(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +top: List<&2, U32>, +tp: List<&2, U32>, +os: List<&2, U32>, +OS: List<&2, U32>, +eO: {OS == Lk.lapp(top, os) : List<&2, U32>}, +hb: {Rs.BA(e, y, OS) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(OS), Lk.Bd(e)) == True{} : Bool}, +from: U32, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +b: BAS(os, tp, from))
    -> Sigma<&2, &2, {Crc32.fast(Arr.AR.toArr(y), from, (pos - from : U32), 0) == (Arr.AR.toArr(y), Crc32.list(0, Lk.rev_onto(tp, []))) : Array<U32> & U32}, _ => {(pos - from : U32) == U32.from_nat(Pk.lenn(tp)) : U32}>:
  match b:
    case (+B, +b1):
      match b1:
        case (+eo, +hf):
          (PIECE(e, h2, y, hy, top, tp, B, os, eo, OS, eO, hb, hO, from, pos, hf, hp), CNU(tp, (pos - from : U32), CNT(tp, B, from, pos, hf, Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(os), Pk.lenn(Lk.lapp(tp, B)), hp, Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), os, Lk.lapp(tp, B), eo)))))

# one step of po_loop, its CRC and count known
def STEP(-o: Array<U32>, +ps: List<&2, C.Pc>, +from: U32, +pos: U32, +c: U32, +s: U32, +t: List<&2, C.Mk>, +crc: U32, +n: U32, +h: Sigma<&2, &2, {Crc32.fast(o, from, (pos - from : U32), 0) == (o, crc) : Array<U32> & U32}, _ => {(pos - from : U32) == n : U32}>)
    -> {C.po_loop(Con{C.Mk{pos, c, s}, t}, C.Po{o, ps, from}) == C.po_loop(t, C.Po{o, Con{C.Pc{pos, crc, n, c, s}, ps}, pos}) : C.Po}:
  match h:
    case (+h1, +h3):
      Equal.trans(C.Po, C.po_loop(t, C.po_put(Crc32.fast(o, from, (pos - from : U32), 0), ps, from, pos, c, s)), C.po_loop(t, C.po_put((o, crc), ps, from, pos, c, s)), C.po_loop(t, C.Po{o, Con{C.Pc{pos, crc, n, c, s}, ps}, pos}),
        Equal.cong(Array<U32> & U32, C.Po, r => C.po_loop(t, C.po_put(r, ps, from, pos, c, s)), Crc32.fast(o, from, (pos - from : U32), 0), (o, crc), h1),
        Equal.cong(U32, C.Po, z => C.po_loop(t, C.Po{o, Con{C.Pc{pos, crc, z, c, s}, ps}, pos}), (pos - from : U32), n, h3))

def mlen(ms: List<&2, C.Mk>) -> Nat:
  match ms:
    case Nil{}:
      0n
    case Con{m, t}:
      1n+mlen(t)

# u: more than the ends, for the recursion
def PLOOP(u: Nat, +W: List<&2, U32>, +ms: List<&2, C.Mk>, +qs: List<&2, C.Pc>, +os: List<&2, U32>, +tp: List<&2, U32>, +h: U32, +hW: {U32.to_nat(h) == Pk.lenn(W) : Nat}, pc: Pc.PCR<W, ms, qs, os, tp>, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +top: List<&2, U32>, +OS: List<&2, U32>, +eO: {OS == Lk.lapp(top, os) : List<&2, U32>}, +hb: {Rs.BA(e, y, OS) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(OS), Lk.Bd(e)) == True{} : Bool}, +acc: List<&2, C.Mk>, +hu: {Nat.is_lt(mlen(ms), u) == True{} : Bool})
    -> {C.po_loop(List.reverse.go(&2, C.Mk, ms, acc), C.Po{Arr.AR.toArr(y), [], h}) == C.po_loop(acc, C.Po{Arr.AR.toArr(y), qs, lastp(ms, h)}) : C.Po}:
  match u pc:
    case 0n Pc.R0{+e1, +e2, +e3}:
      %Equal.sym(List<&2, C.Mk>, ms, [], e1) : {C.po_loop(List.reverse.go(&2, C.Mk, _, acc), C.Po{Arr.AR.toArr(y), [], h}) == C.po_loop(acc, C.Po{Arr.AR.toArr(y), qs, lastp(_, h)}) : C.Po}
      %Equal.sym(List<&2, C.Pc>, qs, [], e2) : {C.po_loop(acc, C.Po{Arr.AR.toArr(y), [], h}) == C.po_loop(acc, C.Po{Arr.AR.toArr(y), _, h}) : C.Po}
      {==}
    case 1n+(+v) Pc.R0{+e1, +e2, +e3}:
      %Equal.sym(List<&2, C.Mk>, ms, [], e1) : {C.po_loop(List.reverse.go(&2, C.Mk, _, acc), C.Po{Arr.AR.toArr(y), [], h}) == C.po_loop(acc, C.Po{Arr.AR.toArr(y), qs, lastp(_, h)}) : C.Po}
      %Equal.sym(List<&2, C.Pc>, qs, [], e2) : {C.po_loop(acc, C.Po{Arr.AR.toArr(y), [], h}) == C.po_loop(acc, C.Po{Arr.AR.toArr(y), _, h}) : C.Po}
      {==}
    case 0n Pc.R1{+ms1, +qs1, +os1, +tp1, +pv, +pos, +c, +s, +hat, +e1, +e2, +e3}:
      Arr.C1.Bool.clash.ft({C.po_loop(List.reverse.go(&2, C.Mk, ms, acc), C.Po{Arr.AR.toArr(y), [], h}) == C.po_loop(acc, C.Po{Arr.AR.toArr(y), qs, lastp(ms, h)}) : C.Po}, Equal.trans(Bool, False{}, Nat.is_lt(mlen(ms), 0n), True{}, Equal.sym(Bool, Nat.is_lt(mlen(ms), 0n), False{}, Nt.lt0(mlen(ms))), hu))
    case 1n+(+v) Pc.R1{+ms1, +qs1, +os1, +tp1, +pv, +pos, +c, +s, +hat, +e1, +e2, +e3}:
      +o1 = Equal.trans(List<&2, U32>, OS, Lk.lapp(top, os), Lk.lapp(Lk.lapp(top, tp), os1), eO, Equal.trans(List<&2, U32>, Lk.lapp(top, os), Lk.lapp(top, Lk.lapp(tp, os1)), Lk.lapp(Lk.lapp(top, tp), os1),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.lapp(top, z), os, Lk.lapp(tp, os1), e3), Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(top, tp), os1), Lk.lapp(top, Lk.lapp(tp, os1)), Lk.lapp.assoc(top, tp, os1))))
      +q1 : C.Pc = C.Pc{pos, Crc32.list(0, Lk.rev_onto(tp1, [])), U32.from_nat(Pk.lenn(tp1)), c, s}
      %Equal.sym(List<&2, C.Mk>, ms, Con{C.Mk{pos, c, s}, ms1}, e1) : {C.po_loop(List.reverse.go(&2, C.Mk, _, acc), C.Po{Arr.AR.toArr(y), [], h}) == C.po_loop(acc, C.Po{Arr.AR.toArr(y), qs, lastp(_, h)}) : C.Po}
      %Equal.sym(List<&2, C.Pc>, qs, Con{q1, qs1}, e2) : {C.po_loop(List.reverse.go(&2, C.Mk, ms1, Con{C.Mk{pos, c, s}, acc}), C.Po{Arr.AR.toArr(y), [], h}) == C.po_loop(acc, C.Po{Arr.AR.toArr(y), _, pos}) : C.Po}
      Equal.trans(C.Po, C.po_loop(List.reverse.go(&2, C.Mk, ms1, Con{C.Mk{pos, c, s}, acc}), C.Po{Arr.AR.toArr(y), [], h}), C.po_loop(Con{C.Mk{pos, c, s}, acc}, C.Po{Arr.AR.toArr(y), qs1, lastp(ms1, h)}), C.po_loop(acc, C.Po{Arr.AR.toArr(y), Con{q1, qs1}, pos}),
        PLOOP(v, W, ms1, qs1, os1, tp1, h, hW, pv, e, h2, y, hy, Lk.lapp(top, tp), OS, o1, hb, hO, Con{C.Mk{pos, c, s}, acc}, (%e1 : {Nat.is_lt(mlen(_), 1n+v) == True{} : Bool}; hu)),
        STEP(Arr.AR.toArr(y), qs1, lastp(ms1, h), pos, c, s, acc, Crc32.list(0, Lk.rev_onto(tp1, [])), U32.from_nat(Pk.lenn(tp1)), LASTP(e, h2, y, hy, Lk.lapp(top, tp), tp1, os1, OS, o1, hb, hO, lastp(ms1, h), pos, hat, BASE(W, ms1, qs1, os1, tp1, h, hW, pv))))

# the piece after the last end
def TAIL(-o: Array<U32>, +qs: List<&2, C.Pc>, +from: U32, +pos: U32, -br: D.Br, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32, +crc: U32, +n: U32, +h: Sigma<&2, &2, {Crc32.fast(o, from, (pos - from : U32), 0) == (o, crc) : Array<U32> & U32}, _ => {(pos - from : U32) == n : U32}>)
    -> {C.res_po(C.Po{o, qs, from}, br, pos, ph, last, inb, eof, vs, key) == C.Jr{W.Wz{br, o, pos, ph, last}, List.reverse(&2, C.Pc, qs), crc, n, inb, eof, vs, key} : C.Jr}:
  match h:
    case (+h1, +h3):
      Equal.trans(C.Jr, C.res_got(Crc32.fast(o, from, (pos - from : U32), 0), qs, (pos - from : U32), br, pos, ph, last, inb, eof, vs, key), C.res_got((o, crc), qs, (pos - from : U32), br, pos, ph, last, inb, eof, vs, key), C.Jr{W.Wz{br, o, pos, ph, last}, List.reverse(&2, C.Pc, qs), crc, n, inb, eof, vs, key},
        Equal.cong(Array<U32> & U32, C.Jr, r => C.res_got(r, qs, (pos - from : U32), br, pos, ph, last, inb, eof, vs, key), Crc32.fast(o, from, (pos - from : U32), 0), (o, crc), h1),
        Equal.cong(U32, C.Jr, z => C.Jr{W.Wz{br, o, pos, ph, last}, List.reverse(&2, C.Pc, qs), crc, z, inb, eof, vs, key}, (pos - from : U32), n, h3))

# Exported: the pieces' CRCs and counts of a resolved region
def RESC(+W: List<&2, U32>, +ms: List<&2, C.Mk>, +qs: List<&2, C.Pc>, +os: List<&2, U32>, +tp: List<&2, U32>, +hW: {U32.to_nat(C.hist()) == Pk.lenn(W) : Nat}, +pc: Pc.PCR<W, ms, qs, os, tp>, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, -br: D.Br, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32)
    -> {C.res_crc(W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, ms, inb, eof, vs, key) == C.Jr{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key} : C.Jr}:
  Equal.trans(C.Jr, C.res_po(C.po_loop(List.reverse(&2, C.Mk, ms), C.Po{Arr.AR.toArr(y), [], C.hist()}), br, pos, ph, last, inb, eof, vs, key), C.res_po(C.Po{Arr.AR.toArr(y), qs, lastp(ms, C.hist())}, br, pos, ph, last, inb, eof, vs, key), C.Jr{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key},
    Equal.cong(C.Po, C.Jr, z => C.res_po(z, br, pos, ph, last, inb, eof, vs, key), C.po_loop(List.reverse(&2, C.Mk, ms), C.Po{Arr.AR.toArr(y), [], C.hist()}), C.Po{Arr.AR.toArr(y), qs, lastp(ms, C.hist())}, PLOOP(1n+mlen(ms), W, ms, qs, os, tp, C.hist(), hW, pc, e, h2, y, hy, [], os, {==}, hb, hO, [], Nt.le.refl(mlen(ms)))),
    TAIL(Arr.AR.toArr(y), qs, lastp(ms, C.hist()), pos, br, ph, last, inb, eof, vs, key, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), LASTP(e, h2, y, hy, [], tp, os, os, {==}, hb, hO, lastp(ms, C.hist()), pos, hp, BASE(W, ms, qs, os, tp, C.hist(), hW, pc))))

# res1's result: a resolved region's array y, and its pieces
def RES(+e: Nat, +os: List<&2, U32>, +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +pos: U32, -br: D.Br, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32, -r: C.Jr) -> Data:
  Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, {Bool.and(Arr.AR.perf(e, y), Rs.BA(e, y, os)) == True{} : Bool}, _ =>
    {r == C.Jr{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key} : C.Jr}>>

def RES1.g(+W: List<&2, U32>, +ms: List<&2, C.Mk>, +qs: List<&2, C.Pc>, +os: List<&2, U32>, +tp: List<&2, U32>, +hW: {U32.to_nat(C.hist()) == Pk.lenn(W) : Nat}, +pc: Pc.PCR<W, ms, qs, os, tp>, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, -br: D.Br, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32, -r: Array<U32>, +h: Rs.RW(e, os, r))
    -> RES(e, os, qs, tp, pos, br, ph, last, inb, eof, vs, key, C.res_crc(W.Wz{br, r, pos, ph, last}, ms, inb, eof, vs, key)):
  match h:
    case (+y, +h1):
      match h1:
        case (+er, +hy):
          (y, (hy, Equal.trans(C.Jr, C.res_crc(W.Wz{br, r, pos, ph, last}, ms, inb, eof, vs, key), C.res_crc(W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, ms, inb, eof, vs, key), C.Jr{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key},
            Equal.cong(Array<U32>, C.Jr, a => C.res_crc(W.Wz{br, a, pos, ph, last}, ms, inb, eof, vs, key), r, Arr.AR.toArr(y), er),
            RESC(W, ms, qs, os, tp, hW, pc, e, h2, y, Arr.BP.and.l(Arr.AR.perf(e, y), Rs.BA(e, y, os), hy), Arr.BP.and.r(Arr.AR.perf(e, y), Rs.BA(e, y, os), hy), hO, pos, hp, br, ph, last, inb, eof, vs, key))))

# Exported: res1 on lanes that stand for the region's bytes os through the
# table T
def RES1(+T: Arr.D.BT, +hTp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hT: {Rs.tb(T) == True{} : Bool}, +W: List<&2, U32>, +ms: List<&2, C.Mk>, +qs: List<&2, C.Pc>, +os: List<&2, U32>, +tp: List<&2, U32>, +hW: {U32.to_nat(C.hist()) == Pk.lenn(W) : Nat}, +pc: Pc.PCR<W, ms, qs, os, tp>, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +t: Arr.D.BT, +ht: {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, os)) == True{} : Bool}, +hl: {Nat.is_lt(3n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, -br: D.Br, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32)
    -> RES(e, os, qs, tp, pos, br, ph, last, inb, eof, vs, key, C.res1(C.Jb{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, ms, Arr.AR.toArr(T), inb, eof, vs, key})):
  RES1.g(W, ms, qs, os, tp, hW, pc, e, h2, Nt.lt.le2(Pk.lenn(os), Nat.double(Arr.AR.P2(e)), Lk.Bd(e), Nt.lt.k(3n, Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hl), Nt.LE2(Nat.double(Arr.AR.P2(e)))), pos, hp, br, ph, last, inb, eof, vs, key, Rw.res_w(Arr.AR.toArr(t), pos, Arr.AR.toArr(T)), Rs.RESOLVE(T, hTp, hT, e, h2, t, os, ht, pos, hp, hl))
