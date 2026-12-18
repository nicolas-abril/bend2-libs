# The drive's end on a far reader (S5's far case): when the reader has taken
# every bit of the last input window and a byte more (N + rcnt / 8 < rpos,
# N = the window's bytes, inb + N = |z|), wdrive's dw_end computes an end
# byte past z, so it does not say done (its U64.le(at, zn) is the check).
# The end byte must not wrap past 2^64 (inb + rpos below 2^64).
import Base
import ./hblock.bend as Hb
import ./reader.bend as Rd
import ./fview.bend as Fv
import ./cs2.bend as C2
import ./wfill.bend as Wf
import ./wu64.bend as Wu
import ./wend.bend as We
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# whether a drive state says done
def dn(v: Wd.Ds) -> Bool:
  match v:
    case Wd.DQ{z, inb, eof, ss, base, acc}:
      False{}
    case Wd.DEnd{acc, done, at}:
      done

# b < a: a <= b is false
def LEF(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_le(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Nt.clash.lt0({Nat.is_le(0n, 0n) == False{} : Bool}, 0n, h)
    case 0n 1n+(+q):
      Nt.clash.lt0({Nat.is_le(0n, 1n+q) == False{} : Bool}, 1n+q, h)
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      LEF(p, q, h)

# N + q < P: N < P - q
def SUBQ(+N: Nat, +q: Nat, +P: Nat, +h: {Nat.is_lt(Nat.add(N, q), P) == True{} : Bool}) -> {Nat.is_lt(N, Nat.sub(P, q)) == True{} : Bool}:
  +hq : {Nat.is_lt(q, 1n+P) == True{} : Bool} = Nt.lt.succ(q, P, Nt.lt.addr(N, q, P, h))
  +e1 : {Nat.add(q, Nat.sub(P, q)) == P : Nat} = Rd.add.sub(q, P, hq)
  +h2 : {Nat.is_lt(Nat.add(q, N), Nat.add(q, Nat.sub(P, q))) == True{} : Bool} = Nt.lt.sub(Nat.add(q, N), Nat.add(N, q), Nat.add(q, Nat.sub(P, q)), Nt.add.comm(q, N), Nt.lt.sub2(Nat.add(N, q), Nat.add(q, Nat.sub(P, q)), P, e1, h))
  Nt.lt.addl.inv(q, N, Nat.sub(P, q), h2)

# Exported: dw_end on a far reader is not done
def DWE(+I: Nat, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +zn: U64.U64, +N: Nat, +hz: {U64.to_nat(zn) == Nat.add(I, N) : Nat}, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool}, +hfar: {Nat.is_lt(Nat.add(N, C2.halfk(3n, Hb.rC(r))), Hb.rP(r)) == True{} : Bool}, +hw: {Nat.is_lt(Nat.add(I, Hb.rP(r)), W) == True{} : Bool}, g: Wd.Gb, +d: Nat, +rs: List<&2, U32>, +n: U32, +base: U64.U64, acc: List<&2, Wd.Wv>) -> {dn(Wd.dw_end(g, Hb.BR(d, rs, n, r), inb, zn, base, acc)) == False{} : Bool}:
  match g:
    case Wd.Gb{out, bs}:
      +P = Hb.rP(r)
      +q = C2.halfk(3n, Hb.rC(r))
      +qu = U32.shrn(Hb.rcnt(r), 3n)
      +e8 : {U32.to_nat(qu) == q : Nat} = Equal.trans(Nat, U32.to_nat(qu), C2.halfk(3n, U32.to_nat(Hb.rcnt(r))), q, C2.shrn.nat(Hb.rcnt(r), 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(Hb.rcnt(r)), Hb.rC(r), Hb.ri.C(r, hr)))
      +hP = Hb.ri.P(r, hr)
      +hc : {Nat.is_lt(P, q) == U32.is_lt(Hb.rpos(r), qu) : Bool} = Equal.trans(Bool, Nat.is_lt(P, q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), U32.is_lt(Hb.rpos(r), qu),
        Equal.trans(Bool, Nat.is_lt(P, q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, q), P, U32.to_nat(Hb.rpos(r)), Equal.sym(Nat, U32.to_nat(Hb.rpos(r)), P, hP)),
          Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(Hb.rpos(r)), x), q, U32.to_nat(qu), Equal.sym(Nat, U32.to_nat(qu), q, e8))),
        Equal.sym(Bool, U32.is_lt(Hb.rpos(r), qu), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), Arr.AR.u32.lt(Hb.rpos(r), qu)))
      +hq : {Nat.is_lt(q, 1n+P) == True{} : Bool} = Nt.lt.succ(q, P, Nt.lt.addr(N, q, P, hfar))
      +B = Nat.add(I, Nat.sub(P, q))
      +eB : {Nat.add(B, q) == Nat.add(I, P) : Nat} = Equal.trans(Nat, Nat.add(B, q), Nat.add(I, Nat.add(Nat.sub(P, q), q)), Nat.add(I, P), Fv.aas(I, Nat.sub(P, q), q), Equal.cong(Nat, Nat, x => Nat.add(I, x), Nat.add(Nat.sub(P, q), q), P, Equal.trans(Nat, Nat.add(Nat.sub(P, q), q), Nat.add(q, Nat.sub(P, q)), P, Nt.add.comm(Nat.sub(P, q), q), Rd.add.sub(q, P, hq))))
      +hBI : {Nat.is_lt(B, 1n+Nat.add(I, P)) == True{} : Bool} = Nt.add.le.r(I, Nat.sub(P, q), P, Rd.sub.lt(P, q, 1n+P, Nt.lt.self(P)))
      +hBW : {Nat.is_lt(B, W) == True{} : Bool} = Nt.lelt(B, Nat.add(I, P), W, hBI, hw)
      +eA : {U64.to_nat(Wd.end_at(U32.is_lt(Hb.rpos(r), qu), inb, Hb.rpos(r), qu)) == B : Nat} = We.ENDC(inb, I, hi, W, hW, Hb.rpos(r), qu, P, q, hP, e8, B, eB, hBW, U32.is_lt(Hb.rpos(r), qu), hc)
      +hgt : {Nat.is_lt(Nat.add(I, N), B) == True{} : Bool} = Nt.lt.addl(I, N, Nat.sub(P, q), SUBQ(N, q, P, hfar))
      Equal.trans(Bool, U64.le(Wd.end_at(U32.is_lt(Hb.rpos(r), qu), inb, Hb.rpos(r), qu), zn), Nat.is_le(B, Nat.add(I, N)), False{}, Wu.LE(Wd.end_at(U32.is_lt(Hb.rpos(r), qu), inb, Hb.rpos(r), qu), zn, B, Nat.add(I, N), eA, hz), LEF(B, Nat.add(I, N), hgt))
