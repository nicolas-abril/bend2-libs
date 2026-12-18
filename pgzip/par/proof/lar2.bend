# A region after the first taken over (PAR-PLAN.md 10, item 2): lhit2's
# ACR from the chain the region before left (ljr3's snx, the Sm s0), its
# key the chain's key and its member bytes the Sm's: ljr3's AR in snx's
# form (ARN), one A1 step of ljr3's AC.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./lja.bend as Lj
import ./ljr1.bend as Ljr
import ./ljr3.bend as Ljr3
import ../../../proof-kit/lists.bend as Lk

# the run of regions one region longer: the chain the region leaves, its
# resolved array y
type AN<-z: List<&2, U32>, -e: Nat, -fuel: Nat, -lim: U32, -out: List<&1, C.Oc>, -sA: La.Sm, -endA: U32, -rs: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>, -x: Lg1.Xd, -Dz: List<&2, U32>, -eof: Bool, -z2: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -inb: U32, -vs: U32, -e1: Nat, -os: List<&2, U32>> is Data:
  AN{s: La.Sm, y: Arr.D.BT, hy: {Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{} : Bool}, a: Ljr3.AC<z, e, fuel, lim, out, sA, endA, rs, tail, Ljr3.snx(x, y, Dz, s, eof, z2, I, N, n, d, inb), vs>}

def ACN.s(+z: List<&2, U32>, +e: Nat, +fuel: Nat, +lim: U32, -out: List<&1, C.Oc>, +sA: La.Sm, +endA: U32, +t: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>, +s0: La.Sm, +end: U32,
    +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +Dz: List<&2, U32>,
    +pv: Ljr3.AC<z, e, fuel, lim, out, sA, endA, t, Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, tail), s0, end>, +Q: Nat, +X0: List<&2, U32>, +W: List<&2, U32>, +G: List<&2, U32>,
    r: Ljr3.ARS(z, s0, out, tail, e, False{}, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, Dz, Q, X0, W, G))
    -> AN<z, e, fuel, lim, out, sA, endA, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, t}, tail, x, Dz, eof, z, I, N, n, d, inb, vs, e1, os>:
  match r:
    case (+rs, +a1):
      match a1:
        case (+s, +a2):
          match a2:
            case (+rc, +a3):
              match a3:
                case (+y, +a4):
                  match a4:
                    case (+hy, +a5):
                      match a5:
                        case (+eq, +bw):
                          AN{s, y, hy, Ljr3.A1{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, t, s0, end, {==}, pv, eq}}

# Exported: a region that may be followed (xh), taken over from the chain
# s0 the region before left, at its key (hk0) with its member bytes (hD0)
def ACN(+z: List<&2, U32>, +e: Nat, +fuel: Nat, +lim: U32, -out: List<&1, C.Oc>, +sA: La.Sm, +endA: U32, +t: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>, +s0: La.Sm, +end: U32,
    +e0: Nat, +lr: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +key: U32,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lr), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hw: U32, +ehw: {C.hist() == hw : U32}, +hQ: {U32.to_nat(hw) == Q : Nat}, +hW0: {Pk.lenn(W0) == Q : Nat}, +hk0: {key0 == La.sq(s0) : U32}, +hD0: {D0 == La.sD(s0) : List<&2, U32>},
    +j: Lj.JL<e0, lr, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done1, D1, key>,
    +x: Lg1.Xd, +ms: List<&2, C.Mk>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +os: List<&2, U32>, +done: List<&2, U32>, +Dz: List<&2, U32>, +hT: {Tb.TW(T, W) == True{} : Bool},
    +hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lr)) == True{} : Bool}, +ps: Lg1.PS<W, done1, D1, ms, os, done, Dz>,
    +hx: {Lfin.xh(x) == True{} : Bool},
    +pv: Ljr3.AC<z, e, fuel, lim, out, sA, endA, t, Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, tail), s0, end>)
    -> AN<z, e, fuel, lim, out, sA, endA, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, t}, tail, x, Dz, eof, z, I, N, n, d, inb, vs, 1n+e0, os>:
  ACN.s(z, e, fuel, lim, out, sA, endA, t, tail, s0, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, pv, Q, Lk.lapp(W0, G0), W, G,
    Ljr3.ARN(z, s0, out, tail, e, False{}, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, Q, Lk.lapp(W0, G0), W, G, hx,
      Lh2.ACR(z, s0, out, tail, e, False{}, fuel, lim, end, e0, lr, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done1, D1, key, h3, hlim,
        (%Equal.sym(U32, C.hist(), hw, ehw) : {U32.to_nat(_) == Q : Nat}; hQ), hW0, hk0, hD0, j, x, ms, I, N, n, d, os, done, Dz, hT, hr, hat, hO, ps)))
