# ac_list over a run of regions (PAR-PLAN.md 10, item "ac_list over
# jalln"): the chain lhit2's AR leaves at a region's end, fin(s, out,
# crx(x, ..)), is lac's Sm snx(..) taken at its sta when the region may be
# followed (lfin's xh(x)): the reader at a block head, not the last, the
# window the region's resolved array y. It stands at the next region's key
# xq(x, inb), with the member's bytes Dz. AC: the regions after the first
# taken over in turn from such chains, each by its equation; ACRUN folds
# them over ljr1's jalln.
import Base
import ../../../deflate/window.bend as W
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./ljr1.bend as Ljr
import ../../../proof-kit/lists.bend as Lk
import ./lput0.bend as Lp0

# The chain at a region's end as an Sm
# ------------------------------------

# a region's end reader's bit state (the member's end: at its byte)
def xr(+x: Lg1.Xd) -> Hb.RS:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      Ws.srd(s)
    case Lg1.XE{+t, +pos, +p}:
      Hb.RS{p, 0, 0, 0n, 0n}

# Exported: the chain lhit2's AR leaves after the region x (from the chain
# s at its key), the region's view at inb, the resolved array y
def snx(+x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +s: La.Sm, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32) -> La.Sm:
  match s:
    case La.Sm{+ta, +bp, +n0, +buf, +cnt, +to, +pos0, +D, +tot, +from, +eof0, +em, +outs, +base}:
      La.Sm{Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(xr(x)), n, Hb.rbuf(xr(x)), Hb.rcnt(xr(x)), y, Lacc.xpos(x), Dz, (tot + (Lacc.xpos(x) - C.hist()) : U32), Lacc.xpos(x), eof, C.hist(), Con{La.Om{to, em, (pos0 - em : U32)}, outs}, inb}

def SMN.h(+t: Arr.D.BT, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +k: Ws.Sk, +y: Arr.D.BT, +Dz: List<&2, U32>, +s: La.Sm, -out: List<&1, C.Oc>, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32,
    +hx: {Lfin.xh(Lg1.XL{t, pos, Ws.SH{r, o, fs, ps, False{}}, k}) == True{} : Bool})
    -> {Lh2.fin(s, out, Lh2.crx(Lg1.XL{t, pos, Ws.SH{r, o, fs, ps, False{}}, k}, y, Dz, s, eof, z, I, N, n, d), inb) == La.sta(snx(Lg1.XL{t, pos, Ws.SH{r, o, fs, ps, False{}}, k}, y, Dz, s, eof, z, I, N, n, d, inb), out) : C.Cb}:
  match k:
    case Ws.KL{}:
      match s:
        case La.Sm{+ta, +bp, +n0, +buf, +cnt, +to, +pos0, +D, +tot, +from, +eof0, +em, +outs, +base}:
          {==}
    case Ws.KF{}:
      match s:
        case La.Sm{+ta, +bp, +n0, +buf, +cnt, +to, +pos0, +D, +tot, +from, +eof0, +em, +outs, +base}:
          {==}
    case Ws.KI{}:
      Nt.clash.ft({Lh2.fin(s, out, Lh2.crx(Lg1.XL{t, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}}, y, Dz, s, eof, z, I, N, n, d), inb) == La.sta(snx(Lg1.XL{t, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}}, y, Dz, s, eof, z, I, N, n, d, inb), out) : C.Cb}, hx)

# a phase that is not a block head: the region may not be followed
def HKN(+k: Ws.Sk, -ph: W.Ph, +h0: {Lfin.hdf(ph) == False{} : Bool}, +h1: {Lfin.hdf(W.PFull{ph}) == False{} : Bool}) -> {Lfin.hdf(Ws.wrap(k, ph)) == False{} : Bool}:
  match k:
    case Ws.KL{}:
      h0
    case Ws.KF{}:
      h1
    case Ws.KI{}:
      {==}

def NK(-A: Type, +k: Ws.Sk, -ph: W.Ph, +l: Bool, +hk: {Lfin.hdf(Ws.wrap(k, ph)) == False{} : Bool}, +hx: {Bool.and(Lfin.hdf(Ws.wrap(k, ph)), l) == True{} : Bool}) -> A:
  Nt.clash.ft(A, Equal.trans(Bool, False{}, Bool.and(Lfin.hdf(Ws.wrap(k, ph)), l), True{}, Equal.cong(Bool, Bool, b => Bool.and(b, l), False{}, Lfin.hdf(Ws.wrap(k, ph)), Equal.sym(Bool, Lfin.hdf(Ws.wrap(k, ph)), False{}, hk)), hx))

def ANDF(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the last block: the region may not be followed
def NL(-A: Type, +b: Bool, +hx: {Bool.and(b, False{}) == True{} : Bool}) -> A:
  Nt.clash.ft(A, Equal.trans(Bool, False{}, Bool.and(b, False{}), True{}, Equal.sym(Bool, Bool.and(b, False{}), False{}, ANDF(b)), hx))

# Exported: a region that may be followed leaves the chain snx's sta
def SMN(+x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +s: La.Sm, -out: List<&1, C.Oc>, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +hx: {Lfin.xh(x) == True{} : Bool})
    -> {Lh2.fin(s, out, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb) == La.sta(snx(x, y, Dz, s, eof, z, I, N, n, d, inb), out) : C.Cb}:
  match x:
    case Lg1.XE{+t, +pos, +p}:
      Nt.clash.ft({Lh2.fin(s, out, Lh2.crx(Lg1.XE{t, pos, p}, y, Dz, s, eof, z, I, N, n, d), inb) == La.sta(snx(Lg1.XE{t, pos, p}, y, Dz, s, eof, z, I, N, n, d, inb), out) : C.Cb}, hx)
    case Lg1.XL{+t, +pos, +sp, +k}:
      match sp:
        case Ws.SH{+r, +o, +fs, +ps, +last}:
          match last:
            case False{}:
              SMN.h(t, pos, r, o, fs, ps, k, y, Dz, s, out, eof, z, I, N, n, d, inb, hx)
            case True{}:
              NL({Lh2.fin(s, out, Lh2.crx(Lg1.XL{t, pos, Ws.SH{r, o, fs, ps, True{}}, k}, y, Dz, s, eof, z, I, N, n, d), inb) == La.sta(snx(Lg1.XL{t, pos, Ws.SH{r, o, fs, ps, True{}}, k}, y, Dz, s, eof, z, I, N, n, d, inb), out) : C.Cb}, Lfin.hdf(Ws.wrap(k, W.PHead{})), hx)
        case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
          NK({Lh2.fin(s, out, Lh2.crx(Lg1.XL{t, pos, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, k}, y, Dz, s, eof, z, I, N, n, d), inb) == La.sta(snx(Lg1.XL{t, pos, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, k}, y, Dz, s, eof, z, I, N, n, d, inb), out) : C.Cb}, k, Ws.sph(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Bool.not(fin), HKN(k, Ws.sph(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), {==}, {==}), hx)
        case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
          NK({Lh2.fin(s, out, Lh2.crx(Lg1.XL{t, pos, Ws.SS{p, P, bs, fin, o, fs, ps, left}, k}, y, Dz, s, eof, z, I, N, n, d), inb) == La.sta(snx(Lg1.XL{t, pos, Ws.SS{p, P, bs, fin, o, fs, ps, left}, k}, y, Dz, s, eof, z, I, N, n, d, inb), out) : C.Cb}, k, W.PSto{left}, Bool.not(fin), HKN(k, W.PSto{left}, {==}, {==}), hx)
        case Ws.SE{+r, +o, +ps}:
          NK({Lh2.fin(s, out, Lh2.crx(Lg1.XL{t, pos, Ws.SE{r, o, ps}, k}, y, Dz, s, eof, z, I, N, n, d), inb) == La.sta(snx(Lg1.XL{t, pos, Ws.SE{r, o, ps}, k}, y, Dz, s, eof, z, I, N, n, d, inb), out) : C.Cb}, k, W.PEnd{}, False{}, HKN(k, W.PEnd{}, {==}, {==}), hx)

# Exported: snx stands at the next region's key
def SQX(+x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +s: La.Sm, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32) -> {La.sq(snx(x, y, Dz, s, eof, z, I, N, n, d, inb)) == Lfin.xq(x, inb) : U32}:
  match x:
    case Lg1.XL{+t, +pos, +sp, +k}:
      match s:
        case La.Sm{+ta, +bp, +n0, +buf, +cnt, +to, +pos0, +D, +tot, +from, +eof0, +em, +outs, +base}:
          {==}
    case Lg1.XE{+t, +pos, +p}:
      match s:
        case La.Sm{+ta, +bp, +n0, +buf, +cnt, +to, +pos0, +D, +tot, +from, +eof0, +em, +outs, +base}:
          {==}

# Exported: snx's member bytes are Dz
def SDX(+x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +s: La.Sm, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32) -> {La.sD(snx(x, y, Dz, s, eof, z, I, N, n, d, inb)) == Dz : List<&2, U32>}:
  match s:
    case La.Sm{+ta, +bp, +n0, +buf, +cnt, +to, +pos0, +D, +tot, +from, +eof0, +em, +outs, +base}:
      {==}

# lhit2's AR with the chain at its end as snx's sta
def ARS(+z: List<&2, U32>, +s0: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +Dz: List<&2, U32>, +Q: Nat, +X0: List<&2, U32>, +W: List<&2, U32>, +G: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, La.Rm>, rs => Sigma<&2, &2, La.Sm, s => Sigma<&2, &2, La.RC<s0, rs, s>, _ => Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, {Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{} : Bool}, _ =>
    Sigma<&2, &2, {C.ac_list(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, rest), La.sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, La.sta(snx(x, y, Dz, s, eof, z, I, N, n, d, inb), out), e, False{}, fuel, lim, vs) : C.Ce}, _ =>
    Sigma<&2, &2, {Pk.lenn(W) == Q : Nat}, _ => Lp0.BYL(e1, Q, X0, rs, Lk.lapp(W, G))>>>>>>>

# Exported: AR for a region that may be followed, in snx's form
def ARN(+z: List<&2, U32>, +s0: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +Dz: List<&2, U32>,
    +Q: Nat, +X0: List<&2, U32>, +W: List<&2, U32>, +G: List<&2, U32>,
    +hx: {Lfin.xh(x) == True{} : Bool}, ar: Lh2.AR(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, Dz, Q, X0, W, G))
    -> ARS(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, Dz, Q, X0, W, G):
  match ar:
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
                          (rs, (s, (rc, (y, (hy, (
                        Equal.trans(C.Ce, C.ac_list(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, rest), La.sta(s0, out), e, fst, fuel, lim, end), C.ac_list(rest, Lh2.fin(s, out, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), e, False{}, fuel, lim, vs), C.ac_list(rest, La.sta(snx(x, y, Dz, s, eof, z, I, N, n, d, inb), out), e, False{}, fuel, lim, vs),
                          eq, Equal.cong(C.Cb, C.Ce, b => C.ac_list(rest, b, e, False{}, fuel, lim, vs), Lh2.fin(s, out, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), La.sta(snx(x, y, Dz, s, eof, z, I, N, n, d, inb), out), SMN(x, y, Dz, s, out, eof, z, I, N, n, d, inb, hx))), bw))))))

# The run
# -------

# the regions rs (latest first) taken over in turn from the chain s0 (its
# end flag end0), each from the Sm the one before left: then the chain s
# and its end flag; tail the jobs after them
type AC<-z: List<&2, U32>, -e: Nat, -fuel: Nat, -lim: U32, -out: List<&1, C.Oc>, -s0: La.Sm, -end0: U32, -rs: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>, -s: La.Sm, -end: U32> is Data:
  A0{e1: {rs == [] : List<&2, Ljr.Rg>}, e2: {s == s0 : La.Sm}, e3: {end == end0 : U32}}
  A1{jl: List<&2, Lj.Jm>, jx: Lj.Jm, t: List<&2, Ljr.Rg>, s1: La.Sm, end1: U32, e1: {rs == Con{Ljr.Rg{jl, jx}, t} : List<&2, Ljr.Rg>},
     pv: AC<z, e, fuel, lim, out, s0, end0, t, Lh1.jrv(z, Con{jx, jl}, tail), s1, end1>,
     es: {C.ac_list(Lh1.jrv(z, Con{jx, jl}, tail), La.sta(s1, out), e, False{}, fuel, lim, end1) == C.ac_list(tail, La.sta(s, out), e, False{}, fuel, lim, end) : C.Ce}}

def ACZ(-z: List<&2, U32>, -e: Nat, -fuel: Nat, -lim: U32, -out: List<&1, C.Oc>, -s0: La.Sm, -end0: U32, -rs: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>, -s: La.Sm, -end: U32, a: AC<z, e, fuel, lim, out, s0, end0, rs, tail, s, end>) -> Nat:
  match a:
    case A0{+e1, +e2, +e3}:
      0n
    case A1{+jl, +jx, +t, +s1, +end1, +e1, +pv, +es}:
      1n+ACZ(z, e, fuel, lim, out, s0, end0, t, Lh1.jrv(z, Con{jx, jl}, tail), s1, end1, pv)

def ACRUN.f(fu: Nat, +z: List<&2, U32>, +e: Nat, +fuel: Nat, +lim: U32, -out: List<&1, C.Oc>, +s0: La.Sm, +end0: U32, +rs: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>, +s: La.Sm, +end: U32, +a: AC<z, e, fuel, lim, out, s0, end0, rs, tail, s, end>,
    +hf: {Nat.is_lt(ACZ(z, e, fuel, lim, out, s0, end0, rs, tail, s, end, a), fu) == True{} : Bool})
    -> {C.ac_list(Ljr.jalln(z, rs, tail), La.sta(s0, out), e, False{}, fuel, lim, end0) == C.ac_list(tail, La.sta(s, out), e, False{}, fuel, lim, end) : C.Ce}:
  match fu a:
    case 0n a:
      Nt.lt0.no({C.ac_list(Ljr.jalln(z, rs, tail), La.sta(s0, out), e, False{}, fuel, lim, end0) == C.ac_list(tail, La.sta(s, out), e, False{}, fuel, lim, end) : C.Ce}, ACZ(z, e, fuel, lim, out, s0, end0, rs, tail, s, end, a), hf)
    case 1n+(+u) A0{+e1, +e2, +e3}:
      %Equal.sym(List<&2, Ljr.Rg>, rs, [], e1) : {C.ac_list(Ljr.jalln(z, _, tail), La.sta(s0, out), e, False{}, fuel, lim, end0) == C.ac_list(tail, La.sta(s, out), e, False{}, fuel, lim, end) : C.Ce}
      %Equal.sym(La.Sm, s, s0, e2) : {C.ac_list(tail, La.sta(s0, out), e, False{}, fuel, lim, end0) == C.ac_list(tail, La.sta(_, out), e, False{}, fuel, lim, end) : C.Ce}
      %Equal.sym(U32, end, end0, e3) : {C.ac_list(tail, La.sta(s0, out), e, False{}, fuel, lim, end0) == C.ac_list(tail, La.sta(s0, out), e, False{}, fuel, lim, _) : C.Ce}
      {==}
    case 1n+(+u) A1{+jl, +jx, +t, +s1, +end1, +e1, +pv, +es}:
      %Equal.sym(List<&2, Ljr.Rg>, rs, Con{Ljr.Rg{jl, jx}, t}, e1) : {C.ac_list(Ljr.jalln(z, _, tail), La.sta(s0, out), e, False{}, fuel, lim, end0) == C.ac_list(tail, La.sta(s, out), e, False{}, fuel, lim, end) : C.Ce}
      Equal.trans(C.Ce, C.ac_list(Ljr.jalln(z, t, Lh1.jrv(z, Con{jx, jl}, tail)), La.sta(s0, out), e, False{}, fuel, lim, end0), C.ac_list(Lh1.jrv(z, Con{jx, jl}, tail), La.sta(s1, out), e, False{}, fuel, lim, end1), C.ac_list(tail, La.sta(s, out), e, False{}, fuel, lim, end),
        ACRUN.f(u, z, e, fuel, lim, out, s0, end0, t, Lh1.jrv(z, Con{jx, jl}, tail), s1, end1, pv, hf), es)

# Exported: the run of regions rs taken over from s0
def ACRUN(+z: List<&2, U32>, +e: Nat, +fuel: Nat, +lim: U32, -out: List<&1, C.Oc>, +s0: La.Sm, +end0: U32, +rs: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>, +s: La.Sm, +end: U32, +a: AC<z, e, fuel, lim, out, s0, end0, rs, tail, s, end>)
    -> {C.ac_list(Ljr.jalln(z, rs, tail), La.sta(s0, out), e, False{}, fuel, lim, end0) == C.ac_list(tail, La.sta(s, out), e, False{}, fuel, lim, end) : C.Ce}:
  +m = ACZ(z, e, fuel, lim, out, s0, end0, rs, tail, s, end, a)
  ACRUN.f(1n+m, z, e, fuel, lim, out, s0, end0, rs, tail, s, end, a, Nt.lt.self(m))
