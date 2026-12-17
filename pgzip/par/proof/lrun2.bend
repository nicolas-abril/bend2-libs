# ac_list over a run of regions (PAR-PLAN.md 10, item 2, the run's part
# C; written by gen_lrg.py): from lrg's run RN and any chain s0 standing
# at the first region's key with its member's bytes (lac's Sm, sq, sD),
# the jobs of the regions in order (rjf), taken over in turn: each by
# lhit2's ACR, and, when another region follows, ljr3's ARN, so that the
# next one is taken from the chain snx it leaves (ljr3's SQX, SDX). The
# outcome CE: the last region's end (lhit2's fin), its resolved array y.
import Base
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./ljr1.bend as Ljr
import ./ljr3.bend as Ljr3
import ./lar.bend as Lar
import ./lrs.bend as Lrs
import ./lrs2.bend as Lrs2
import ./lrg.bend as Lrg
import ./lrun1.bend as Lrn1

# The jobs in order
# -----------------

# Exported: the jobs of the run's regions in order, then tail
def rjf(-K: R4.Km, -out: List<&2, U32>, +z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, tail: List<&1, C.Jr>) -> List<&1, C.Jr>:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +en}:
      Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, tail)
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +hb, +pv}:
      Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, rjf(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, tail))

# Exported: ljr1's jalln over the run's jobs (lrun1's rjobs) is the jobs
# before (acc), then rjf
def JLL(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, +acc: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>) -> {Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, acc), tail) == Ljr.jalln(z, acc, rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, tail)) : List<&1, C.Jr>}:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +en}:
      {==}
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +hb, +pv}:
      JLL(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, acc}, tail)

# The run in ac_list
# ------------------

# Exported: after the run: its last region's end and resolved array
type CE<-z: List<&2, U32>, -e: Nat, -fuel: Nat, -lc: U32, -oc: List<&1, C.Oc>, -s0: La.Sm, -fst: Bool, -end: U32, -tail: List<&1, C.Jr>, -js: List<&1, C.Jr>> is Data:
  CE{x: Lg1.Xd, y: Arr.D.BT, Dz: List<&2, U32>, s: La.Sm, eof: Bool, I: Nat, N: Nat, n: U32, d: Nat, inb: U32, vs: U32, os: List<&2, U32>, e1: Nat,
     hy: {Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{} : Bool},
     eq: {C.ac_list(js, La.sta(s0, oc), e, fst, fuel, lc, end) == C.ac_list(tail, Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), e, False{}, fuel, lc, vs) : C.Ce}}

def CRS(+z: List<&2, U32>, +s0: La.Sm, -oc: List<&1, C.Oc>, -tail: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lc: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +Dz: List<&2, U32>, ar: Lh2.AR(z, s0, oc, tail, e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, Dz)) -> CE<z, e, fuel, lc, oc, s0, fst, end, tail, Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, tail)>:
  match ar:
    case (+rs, +a1):
      match a1:
        case (+s, +a2):
          match a2:
            case (+rc, +a3):
              match a3:
                case (+y, +a4):
                  match a4:
                    case (+hy, +eq):
                      CE{x, y, Dz, s, eof, I, N, n, d, inb, vs, os, e1, hy, eq}

def CRY(+z: List<&2, U32>, +s0: La.Sm, -oc: List<&1, C.Oc>, -tail: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lc: U32, +end: U32, -js: List<&1, C.Jr>, -rest: List<&1, C.Jr>, +s1: La.Sm, +vs: U32,
    +eq: {C.ac_list(js, La.sta(s0, oc), e, fst, fuel, lc, end) == C.ac_list(rest, La.sta(s1, oc), e, False{}, fuel, lc, vs) : C.Ce}, ce: CE<z, e, fuel, lc, oc, s1, False{}, vs, tail, rest>) -> CE<z, e, fuel, lc, oc, s0, fst, end, tail, js>:
  match ce:
    case CE{+x2, +y2, +Dz2, +s2, +eof2, +I2, +N2, +n2, +d2, +inb2, +vs2, +os2, +e2, +hy2, +eq2}:
      CE{x2, y2, Dz2, s2, eof2, I2, N2, n2, d2, inb2, vs2, os2, e2, hy2,
        Equal.trans(C.Ce, C.ac_list(js, La.sta(s0, oc), e, fst, fuel, lc, end), C.ac_list(rest, La.sta(s1, oc), e, False{}, fuel, lc, vs), C.ac_list(tail, Lh2.fin(s2, oc, Lh2.crx(x2, y2, Dz2, s2, eof2, z, I2, N2, n2, d2), inb2), e, False{}, fuel, lc, vs2), eq, eq2)}

def CRX(+z: List<&2, U32>, +s0: La.Sm, -oc: List<&1, C.Oc>, -tail: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lc: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +Dz: List<&2, U32>, -rest: List<&1, C.Jr>, ars: Ljr3.ARS(z, s0, oc, rest, e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, Dz),
    k: @+s: La.Sm -> @+y: Arr.D.BT -> CE<z, e, fuel, lc, oc, Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), False{}, vs, tail, rest>) -> CE<z, e, fuel, lc, oc, s0, fst, end, tail, Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, rest)>:
  match ars:
    case (+rs, +a1):
      match a1:
        case (+s, +a2):
          match a2:
            case (+rc, +a3):
              match a3:
                case (+y, +a4):
                  match a4:
                    case (+hy, +eq):
                      CRY(z, s0, oc, tail, e, fst, fuel, lc, end, Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, rest), rest, Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), vs, eq, k(s, y))

def ACX.f(fu: Nat, +K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +rs0: List<&2, Ljr.Rg>, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, +hf: {Nat.is_lt(Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), fu) == True{} : Bool}, +s0: La.Sm, +hq0: {kc == La.sq(s0) : U32}, +hD0: {D0 == La.sD(s0) : List<&2, U32>}, -oc: List<&1, C.Oc>, -tail: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lc: U32, +end: U32, +hw: U32, +ehw: {C.hist() == hw : U32}, +hQw: {U32.to_nat(hw) == Q : Nat}) -> CE<z, e, fuel, lc, oc, s0, fst, end, tail, rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, tail)>:
  match fu:
    case 0n:
      Nt.lt0.no(CE<z, e, fuel, lc, oc, s0, fst, end, tail, rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, tail)>, Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), hf)
    case 1n+(+u):
      match r:
        case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +en}:
          CRS(z, s0, oc, tail, e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, Lh2.ACR(z, s0, oc, tail, e, fst, fuel, lc, end, e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key, Lrg.EV.h3(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev), Lrg.EV.hlim(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev), (%Equal.sym(U32, C.hist(), hw, ehw) : {U32.to_nat(_) == Q : Nat}; hQw), hW0, Equal.trans(U32, kk, kc, La.sq(s0), hk, hq0), hD0, jr, x, ms, I, N, n, d, os, done, Dz, hT, hr, hat, hO, ps))
        case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +hb, +pv}:
          CRX(z, s0, oc, tail, e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, rjf(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, tail), Ljr3.ARN(z, s0, oc, rjf(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, tail), e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, Arr.BP.and.l(Lfin.xh(x), Lfin.xok(x, z, I, N, d), hb), Lh2.ACR(z, s0, oc, rjf(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, tail), e, fst, fuel, lc, end, e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key, Lrg.EV.h3(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev), Lrg.EV.hlim(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev), (%Equal.sym(U32, C.hist(), hw, ehw) : {U32.to_nat(_) == Q : Nat}; hQw), hW0, Equal.trans(U32, kk, kc, La.sq(s0), hk, hq0), hD0, jr, x, ms, I, N, n, d, os, done, Dz, hT, hr, hat, hO, ps)),
            +s => +y => ACX.f(u, K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, hf, Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), Equal.sym(U32, La.sq(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb)), Lfin.xq(x, inb), Ljr3.SQX(x, y, Dz, s, eof, z, I, N, n, d, inb)), Equal.sym(List<&2, U32>, La.sD(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb)), Dz, Ljr3.SDX(x, y, Dz, s, eof, z, I, N, n, d, inb)), oc, tail, e, False{}, fuel, lc, vs, hw, ehw, hQw))

# Exported: the run's regions taken over in turn from a chain s0 at the
# first one's key (hq0) with its member's bytes (hD0)
def ACX(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +rs0: List<&2, Ljr.Rg>, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, +s0: La.Sm, +hq0: {kc == La.sq(s0) : U32}, +hD0: {D0 == La.sD(s0) : List<&2, U32>}, -oc: List<&1, C.Oc>, -tail: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lc: U32, +end: U32, +hw: U32, +ehw: {C.hist() == hw : U32}, +hQw: {U32.to_nat(hw) == Q : Nat}) -> CE<z, e, fuel, lc, oc, s0, fst, end, tail, rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, tail)>:
  ACX.f(1n+Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, Nt.lt.self(Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r)), s0, hq0, hD0, oc, tail, e, fst, fuel, lc, end, hw, ehw, hQw)
