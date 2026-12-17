# The chain over the resolved jobs (chain.bend's ac_list): where it stands
# at a job's key, the window's bytes are put out and it goes on from the
# job's end (ACS); over all the chunks of a region (ACL).
# Written by gen_lreg.py from lac.in.
import Base
import ../../../byte-words/words.bend as Words
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/cr2.bend as Cr2
import ../../../deflate/proof/cs5.bend as C5
import ../../../deflate/proof/cs1.bend as C1
import ../../../deflate/proof/decoder.bend as Dc
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wfill.bend as Wf
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/SPEC.bend as G
import ../../../gzip-frame/gzip.bend as Gz
import ../../../gzip-frame/proof/gsz.bend as Gsz
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gb1.bend as Gb1
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gs2.bend as Gs2
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gs6.bend as Gs6
import ../../../gzip-frame/proof/gs7.bend as R7
import ../../../gzip-frame/proof/gs8.bend as G8
import ../../../gzip-frame/proof/gsa.bend as Ga
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../../../gzip-frame/proof/gch4.bend as Gh4
import ../../../deflate/proof/hft.bend as Hf
import ../../../gzip-frame/proof/gsi.bend as Gi
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gsk.bend as Gk
import ../../../gzip-frame/proof/gsl.bend as Gl
import ../../../gzip-frame/proof/gsn.bend as Gn
import ../../../gzip-frame/proof/gsp.bend as Gp
import ../../../gzip-frame/proof/gsq.bend as Gq
import ../../../gzip-frame/proof/gs9.bend as Gs9
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gzw7.bend as Z7
import ../../../gzip-frame/proof/gzwf.bend as Gwf
import ../../../gzip-frame/proof/gzwi.bend as Gwi
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/gget.bend as Gg
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lseg.bend as Lg

import ./ltab.bend as Tb
import ./lacc.bend as Lac
import ./lrep.bend as Rep
import ../../../deflate/proof/wout.bend as Wo
import ../resw.bend as Rw

import ./lja.bend as Lj
import ./lpk.bend as Lpk
import ../comb.bend as Cm
import ../../../deflate/proof/lzs.bend as Lz
import ../../../crc32/crc32.bend as Crc32

# the chain where it stands at its key already: no step
def ADV1(fuel: Nat, -c: C.Ch, +q: U32, +at: Bool, +go: Bool, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {C.adv(fuel, C.Av{c, q, at, go, True{}}, lim, e, stop, base) == C.Pp{c, q, at, go} : C.Pp}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      {==}

def LEQ(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  Lz.ule.of(a, a, Nt.lt.self(U32.to_nat(a)))

# a reader at a block boundary, live
def ADB(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, -out: List<&1, C.Oc>, +base: U32, +fuel: Nat, +lim: U32, +e: Nat) -> {C.adv(fuel, C.adv_go(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base), (((bp + base) << 3n) - cnt : U32)), lim, e, (((bp + base) << 3n) - cnt : U32), base) == C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}} : C.Pp}:
  %Equal.sym(Bool, U32.is_le((((bp + base) << 3n) - cnt : U32), (((bp + base) << 3n) - cnt : U32)), True{}, LEQ((((bp + base) << 3n) - cnt : U32))) : {C.adv(fuel, C.Av{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}, _}, lim, e, (((bp + base) << 3n) - cnt : U32), base) == C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}} : C.Pp}
  ADV1(fuel, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}, lim, e, (((bp + base) << 3n) - cnt : U32), base)

def ACQ(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, -out: List<&1, C.Oc>, +base: U32, -y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +e: Nat, +hk: {key == (((bp + base) << 3n) - cnt : U32) : U32}) -> {C.ac_at(C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, (((bp + base) << 3n) - cnt : U32), True{}, True{}}, y, ps, c2, k, inb, eof, key, base, e) == C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb} : C.Cb}:
  %Equal.sym(Bool, U32.is_eq((((bp + base) << 3n) - cnt : U32), key), True{}, Lpk.UEQ((((bp + base) << 3n) - cnt : U32), key, Equal.sym(U32, key, (((bp + base) << 3n) - cnt : U32), hk))) : {C.ac_hit(_, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, y, ps, c2, k, inb, eof, base, e) == C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb} : C.Cb}
  {==}

# Exported: one job taken over
def ACS(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, -out: List<&1, C.Oc>, +base: U32, -y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, -t: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +hk: {key == (((bp + base) << 3n) - cnt : U32) : U32})
    -> {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(t, C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb}, e, False{}, fuel, lim, vs) : C.Ce}:
  %ACQ(a, bp, n, buf, cnt, o, pos, crc0, cnt0, tot, from, eof0, em, out, base, y, ps, c2, k, inb, eof, vs, key, e, hk) : {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(t, _, e, False{}, fuel, lim, vs) : C.Ce}
  %ADB(a, bp, n, buf, cnt, o, pos, crc0, cnt0, tot, from, eof0, em, out, base, fuel, lim, e) : {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(t, C.ac_at(_, y, ps, c2, k, inb, eof, key, base, e), e, False{}, fuel, lim, vs) : C.Ce}
  %hk : {C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end) == C.ac_list(t, C.ac_at(C.adv(fuel, C.adv_go(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base), _), lim, e, _, base), y, ps, c2, k, inb, eof, key, base, e), e, False{}, fuel, lim, vs) : C.Ce}
  {==}

# A run of chunks
# ---------------
# the chain at a block boundary: its reader's input ta, byte and buffer, its
# window to, the member's bytes D so far, what is put out (latest first)
type Om is Data:
  Om{o: Arr.D.BT, from: U32, n: U32}

type Sm is Data:
  Sm{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, D: List<&2, U32>, tot: U32, from: U32, eof: Bool, em: U32, outs: List<&2, Om>, base: U32}

def ocs(+os: List<&2, Om>, out: List<&1, C.Oc>) -> List<&1, C.Oc>:
  match os:
    case Nil{}:
      out
    case Con{Om{+o, +from, +n}, +r}:
      Con{C.Oc{Arr.AR.toArr(o), from, n}, ocs(r, out)}

def sta(s: Sm, out: List<&1, C.Oc>) -> C.Cb:
  match s:
    case Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ta), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, W.PHead{}, False{}}, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), tot, from, Rr.AMem{32768}, eof, Rr.RGo{}}, em, ocs(outs, out)}, base}

# the bit it stands at, and its member's bytes
def sq(s: Sm) -> U32:
  match s:
    case Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      (((bp + base) << 3n) - cnt : U32)

def sD(s: Sm) -> List<&2, U32>:
  match s:
    case Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      D

# a chunk's job done: its window y, the pieces qs, the bytes tp after its
# last end (D2: the member's before them), the member's bytes D at its end
type Rm is Data:
  Rm{y: Arr.D.BT, pos: U32, bp: U32, qs: List<&2, C.Pc>, tp: List<&2, U32>, D2: List<&2, U32>, D: List<&2, U32>, inb: U32, eof: Bool, vs: U32, key: U32}

def jr(r: Rm) -> C.Jr:
  match r:
    case Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      C.Jr{W.Wz{Lac.ckr(bp), Arr.AR.toArr(y), pos, W.PHead{}, False{}}, List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key}

def rkey(r: Rm) -> U32:
  match r:
    case Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      key

# the chain after it
def nxm(s: Sm, r: Rm) -> Sm:
  match s r:
    case Sm{+ta, +bp0, +n, +buf, +cnt, +to, +pos0, +D0, +tot, +from, +eof0, +em, +outs, +base} Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      Sm{Arr.BTL{0}, bp, bp, 0, 0, y, pos, D, (tot + (pos - C.hist()) : U32), pos, eof, C.hist(), Con{Om{to, em, (pos0 - em : U32)}, outs}, inb}

# what holds of it: its pieces pass their trailers after the bytes D1
def rok(r: Rm, +D1: List<&2, U32>) -> Data:
  match r:
    case Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      Sigma<&2, &2, {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, _ =>
      Sigma<&2, &2, {D == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, _ =>
      {C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}) == C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))} : C.Pk}>>

def rvs(r: Rm) -> U32:
  match r:
    case Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      vs

# one chunk
def STC(s: Sm, r: Rm, -out: List<&1, C.Oc>, -t: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +hk: {rkey(r) == sq(s) : U32}, ok: rok(r, sD(s)))
    -> {C.ac_list(Con{jr(r), t}, sta(s, out), e, fst, fuel, lim, end) == C.ac_list(t, sta(nxm(s, r), out), e, False{}, fuel, lim, rvs(r)) : C.Ce}:
  match s r:
    case Sm{+ta, +bp0, +n, +buf, +cnt, +to, +pos0, +D0, +tot, +from, +eof0, +em, +outs, +base} Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      match ok:
        case (+hU, o1):
          match o1:
            case (+eD, +epk):
              %Lac.ACK(bp, Arr.AR.toArr(y), pos, tot, eof, D0, qs, D2, tp, D, hU, eD, epk)
                : {C.ac_list(Con{jr(Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key}), t}, sta(Sm{ta, bp0, n, buf, cnt, to, pos0, D0, tot, from, eof0, em, outs, base}, out), e, fst, fuel, lim, end)
                    == C.ac_list(t, C.Cb{C.Ch{_, C.hist(), Con{C.Oc{Arr.AR.toArr(to), em, (pos0 - em : U32)}, ocs(outs, out)}}, inb}, e, False{}, fuel, lim, vs) : C.Ce}
              ACS(Arr.AR.toArr(ta), bp0, n, buf, cnt, Arr.AR.toArr(to), pos0, Crc32.list(0, D0), U32.from_nat(List.length(&2, U32, D0)), tot, from, eof0, em, ocs(outs, out), base, W.Wz{Lac.ckr(bp), Arr.AR.toArr(y), pos, W.PHead{}, False{}}, List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key, t, e, fst, fuel, lim, end, hk)

# the chunks rs (latest first) taken from s0 to s
type RC<-s0: Sm, -rs: List<&2, Rm>, -s: Sm> is Data:
  N0{e1: {rs == [] : List<&2, Rm>}, e2: {s == s0 : Sm}}
  N1{r1: List<&2, Rm>, s1: Sm, pv: RC<s0, r1, s1>, r: Rm, e1: {rs == Con{r, r1} : List<&2, Rm>}, e2: {s == nxm(s1, r) : Sm}, hk: {rkey(r) == sq(s1) : U32}, ok: rok(r, sD(s1))}

# their jobs in order, before rest
def jrg(+rs: List<&2, Rm>, rest: List<&1, C.Jr>) -> List<&1, C.Jr>:
  match rs:
    case Nil{}:
      rest
    case Con{+r, +t}:
      jrg(t, Con{jr(r), rest})

def fs1(+rs: List<&2, Rm>, +fst: Bool) -> Bool:
  match rs:
    case Nil{}:
      fst
    case Con{+r, +t}:
      False{}

def en1(+rs: List<&2, Rm>, +end: U32) -> U32:
  match rs:
    case Nil{}:
      end
    case Con{+r, +t}:
      rvs(r)

def RCZ(-s0: Sm, -rs: List<&2, Rm>, -s: Sm, c: RC<s0, rs, s>) -> Nat:
  match c:
    case N0{+e1, +e2}:
      0n
    case N1{+r1, +s1, +pv, +r, +e1, +e2, +hk, +ok}:
      1n+RCZ(s0, r1, s1, pv)

def ACL.f(fu: Nat, +s0: Sm, +rs: List<&2, Rm>, +s: Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +c: RC<s0, rs, s>, +hf: {Nat.is_lt(RCZ(s0, rs, s, c), fu) == True{} : Bool})
    -> {C.ac_list(jrg(rs, rest), sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, sta(s, out), e, fs1(rs, fst), fuel, lim, en1(rs, end)) : C.Ce}:
  match fu c:
    case 0n c:
      Nt.lt0.no({C.ac_list(jrg(rs, rest), sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, sta(s, out), e, fs1(rs, fst), fuel, lim, en1(rs, end)) : C.Ce}, RCZ(s0, rs, s, c), hf)
    case 1n+(+u) N0{+e1, +e2}:
      %Equal.sym(List<&2, Rm>, rs, [], e1) : {C.ac_list(jrg(_, rest), sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, sta(s, out), e, fs1(_, fst), fuel, lim, en1(_, end)) : C.Ce}
      %Equal.sym(Sm, s, s0, e2) : {C.ac_list(rest, sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, sta(_, out), e, fst, fuel, lim, end) : C.Ce}
      {==}
    case 1n+(+u) N1{+r1, +s1, +pv, +r, +e1, +e2, +hk, +ok}:
      %Equal.sym(List<&2, Rm>, rs, Con{r, r1}, e1) : {C.ac_list(jrg(_, rest), sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, sta(s, out), e, fs1(_, fst), fuel, lim, en1(_, end)) : C.Ce}
      %Equal.sym(Sm, s, nxm(s1, r), e2) : {C.ac_list(jrg(r1, Con{jr(r), rest}), sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, sta(_, out), e, False{}, fuel, lim, rvs(r)) : C.Ce}
      %STC(s1, r, out, rest, e, fs1(r1, fst), fuel, lim, en1(r1, end), hk, ok) : {C.ac_list(jrg(r1, Con{jr(r), rest}), sta(s0, out), e, fst, fuel, lim, end) == _ : C.Ce}
      ACL.f(u, s0, r1, s1, out, Con{jr(r), rest}, e, fst, fuel, lim, end, pv, hf)

# Exported: a run of chunks taken over
def ACL(+s0: Sm, +rs: List<&2, Rm>, +s: Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +c: RC<s0, rs, s>)
    -> {C.ac_list(jrg(rs, rest), sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, sta(s, out), e, fs1(rs, fst), fuel, lim, en1(rs, end)) : C.Ce}:
  +m = RCZ(s0, rs, s, c)
  ACL.f(1n+m, s0, rs, s, out, rest, e, fst, fuel, lim, end, c, Nt.lt.self(m))
