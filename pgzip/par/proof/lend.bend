# The end of a damaged file's chain (for par_rejects).
# Written by gen_lreg.py from lend.in.
# - ACLD: a run of good chunks, then the job with the bad trailer (lft's BJOB),
#   then any jobs: the chain's reader ends with a bad status; ENDB: and so it
#   does after any later regions and rounds.
# - BND, RND: a bad status is not done, nor is any status of a reader that
#   holds gzip-frame's invariant RI for a damaged file.
# - DMODE: every damaged file has such an invariant's mode, with the chain of
#   members that starts it.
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
import ./lac.bend as La
import ./lbad.bend as Lb
import ../../../gzip-frame/sched.bend as Scd
import ../../../gzip-frame/SPEC.bend as Gsp
import ../../../gzip-frame/proof/gzwf.bend as Wzf
import ../../../gzip-frame/proof/gdu.bend as Gdu
import ../../../gzip-frame/proof/gq1.bend as Gq1

# Not done
# --------

def bnd.s(st: Rr.Rs, +h: {Lb.bads(st) == True{} : Bool}) -> {Scd.is_done(st) == False{} : Bool}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      {==}
    case Rr.RIn{}:
      {==}
    case Rr.RDone{}:
      Arr.C1.Bool.clash.ft({Scd.is_done(Rr.RDone{}) == False{} : Bool}, h)
    case Rr.RBadCrc{}:
      {==}
    case Rr.RBadSize{}:
      {==}
    case Rr.RBadData{}:
      {==}

def stof(c: C.Ch) -> Rr.Rs:
  match c:
    case C.Ch{Rr.Rd{z, crc, cnt, total, from, at, eof, st}, em, out}:
      st

# Exported: the chain with a bad status
def BND(c: C.Ch, h: Lb.BC(c)) -> {Scd.is_done(stof(c)) == False{} : Bool}:
  match c:
    case C.Ch{Rr.Rd{z, crc, cnt, total, from, at, eof, st}, em, out}:
      bnd.s(st, h)

# Exported: the chain whose reader holds RI for a damaged file
def rdof(c: C.Ch) -> Rr.Rd:
  match c:
    case C.Ch{rd, em, out}:
      rd

def RND(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, c: C.Ch, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RI(K, rdof(c), d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> {Scd.is_done(stof(c)) == False{} : Bool}:
  match c:
    case C.Ch{Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}, em, oc}:
      match h:
        case (+he, h1):
          match h1:
            case (+hs, ra):
              Gq1.NDS(K, hk, st, eof, N, lim, zz, hs)

# The mode
# --------

# Exported: no bytes, stray bytes, a bad trailer, a bad header, a bad header CRC
def DMODE(+z: List<&2, U32>, +out: List<&2, U32>, v: Gsp.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}) -> Sigma<&2, &2, R4.Km, K => Sigma<&2, &2, {R4.isok(K) == False{} : Bool}, _ => R4.CH(K, True{}, z, out)>>:
  match v:
    case Gsp.NoBytes{+hb, +ho0}:
      (R4.KNo{}, ({==}, hb))
    case Gsp.Stray{+t, +k, +hne, +hid}:
      (R4.KDm{}, ({==}, R4.SY{t, k, hne, Wzf.IDH(t, hid), Gdu.MTB(z, out, t, isb, k)}))
    case Gsp.BadHeader{+t, +k, +cm, +flg, +rest, +ht, +bad}:
      (R4.KDm{}, ({==}, R4.SY{t, k, Equal.cong(List<&2, U32>, Bool, l => List.is_empty(&2, U32, l), t, List.append(&2, U32, [31, 139, cm, flg], rest), ht), Wzf.BHH(t, cm, flg, rest, ht, bad), Gdu.MTB(z, out, t, isb, k)}))
    case Gsp.BadHcrc{+t, +k, +flg, +hfl, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +hs, +c0, +c1, +hbad, +rest, +ht}:
      (R4.KHc{}, ({==}, Gdu.HBC(z, out, t, k, flg, hfl, mtime, hm, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht, isb)))
    case Gsp.BadCheck{+o1, +rest, +k, +body, +o2, +tail, +good, +crc, +isize, +hr, +bad, +ho0}:
      (R4.KBad{Pk.lenn(tail), crc, isize}, ({==}, R4.BC{o1, rest, k, body, o2, tail, good, hr, bad, ho0, {==}}))

# The run with the bad chunk
# --------------------------

# what ac_list does with a job at the chain's key
def bad1(a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, o: Array<U32>, +pos: U32, +crc0: U32, +cnt0: U32, +tot: U32, +from: U32, +eof0: Bool, +em: U32, out: List<&1, C.Oc>, +base: U32, y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, t: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +pb: U32, +sz: Bool, +hk: {key == (((bp + base) << 3n) - cnt : U32) : U32}, +hb: {C.pk_loop(ps, C.POk{crc0, cnt0}) == C.PBad{pb, sz} : C.Pk}) -> Lb.VP(C.Ce, Lb.BE, C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end)):
  %Equal.sym(C.Ce, C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, W.PHead{}, False{}}, crc0, cnt0, tot, from, Rr.AMem{32768}, eof0, Rr.RGo{}}, em, out}, base}, e, fst, fuel, lim, end), C.ac_list(t, C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb}, e, False{}, fuel, lim, vs),
      La.ACS(a, bp, n, buf, cnt, o, pos, crc0, cnt0, tot, from, eof0, em, out, base, y, ps, c2, k, inb, eof, vs, key, t, e, fst, fuel, lim, end, hk)) : Lb.VP(C.Ce, Lb.BE, _)
  Lb.BIND(C.Cb, C.Ce, Lb.BB, Lb.BE, b => C.ac_list(t, b, e, False{}, fuel, lim, vs), C.Cb{C.Ch{C.acc_pk(C.pk_loop(ps, C.POk{crc0, cnt0}), y, c2, k, tot, eof), C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, inb},
    Lb.cbof(C.accept(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, Array.new(U32, 0n, 0), C.hist(), W.PHead{}, False{}}, crc0, cnt0, tot, C.hist(), Rr.AMem{32768}, eof0, Rr.RGo{}}, C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, y, ps, c2, k, eof), Lb.ABAD(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, cnt}, Array.new(U32, 0n, 0), C.hist(), W.PHead{}, False{}}, crc0, cnt0, tot, C.hist(), Rr.AMem{32768}, eof0, Rr.RGo{}}, C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, y, ps, c2, k, eof, pb, sz, hb), inb),
    b => h => Lb.ACLB(t, b, e, False{}, fuel, lim, vs, h))

def bad2(+s: La.Sm, out: List<&1, C.Oc>, y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, t: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +pb: U32, +sz: Bool, +hk: {key == La.sq(s) : U32}, +hb: {C.pk_loop(ps, C.POk{Crc32.list(0, La.sD(s)), U32.from_nat(List.length(&2, U32, La.sD(s)))}) == C.PBad{pb, sz} : C.Pk}) -> Lb.VP(C.Ce, Lb.BE, C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, La.sta(s, out), e, fst, fuel, lim, end)):
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof0, +em, +outs, +base}:
      bad1(Arr.AR.toArr(ta), bp, n, buf, cnt, Arr.AR.toArr(to), pos, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), tot, from, eof0, em, La.ocs(outs, out), base, y, ps, c2, k, inb, eof, vs, key, t, e, fst, fuel, lim, end, pb, sz, hk, hb)

# Exported: good chunks rs, then the bad one, then any jobs t
def ACLD(+s0: La.Sm, +rs: List<&2, La.Rm>, +s: La.Sm, out: List<&1, C.Oc>, y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, t: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +c: La.RC<s0, rs, s>, +pb: U32, +sz: Bool, +hk: {key == La.sq(s) : U32}, +hb: {C.pk_loop(ps, C.POk{Crc32.list(0, La.sD(s)), U32.from_nat(List.length(&2, U32, La.sD(s)))}) == C.PBad{pb, sz} : C.Pk}) -> Lb.VP(C.Ce, Lb.BE, C.ac_list(La.jrg(rs, Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}), La.sta(s0, out), e, fst, fuel, lim, end)):
  %Equal.sym(C.Ce, C.ac_list(La.jrg(rs, Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}), La.sta(s0, out), e, fst, fuel, lim, end), C.ac_list(Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, La.sta(s, out), e, La.fs1(rs, fst), fuel, lim, La.en1(rs, end)),
      La.ACL(s0, rs, s, out, Con{C.Jr{y, ps, c2, k, inb, eof, vs, key}, t}, e, fst, fuel, lim, end, c)) : Lb.VP(C.Ce, Lb.BE, _)
  bad2(s, out, y, ps, c2, k, inb, eof, vs, key, t, e, La.fs1(rs, fst), fuel, lim, La.en1(rs, end), pb, sz, hk, hb)

def crof(b: C.Ce, rest: List<&1, C.Sx>, h: Lb.BE(b)) -> Lb.VP(C.Cr, Lb.BR, C.cr_of(b, rest)):
  match b:
    case C.Ce{C.Cb{c, +base}, +end}:
      Lb.RET(C.Cr, Lb.BR, C.Cr{c, base, Con{C.SOn{end}, rest}, False{}}, h)

# Exported: the rounds after that run
def ENDB(m: Nat, -x: C.Ce, r: Lb.VP(C.Ce, Lb.BE, x), rest: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> Lb.VP(C.Cr, Lb.BR, C.ch_rounds(m, C.cr_of(x, rest), fuel, lim, e)):
  Lb.BIND(C.Cr, C.Cr, Lb.BR, Lb.BR, v => C.ch_rounds(m, v, fuel, lim, e), C.cr_of(x, rest),
    Lb.BIND(C.Ce, C.Cr, Lb.BE, Lb.BR, v => C.cr_of(v, rest), x, r, v => h => crof(v, rest, h)),
    v => h => Lb.ROUNDSB(m, v, fuel, lim, e, h))
