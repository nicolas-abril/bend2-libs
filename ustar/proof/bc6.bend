# conforms, part 6: the numeric fields and the mtime MArchive reads of a
# member's header and records. A pax value is the key's one record when
# bsd_recs writes it (nonempty(KM(c, v)), proof/bc3), else the header's
# field: an id (mode, uid, gid, devices) is 6 octal digits when it needs
# no record (FID), the size 11 (FSZ), the mode always (MODE, from 12 bits:
# OFM); a device field is read for type flags 3 and 4 only (DEV). The
# mtime (TM): its record "-"? seconds ("." fraction)? when written (PTM),
# else the header's 11 digits (TH: no record means a time that fits), the
# fraction's digits given by FOK when there are nanoseconds.
import Base
import ../SPEC.bend as U
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./bs2.bend as B2
import ./bc1.bend as C1
import ./bc3.bend as C3

# Maybes and lists
# ----------------

# nonempty keeps a non-empty value
def NEK(c: Bool, +v: List<&2, U32>, +h: {List.is_empty(&2, U32, v) == False{} : Bool}) -> {U.nonempty(C3.KM(c, v)) == C3.KM(c, v) : Maybe<&2, List<&2, U32>>}:
  match c:
    case True{}:
      %Equal.sym(Bool, List.is_empty(&2, U32, v), False{}, h) : {U.nonempty.if(v, _) == Some{v} : Maybe<&2, List<&2, U32>>}
      {==}
    case False{}:
      {==}

# X ++ Y is not empty when Y is not
def IEA(X: List<&2, U32>, +Y: List<&2, U32>, +h: {List.is_empty(&2, U32, Y) == False{} : Bool}) -> {List.is_empty(&2, U32, List.append(&2, U32, X, Y)) == False{} : Bool}:
  match X:
    case Nil{}:
      h
    case x <> t:
      {==}

# A ++ Y is not empty when A is not
def IEB(A: List<&2, U32>, +Y: List<&2, U32>, +h: {List.is_empty(&2, U32, A) == False{} : Bool}) -> {List.is_empty(&2, U32, List.append(&2, U32, A, Y)) == False{} : Bool}:
  match A:
    case Nil{}:
      Nt.clash.ft({List.is_empty(&2, U32, Y) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case x <> t:
      {==}

# Octal widths
# ------------

# a value fitting k octal digits fits 1 + k
def OFM(k: Nat, v: Nat, +h: {U.ofits(k, v) == True{} : Bool}) -> {U.ofits(1n+k, v) == True{} : Bool}:
  match k:
    case 0n:
      match v:
        case 0n:
          {==}
        case 1n+q:
          Nt.clash.ft({U.ofits(1n, 1n+q) == True{} : Bool}, h)
    case 1n+(+p):
      OFM(p, Nat.div(v, 8n), h)

# 12 mode bits fit 6 octal digits
def MOD6(+mode: U32, +h: {U32.is_lt(mode, 4096) == True{} : Bool}) -> {U.ofits(6n, U32.to_nat(mode)) == True{} : Bool}:
  +M = U32.to_nat(mode)
  +h4 = Equal.trans(Bool, U.ofits(4n, M), U32.is_lt(mode, Arr.AR.A.pow(12n)), True{}, B2.OFP(4n, 12n, {==}, {==}, mode), h)
  OFM(5n, M, OFM(4n, M, h4))

# Numeric fields
# --------------

# an id: its record when big6, else 6 octal digits, a space and a NUL
def FID(c: Bool, +v: Nat, +p: Maybe<&2, List<&2, U32>>, +ep: {p == U.nonempty(C3.KM(c, U.decs(v))) : Maybe<&2, List<&2, U32>>}, +ec: {U.big6(v) == c : Bool}) -> U.Fld<p, U.f_id(v), v>:
  match c:
    case True{}:
      +e = Equal.trans(Maybe<&2, List<&2, U32>>, p, U.nonempty(Some{U.decs(v)}), Some{U.decs(v)}, ep, NEK(True{}, U.decs(v), C1.DNE(v)))
      U.FPax{U.decs(v), e, C1.DDS(v), C1.DCN(v)}
    case False{}:
      +ho = Nt.not.f(U.ofits(6n, v), Equal.sym(Bool, Bool.not(U.ofits(6n, v)), False{}, ec))
      %Equal.sym(Bool, U.ofits(6n, v), True{}, ho) : U.Fld<p, U.f_id.if(_, U.ofits(7n, v), U.ofits(8n, v), v), v>
      U.FHdr{ep, C1.NUMO(5n, v, [32, 0], ho, {==})}

# the mode: 6 octal digits
def MODE(+v: Nat, +ho: {U.ofits(6n, v) == True{} : Bool}) -> U.Num<U.f_id(v), v>:
  %Equal.sym(Bool, U.ofits(6n, v), True{}, ho) : U.Num<U.f_id.if(_, U.ofits(7n, v), U.ofits(8n, v), v), v>
  C1.NUMO(5n, v, [32, 0], ho, {==})

# the size: its record from 8^11, else 11 octal digits and a space
def FSZ(c: Bool, +v: Nat, +p: Maybe<&2, List<&2, U32>>, +ep: {p == U.nonempty(C3.KM(c, U.decs(v))) : Maybe<&2, List<&2, U32>>}, +ec: {Bool.not(U.ofits(11n, v)) == c : Bool}) -> U.Fld<p, U.f_size(v), v>:
  match c:
    case True{}:
      +e = Equal.trans(Maybe<&2, List<&2, U32>>, p, U.nonempty(Some{U.decs(v)}), Some{U.decs(v)}, ep, NEK(True{}, U.decs(v), C1.DNE(v)))
      U.FPax{U.decs(v), e, C1.DDS(v), C1.DCN(v)}
    case False{}:
      +ho = Nt.not.f(U.ofits(11n, v), Equal.sym(Bool, Bool.not(U.ofits(11n, v)), False{}, ec))
      %Equal.sym(Bool, U.ofits(11n, v), True{}, ho) : U.Fld<p, U.f_size.if(_, U.ofits(12n, v), v), v>
      U.FHdr{ep, C1.NUMO(10n, v, [32], ho, {==})}

# a device number: read (as an id) for a device, else 0
def DEV(dv: Bool, +kind: U32, +c: Bool, +v: Nat, +p: Maybe<&2, List<&2, U32>>, +ep: {p == U.nonempty(C3.KM(c, U.decs(v))) : Maybe<&2, List<&2, U32>>}, +edv: {U.is_dev(kind) == dv : Bool}, +ec: {Bool.and(dv, U.big6(v)) == c : Bool}) -> U.Dev<kind, p, U.bpick(dv, U.f_id(v), U.ZDEV()), U.npick(dv, v, 0n)>:
  match dv:
    case True{}:
      U.DRead{edv, FID(c, v, p, ep, ec)}
    case False{}:
      U.DNone{edv, {==}}

# The mtime
# ---------

# the fraction's digits: non-empty decimal digits (proof/bc7 for
# nanoseconds below 10^9)
def FOK(+ns: Nat) -> Bool:
  +fs = U.frac_strip(U.ddig(9n, ns, []))
  Bool.and(Bool.not(List.is_empty(&2, U32, fs)), U.ddigits(fs))

# the sign
def SGN(neg: Bool) -> U.Sign<U.bpick(neg, [45], []), neg>:
  match neg:
    case True{}:
      U.SMinus{{==}, {==}}
    case False{}:
      U.SPlus{{==}, {==}}

# the record's value, by whether there are nanoseconds (z)
def PTz(z: Bool, +neg: Bool, +sec: Nat, +ns: Nat, +hF: {Bool.or(z, FOK(ns)) == True{} : Bool}) -> U.PTime<List.append(&2, U32, U.bpick(neg, [45], []), List.append(&2, U32, U.decs(sec), U.bpick(z, [], 46 <> U.frac_strip(U.ddig(9n, ns, []))))), U.Time{neg, sec, U.frac_strip(U.bpick(z, [], U.ddig(9n, ns, [])))}>:
  match z:
    case True{}:
      +es = Equal.sym(Nat, U.decn(U.decs(sec)), sec, C1.DCN(sec))
      +ht = Equal.cong(Nat, U.Time, x => U.Time{neg, x, []}, sec, U.decn(U.decs(sec)), es)
      U.PTime{neg, U.bpick(neg, [45], []), SGN(neg), U.decs(sec), [], [], U.FNone{{==}, {==}}, {==}, C1.DNN(sec), ht}
    case False{}:
      +es = Equal.sym(Nat, U.decn(U.decs(sec)), sec, C1.DCN(sec))
      +fs = U.frac_strip(U.ddig(9n, ns, []))
      +ht = Equal.cong(Nat, U.Time, x => U.Time{neg, x, fs}, sec, U.decn(U.decs(sec)), es)
      U.PTime{neg, U.bpick(neg, [45], []), SGN(neg), U.decs(sec), 46 <> fs, fs, U.FDot{{==}, hF}, {==}, C1.DNN(sec), ht}

def PTM(+neg: Bool, +sec: Nat, +ns: Nat, +hF: {Bool.or(Nat.is_eq(ns, 0n), FOK(ns)) == True{} : Bool}) -> U.PTime<List.append(&2, U32, U.bpick(neg, [45], []), List.append(&2, U32, U.decs(sec), U.frac(ns))), U.Time{neg, sec, U.frac_strip(U.bpick(Nat.is_eq(ns, 0n), [], U.ddig(9n, ns, [])))}>:
  PTz(Nat.is_eq(ns, 0n), neg, sec, ns, hF)

# no record: the time fits the header's 11 digits
def TH(neg: Bool, +sec: Nat, +hm: {U.mt_out(neg, sec) == False{} : Bool}) -> U.SNum<U.f_mtime(neg, sec), U.Time{neg, sec, []}>:
  match neg:
    case True{}:
      Nt.clash.ft(U.SNum<U.f_mtime(True{}, sec), U.Time{True{}, sec, []}>, Equal.sym(Bool, True{}, False{}, hm))
    case False{}:
      +ho = Nt.not.f(U.ofits(11n, sec), Equal.sym(Bool, Bool.not(U.ofits(11n, sec)), False{}, hm))
      %Equal.sym(Bool, U.ofits(11n, sec), True{}, ho) : U.SNum<U.f_mtime.if(False{}, _, sec), U.Time{False{}, sec, []}>
      U.SPos{sec, C1.NUMO(10n, sec, [32], ho, {==}), {==}}

# the record's value
def MV(+neg: Bool, +sec: Nat, +ns: Nat) -> List<&2, U32>:
  List.append(&2, U32, U.bpick(neg, [45], []), List.append(&2, U32, U.decs(sec), U.frac(ns)))

# the time read, by need (n) and whether the record is written (c)
def TMc(c: Bool, n: Bool, +neg: Bool, +sec: Nat, +ns: Nat, +p: Maybe<&2, List<&2, U32>>, +ep: {p == U.nonempty(C3.KM(c, MV(neg, sec, ns))) : Maybe<&2, List<&2, U32>>}, +ec: {Bool.and(n, Bool.or(U.mt_out(neg, sec), Bool.not(Nat.is_eq(ns, 0n)))) == c : Bool}, +hn: {Bool.or(n, Bool.not(U.mt_out(neg, sec))) == True{} : Bool}, +hF: {Bool.or(Nat.is_eq(ns, 0n), FOK(ns)) == True{} : Bool}) -> U.TFld<p, U.f_mtime(neg, sec), U.Time{neg, sec, U.bpick(n, U.frac_strip(U.bpick(Nat.is_eq(ns, 0n), [], U.ddig(9n, ns, []))), [])}>:
  match c:
    case True{}:
      +V = MV(neg, sec, ns)
      +ne = IEA(U.bpick(neg, [45], []), List.append(&2, U32, U.decs(sec), U.frac(ns)), IEB(U.decs(sec), U.frac(ns), C1.DNE(sec)))
      +e = Equal.trans(Maybe<&2, List<&2, U32>>, p, U.nonempty(Some{V}), Some{V}, ep, NEK(True{}, V, ne))
      +en = Arr.BP.and.l(n, Bool.or(U.mt_out(neg, sec), Bool.not(Nat.is_eq(ns, 0n))), ec)
      %Equal.sym(Bool, n, True{}, en) : U.TFld<p, U.f_mtime(neg, sec), U.Time{neg, sec, U.bpick(_, U.frac_strip(U.bpick(Nat.is_eq(ns, 0n), [], U.ddig(9n, ns, []))), [])}>
      U.TPax{V, e, PTM(neg, sec, ns, hF)}
    case False{}:
      match n:
        case True{}:
          +ho = Nt.ORL(U.mt_out(neg, sec), Bool.not(Nat.is_eq(ns, 0n)), ec)
          +hz = Nt.not.f(Nat.is_eq(ns, 0n), Equal.sym(Bool, Bool.not(Nat.is_eq(ns, 0n)), False{}, Nt.ORR(U.mt_out(neg, sec), Bool.not(Nat.is_eq(ns, 0n)), ec)))
          %Equal.sym(Bool, Nat.is_eq(ns, 0n), True{}, hz) : U.TFld<p, U.f_mtime(neg, sec), U.Time{neg, sec, U.frac_strip(U.bpick(_, [], U.ddig(9n, ns, [])))}>
          U.THdr{ep, TH(neg, sec, ho)}
        case False{}:
          U.THdr{ep, TH(neg, sec, Nt.not.t(U.mt_out(neg, sec), Equal.sym(Bool, Bool.not(U.mt_out(neg, sec)), True{}, hn)))}
